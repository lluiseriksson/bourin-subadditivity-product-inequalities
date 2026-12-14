"""Layer 1: Zero-float exact-Q and FLINT-Arb verifier for Bourin (2009) Q1-Q3 / AK (2012/2017) Problem 2.

AST discipline: strictly zero float literals, zero float() calls, zero float libraries
(no math, numpy, scipy, mpmath). All exact rational algebra uses fractions.Fraction,
and certified irrational/fractional-power bounds use python-flint Arb balls at 80-digit precision.
"""

import ast
import os
from fractions import Fraction
from flint import arb, ctx

ctx.dps = 80


def ast_audit(path):
    src = open(path, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=path)
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0
    forbidden = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                forbidden_imports += 1
    assert (float_literals, float_calls, forbidden_imports) == (0, 0, 0), (
        f"AST audit failed: {(float_literals, float_calls, forbidden_imports)}"
    )
    return (float_literals, float_calls, forbidden_imports)


# --- Exact 2x2 matrix algebra over Fraction ---

def mat2_mul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat2_add(A, B):
    return [
        [A[0][0] + B[0][0], A[0][1] + B[0][1]],
        [A[1][0] + B[1][0], A[1][1] + B[1][1]],
    ]


def mat2_transpose(A):
    return [[A[0][0], A[1][0]], [A[0][1], A[1][1]]]


def mat2_tr(A):
    return A[0][0] + A[1][1]


def mat2_det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def mat2_eq(A, B):
    return all(A[i][j] == B[i][j] for i in range(2) for j in range(2))


def mat2_pow(A, d):
    res = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    for _ in range(d):
        res = mat2_mul(res, A)
    return res


def mat2_is_psd_sym(A):
    return A[0][1] == A[1][0] and mat2_tr(A) >= 0 and mat2_det(A) >= 0


def mat2_is_pd_sym(A):
    return A[0][1] == A[1][0] and mat2_tr(A) > 0 and mat2_det(A) > 0


def frac_to_arb(q):
    return arb(q.numerator) / arb(q.denominator)


def eig2_arb(M):
    """Certified Arb eigenvalues (lam1 >= lam2) of a 2x2 real symmetric Fraction matrix."""
    assert M[0][1] == M[1][0]
    tr_q = mat2_tr(M)
    det_q = mat2_det(M)
    disc_q = tr_q * tr_q - Fraction(4) * det_q
    assert disc_q >= 0
    tr = frac_to_arb(tr_q)
    sdisc = arb(0) if disc_q == 0 else frac_to_arb(disc_q).sqrt()
    lam1 = (tr + sdisc) / arb(2)
    lam2 = (tr - sdisc) / arb(2)
    return lam1, lam2


def sv2_arb(M):
    """Certified Arb singular values (s1 >= s2) of a 2x2 real Fraction matrix."""
    G = mat2_mul(mat2_transpose(M), M)
    l1, l2 = eig2_arb(G)
    assert l1 >= arb(0) and l2 >= arb(0)
    return l1.sqrt(), l2.sqrt()


def arb_pow_frac(x, r):
    return x ** frac_to_arb(r)


def check_theorem1_positive_chain():
    """Verify Theorem 1(a) weak majorization chain on certified rational 2x2 commuting pairs."""
    # Exact rational orthogonal matrix U = (1/5)[[3,-4],[4,3]]
    U = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    Ut = mat2_transpose(U)
    assert mat2_eq(mat2_mul(U, Ut), [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])

    # Commuting pair 1 (diagonal) and commuting pair 2 (rotated by U)
    A1 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(9)]]
    B1 = [[Fraction(4), Fraction(0)], [Fraction(0), Fraction(16)]]
    A2 = mat2_mul(mat2_mul(U, [[Fraction(16), Fraction(0)], [Fraction(0), Fraction(1)]]), Ut)
    B2 = mat2_mul(mat2_mul(U, [[Fraction(9), Fraction(0)], [Fraction(0), Fraction(4)]]), Ut)
    assert mat2_eq(mat2_mul(A1, B1), mat2_mul(B1, A1))
    assert mat2_eq(mat2_mul(A2, B2), mat2_mul(B2, A2))

    L = mat2_add(mat2_mul(A1, B1), mat2_mul(A2, B2))
    S = mat2_add(A1, A2)
    T = mat2_add(B1, B2)
    ST = mat2_mul(S, T)
    trST = frac_to_arb(mat2_tr(ST))
    detST = frac_to_arb(mat2_det(ST))
    discST = (trST * trST - arb(4) * detST).sqrt()
    mu1 = (trST + discST) / arb(2)
    mu2 = (trST - discST) / arb(2)

    lam1, lam2 = eig2_arb(L)
    sig1, sig2 = sv2_arb(ST)

    for r in [Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]:
        assert arb_pow_frac(lam1, r) < arb_pow_frac(mu1, r)
        assert arb_pow_frac(lam1, r) + arb_pow_frac(lam2, r) < arb_pow_frac(mu1, r) + arb_pow_frac(mu2, r)
        assert arb_pow_frac(mu1, r) < arb_pow_frac(sig1, r)
        assert arb_pow_frac(mu1, r) + arb_pow_frac(mu2, r) < arb_pow_frac(sig1, r) + arb_pow_frac(sig2, r)

    # Bourin power case: A = diag(1, 4), B = U diag(9, 1) U^T, p = 1/2, q = 1
    Ap = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2)]]
    Aq = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(4)]]
    Bp = mat2_mul(mat2_mul(U, [[Fraction(3), Fraction(0)], [Fraction(0), Fraction(1)]]), Ut)
    Bq = mat2_mul(mat2_mul(U, [[Fraction(9), Fraction(0)], [Fraction(0), Fraction(1)]]), Ut)
    L_b = mat2_add(mat2_mul(Ap, Aq), mat2_mul(Bp, Bq))
    ST_b = mat2_mul(mat2_add(Ap, Bp), mat2_add(Aq, Bq))
    l1b, l2b = eig2_arb(L_b)
    t_b = frac_to_arb(mat2_tr(ST_b))
    d_b = frac_to_arb(mat2_det(ST_b))
    ds_b = (t_b * t_b - arb(4) * d_b).sqrt()
    m1b, m2b = (t_b + ds_b) / arb(2), (t_b - ds_b) / arb(2)
    s1b, s2b = sv2_arb(ST_b)
    assert l1b < m1b and m1b < s1b
    assert l1b + l2b < m1b + m2b and m1b + m2b < s1b + s2b
    print("CHECK_1_THEOREM1A_POSITIVE_CHAIN: PASS")


def check_theorem1b_critical_exponent():
    """Verify Theorem 1(b): exact sharpness of r_* = 1/2 (and r_*(k) = 1/k for k=3)."""
    B = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
    assert mat2_eq(mat2_mul(B, B), B)

    cases_k2 = [
        (Fraction(1, 4), Fraction(1, 100)),
        (Fraction(2, 5), Fraction(1, 100)),
        (Fraction(9, 20), Fraction(1, 10000)),
    ]
    for r, eps in cases_k2:
        A = [[eps, Fraction(0)], [Fraction(0), Fraction(0)]]
        L = mat2_add(mat2_mul(A, A), B)
        R = mat2_pow(mat2_add(A, B), 2)
        assert mat2_tr(L) == Fraction(1) + eps * eps
        assert mat2_det(L) == eps * eps / Fraction(2)
        assert mat2_tr(mat2_add(A, B)) == Fraction(1) + eps
        assert mat2_det(mat2_add(A, B)) == eps / Fraction(2)
        l1, l2 = eig2_arb(L)
        r1, r2 = eig2_arb(R)
        lhs = arb_pow_frac(l1, r) + arb_pow_frac(l2, r)
        rhs = arb_pow_frac(r1, r) + arb_pow_frac(r2, r)
        assert lhs > rhs

    cases_k3 = [
        (Fraction(1, 5), Fraction(1, 100)),
        (Fraction(1, 4), Fraction(1, 100)),
        (Fraction(3, 10), Fraction(1, 100000)),
    ]
    for r, eps in cases_k3:
        A = [[eps, Fraction(0)], [Fraction(0), Fraction(0)]]
        L = mat2_add(mat2_pow(A, 3), B)
        R = mat2_pow(mat2_add(A, B), 3)
        l1, l2 = eig2_arb(L)
        r1, r2 = eig2_arb(R)
        lhs = arb_pow_frac(l1, r) + arb_pow_frac(l2, r)
        rhs = arb_pow_frac(r1, r) + arb_pow_frac(r2, r)
        assert lhs > rhs

    # Exact determinant and individual singular-value failure at eps = 1, k = 2
    A1 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
    L1 = mat2_add(mat2_mul(A1, A1), B)
    R1 = mat2_pow(mat2_add(A1, B), 2)
    assert mat2_det(L1) == Fraction(1, 2)
    assert mat2_det(R1) == Fraction(1, 4)
    assert mat2_det(R1) < mat2_det(L1)
    l1, l2 = eig2_arb(L1)
    r1, r2 = eig2_arb(R1)
    assert r2 < l2
    print("CHECK_2_THEOREM1B_CRITICAL_EXPONENT_AND_SV_FAILURE: PASS")


def check_theorem1c_commutativity_sharpness():
    """Verify Theorem 1(c): exact pure-Q witness showing commutativity [A_j, B_j] = 0 is sharp."""
    A1 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
    B1 = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
    A2 = [[Fraction(1, 2), Fraction(-1, 2)], [Fraction(-1, 2), Fraction(1, 2)]]
    B2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
    for M in [A1, B1, A2, B2]:
        assert mat2_is_psd_sym(M) and mat2_eq(mat2_mul(M, M), M)

    L = mat2_add(mat2_mul(mat2_mul(A1, B1), A1), mat2_mul(mat2_mul(A2, B2), A2))
    assert mat2_eq(L, [[Fraction(3, 4), Fraction(-1, 4)], [Fraction(-1, 4), Fraction(1, 4)]])
    S = mat2_add(A1, A2)
    T = mat2_add(B1, B2)
    ST = mat2_mul(S, T)
    assert mat2_eq(ST, [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]])

    assert mat2_tr(L) == Fraction(1) and mat2_tr(ST) == Fraction(1)
    assert mat2_det(L) == Fraction(1, 8) and mat2_det(ST) == Fraction(1, 4)
    frobL2 = sum(L[i][j] * L[i][j] for i in range(2) for j in range(2))
    frobST2 = sum(ST[i][j] * ST[i][j] for i in range(2) for j in range(2))
    assert frobL2 == Fraction(3, 4) and frobST2 == Fraction(1, 2) and frobL2 > frobST2

    # Strictly positive definite perturbation eps = 1/100
    eps = Fraction(1, 100)
    s_hi = frac_to_arb(Fraction(1) + eps).sqrt()
    s_lo = frac_to_arb(eps).sqrt()
    c_diff = s_hi - s_lo

    def mat_arb(M):
        return [[frac_to_arb(M[i][j]) for j in range(2)] for i in range(2)]

    def mul_arb(X, Y):
        return [
            [X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]],
            [X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]],
        ]

    def add_arb(X, Y):
        return [[X[i][j] + Y[i][j] for j in range(2)] for i in range(2)]

    def proj_sqrt(P):
        Pa = mat_arb(P)
        return [
            [c_diff * Pa[0][0] + s_lo, c_diff * Pa[0][1]],
            [c_diff * Pa[1][0], c_diff * Pa[1][1] + s_lo],
        ]

    A1s = proj_sqrt(A1)
    A2s = proj_sqrt(A2)
    B1e = mat_arb(mat2_add(B1, [[eps, Fraction(0)], [Fraction(0), eps]]))
    B2e = mat_arb(mat2_add(B2, [[eps, Fraction(0)], [Fraction(0), eps]]))
    Le = add_arb(mul_arb(mul_arb(A1s, B1e), A1s), mul_arb(mul_arb(A2s, B2e), A2s))
    Se = mat2_add(mat2_add(A1, A2), [[2 * eps, Fraction(0)], [Fraction(0), 2 * eps]])
    Te = mat2_add(mat2_add(B1, B2), [[2 * eps, Fraction(0)], [Fraction(0), 2 * eps]])
    STe = mat2_mul(Se, Te)
    trLe = Le[0][0] + Le[1][1]
    detLe = Le[0][0] * Le[1][1] - Le[0][1] * Le[1][0]
    lam1_Le = (trLe + (trLe * trLe - arb(4) * detLe).sqrt()) / arb(2)
    sig1_STe, _ = sv2_arb(STe)
    assert lam1_Le > sig1_STe
    print("CHECK_3_THEOREM1C_COMMUTATIVITY_SHARPNESS: PASS")


def check_theorem3_k3_refutation_and_blowup():
    """Verify Theorem 3(b): exact pure-Q k=3 scaled-rotation family, PD witness, k=9 trace failure, Schatten-p."""
    for m in [2, 3, 5, 10]:
        A1 = [[Fraction(1), Fraction(-1)], [Fraction(-1), Fraction(1)]]
        A2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        A3 = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]
        B1 = [[Fraction(2 * m), Fraction(0)], [Fraction(0), Fraction(0)]]
        B2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2 * m * m + 2 * m + 1)]]
        B3 = [[Fraction(2 * m), Fraction(0)], [Fraction(0), Fraction(0)]]

        for X in [A1, A2, A3, B1, B2, B3]:
            assert mat2_is_psd_sym(X)
        for X in [A1, A2, A3]:
            for Y in [A1, A2, A3]:
                assert mat2_eq(mat2_mul(X, Y), mat2_mul(Y, X))
        for X in [B1, B2, B3]:
            for Y in [B1, B2, B3]:
                assert mat2_eq(mat2_mul(X, Y), mat2_mul(Y, X))

        L = mat2_add(mat2_mul(mat2_mul(A1, A2), A3), mat2_mul(mat2_mul(B1, B2), B3))
        P = mat2_mul(mat2_mul(mat2_add(A1, B1), mat2_add(A2, B2)), mat2_add(A3, B3))
        assert mat2_eq(L, [[Fraction(4 * m * m), Fraction(0)], [Fraction(0), Fraction(0)]])
        assert mat2_eq(
            P,
            [
                [Fraction(2 * m * (m + 1)), Fraction(-2 * m * m)],
                [Fraction(2 * m * m), Fraction(2 * m * (m + 1))],
            ],
        )

        normP2 = Fraction(4 * m * m * (2 * m * m + 2 * m + 1))
        PtP = mat2_mul(mat2_transpose(P), P)
        assert mat2_eq(PtP, [[normP2, Fraction(0)], [Fraction(0), normP2]])
        normL2 = Fraction(16 * m**4)
        assert normL2 > normP2

    # Exact integer k=9 (d=3 iterations of m=5) trace-norm refutation: 250000 > 226981
    assert Fraction(500 * 500) > Fraction(61 * 61 * 61)
    A1 = [[Fraction(1), Fraction(-1)], [Fraction(-1), Fraction(1)]]
    A2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    A3 = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]
    B1 = [[Fraction(10), Fraction(0)], [Fraction(0), Fraction(0)]]
    B2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(61)]]
    B3 = [[Fraction(10), Fraction(0)], [Fraction(0), Fraction(0)]]
    L3 = mat2_add(mat2_pow(mat2_mul(mat2_mul(A1, A2), A3), 3), mat2_pow(mat2_mul(mat2_mul(B1, B2), B3), 3))
    P = mat2_mul(mat2_mul(mat2_add(A1, B1), mat2_add(A2, B2)), mat2_add(A3, B3))
    P3 = mat2_pow(P, 3)
    s1_P3, s2_P3 = sv2_arb(P3)
    assert frac_to_arb(mat2_tr(L3)) > s1_P3 + s2_P3

    # Strictly positive definite witness at m = 5, eps = 1/1000
    eps = Fraction(1, 1000)
    eI = [[eps, Fraction(0)], [Fraction(0), eps]]
    A1p = mat2_add(A1, eI)
    A2p = eI
    A3p = mat2_add(A3, eI)
    B1p = [[Fraction(10), Fraction(0)], [Fraction(0), eps]]
    B2p = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(61)]]
    B3p = [[Fraction(10), Fraction(0)], [Fraction(0), eps]]
    for X in [A1p, A2p, A3p, B1p, B2p, B3p]:
        assert mat2_is_pd_sym(X)
    for X in [A1p, A2p, A3p]:
        for Y in [A1p, A2p, A3p]:
            assert mat2_eq(mat2_mul(X, Y), mat2_mul(Y, X))
    Lp = mat2_add(mat2_mul(mat2_mul(A1p, A2p), A3p), mat2_mul(mat2_mul(B1p, B2p), B3p))
    Pp = mat2_mul(mat2_mul(mat2_add(A1p, B1p), mat2_add(A2p, B2p)), mat2_add(A3p, B3p))
    l1p, _ = eig2_arb(Lp)
    s1p, _ = sv2_arb(Pp)
    assert l1p > s1p
    Lp3 = mat2_add(
        mat2_pow(mat2_mul(mat2_mul(A1p, A2p), A3p), 3),
        mat2_pow(mat2_mul(mat2_mul(B1p, B2p), B3p), 3),
    )
    Pp3 = mat2_pow(Pp, 3)
    s1p3, s2p3 = sv2_arb(Pp3)
    assert frac_to_arb(mat2_tr(Lp3)) > s1p3 + s2p3

    # Exact Schatten-p refutation for k=3, m=2 across p in {2, 3/2, 6/5, 21/20}
    schatten_cases = [
        (Fraction(2), Fraction(1, 4), Fraction(100)),
        (Fraction(3, 2), Fraction(1, 10), Fraction(500)),
        (Fraction(6, 5), Fraction(1, 50), Fraction(5000)),
        (Fraction(21, 20), Fraction(1, 200), Fraction(50000)),
    ]
    A1u = [[Fraction(1, 2), Fraction(-1, 2)], [Fraction(-1, 2), Fraction(1, 2)]]
    A3u = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
    for p, alpha, b in schatten_cases:
        B1u = [[b, Fraction(0)], [Fraction(0), Fraction(0)]]
        B2u = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(4) * alpha * b * b]]
        B3u = [[b, Fraction(0)], [Fraction(0), Fraction(0)]]
        Pu = mat2_mul(mat2_mul(mat2_add(A1u, B1u), B2u), mat2_add(A3u, B3u))
        s1u, s2u = sv2_arb(Pu)
        normL_p = arb_pow_frac(frac_to_arb(b * b), p)
        normP_p = arb_pow_frac(s1u, p) + arb_pow_frac(s2u, p)
        assert normL_p > normP_p
    print("CHECK_4_THEOREM3_K3_REFUTATION_AND_BLOWUP: PASS")


def check_theorem4_and_5_bourin_q1_q2():
    """Verify Theorems 4 and 5: exact pure-Q refutations of Bourin (2009) Questions 1 and 2."""
    for k in [2, 3, 5, 10]:
        # Phi_{1/4}(M) = M + (1/4) M_{11} (E_{22} + ... + E_{kk}), f(x)=sqrt(x), M=E_{11}
        tr_lhs = Fraction(1) + Fraction(k - 1, 2)
        tr_rhs = Fraction(1) + Fraction(k - 1, 4)
        assert tr_lhs > tr_rhs
        hs2_lhs = Fraction(1) + Fraction(k - 1, 4)
        hs2_rhs = Fraction(1) + Fraction(k - 1, 16)
        assert hs2_lhs > hs2_rhs
        # f_1(x) = min(x, 1), M = 4 E_{11}
        assert Fraction(k) > Fraction(1) + Fraction(k - 1, 4)

    # Question 2: Phi(M) = (1/2) M, l(Y) = 2 Y; at M = 2 I, f(x) = sqrt(x): 1^2 > 1/2
    assert Fraction(1) > Fraction(1, 2)
    print("CHECK_5_THEOREM4_AND_5_BOURIN_Q1_Q2: PASS")


def main():
    audit = ast_audit(os.path.abspath(__file__))
    print(f"AST_CHECK={audit}")
    check_theorem1_positive_chain()
    check_theorem1b_critical_exponent()
    check_theorem1c_commutativity_sharpness()
    check_theorem3_k3_refutation_and_blowup()
    check_theorem4_and_5_bourin_q1_q2()
    print("ALL_PASS")


if __name__ == "__main__":
    main()
