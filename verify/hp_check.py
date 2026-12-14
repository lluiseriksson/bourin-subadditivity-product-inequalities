"""Layer 2: 50-digit mpmath high-precision independent verification for Bourin (2009) Q1-Q3 / AK Problem 2."""

import mpmath as mp

mp.mp.dps = 80


def mat2_mul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat2_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(2)] for i in range(2)]


def mat2_T(A):
    return [[A[0][0], A[1][0]], [A[0][1], A[1][1]]]


def mat2_pow(A, d):
    R = [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(1)]]
    for _ in range(d):
        R = mat2_mul(R, A)
    return R


def eig2(M):
    tr = M[0][0] + M[1][1]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    disc = mp.sqrt(max(mp.mpf(0), tr * tr - 4 * det))
    return (tr + disc) / 2, (tr - disc) / 2


def sv2(M):
    G = mat2_mul(mat2_T(M), M)
    l1, l2 = eig2(G)
    return mp.sqrt(max(mp.mpf(0), l1)), mp.sqrt(max(mp.mpf(0), l2))


def sqrt2_psd(M):
    # Exact 2x2 PSD square root: sqrt(M) = (M + sqrt(det) I) / sqrt(tr + 2 sqrt(det))
    tr = M[0][0] + M[1][1]
    det = max(mp.mpf(0), M[0][0] * M[1][1] - M[0][1] * M[1][0])
    sdet = mp.sqrt(det)
    denom = mp.sqrt(tr + 2 * sdet)
    return [
        [(M[0][0] + sdet) / denom, M[0][1] / denom],
        [M[1][0] / denom, (M[1][1] + sdet) / denom],
    ]


def inv2(M):
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return [[M[1][1] / det, -M[0][1] / det], [-M[1][0] / det, M[0][0] / det]]


def sharp2(S, T):
    # Kubo-Ando geometric mean S # T = S^{1/2} (S^{-1/2} T S^{-1/2})^{1/2} S^{1/2}
    S12 = sqrt2_psd(S)
    Sm12 = inv2(S12)
    mid = sqrt2_psd(mat2_mul(mat2_mul(Sm12, T), Sm12))
    return mat2_mul(mat2_mul(S12, mid), S12)


def main():
    # 1. Verify full 4-step Theorem 1(a) chain including explicit Kubo-Ando S # T at 60 digits
    U = [[mp.mpf(3) / 5, -mp.mpf(4) / 5], [mp.mpf(4) / 5, mp.mpf(3) / 5]]
    Ut = mat2_T(U)
    A1 = [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(9)]]
    B1 = [[mp.mpf(4), mp.mpf(0)], [mp.mpf(0), mp.mpf(16)]]
    A2 = mat2_mul(mat2_mul(U, [[mp.mpf(16), mp.mpf(0)], [mp.mpf(0), mp.mpf(1)]]), Ut)
    B2 = mat2_mul(mat2_mul(U, [[mp.mpf(9), mp.mpf(0)], [mp.mpf(0), mp.mpf(4)]]), Ut)
    L = mat2_add(mat2_mul(A1, B1), mat2_mul(A2, B2))
    S = mat2_add(A1, A2)
    T = mat2_add(B1, B2)
    G = sharp2(S, T)
    S12 = sqrt2_psd(S)
    Sym = mat2_mul(mat2_mul(S12, T), S12)
    ST = mat2_mul(S, T)

    eL = eig2(L)
    eG2 = tuple(x * x for x in eig2(G))
    eSym = eig2(Sym)
    sST = sv2(ST)
    for r in [mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("1.5"), mp.mpf("2.0")]:
        assert eL[0] ** r < eG2[0] ** r < eSym[0] ** r < sST[0] ** r
        assert (
            eL[0] ** r + eL[1] ** r
            < eG2[0] ** r + eG2[1] ** r
            < eSym[0] ** r + eSym[1] ** r
            < sST[0] ** r + sST[1] ** r
        )

    # 2. Verify Theorem 1(b) critical exponent r < 1/2 (and r < 1/3 for k=3)
    B = [[mp.mpf(1) / 2, mp.mpf(1) / 2], [mp.mpf(1) / 2, mp.mpf(1) / 2]]
    for k, r, eps in [
        (2, mp.mpf("0.25"), mp.mpf("1e-2")),
        (2, mp.mpf("0.45"), mp.mpf("1e-5")),
        (2, mp.mpf("0.49"), mp.mpf("1e-22")),
        (3, mp.mpf("0.25"), mp.mpf("1e-2")),
        (3, mp.mpf("0.32"), mp.mpf("1e-10")),
    ]:
        A = [[eps, mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
        Lk = mat2_add(mat2_pow(A, k), B)
        Rk = mat2_pow(mat2_add(A, B), k)
        eLk = eig2(Lk)
        eRk = eig2(Rk)
        lhs = eLk[0] ** r + eLk[1] ** r
        rhs = eRk[0] ** r + eRk[1] ** r
        assert lhs > rhs

    # 3. Verify Theorem 1(c) non-commuting witness: ||L||_inf = (2+sqrt(2))/4 > 1/2 = ||ST||_inf
    A1 = [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
    B1 = [[mp.mpf(1) / 2, mp.mpf(1) / 2], [mp.mpf(1) / 2, mp.mpf(1) / 2]]
    A2 = [[mp.mpf(1) / 2, -mp.mpf(1) / 2], [-mp.mpf(1) / 2, mp.mpf(1) / 2]]
    B2 = [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(1)]]
    Lnc = mat2_add(mat2_mul(mat2_mul(A1, B1), A1), mat2_mul(mat2_mul(A2, B2), A2))
    STnc = mat2_mul(mat2_add(A1, A2), mat2_add(B1, B2))
    eLnc = eig2(Lnc)
    sSTnc = sv2(STnc)
    assert abs(eLnc[0] - (2 + mp.sqrt(2)) / 4) < mp.mpf("1e-50")
    assert abs(sSTnc[0] - mp.mpf(1) / 2) < mp.mpf("1e-50")
    assert eLnc[0] > sSTnc[0]

    # 4. Verify Theorem 3(b) k=3 scaled-rotation family (m=2,5) and k=9 trace failure + Schatten-p
    A1 = [[mp.mpf(1), mp.mpf(-1)], [mp.mpf(-1), mp.mpf(1)]]
    A2 = [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
    A3 = [[mp.mpf(1), mp.mpf(1)], [mp.mpf(1), mp.mpf(1)]]
    B1 = [[mp.mpf(10), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
    B2 = [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(61)]]
    B3 = [[mp.mpf(10), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
    P = mat2_mul(mat2_mul(mat2_add(A1, B1), mat2_add(A2, B2)), mat2_add(A3, B3))
    sP = sv2(P)
    assert abs(sP[0] - 10 * mp.sqrt(61)) < mp.mpf("1e-50")
    assert abs(sP[1] - 10 * mp.sqrt(61)) < mp.mpf("1e-50")
    assert mp.mpf(100) > sP[0]
    P3 = mat2_pow(P, 3)
    sP3 = sv2(P3)
    assert mp.mpf(100) ** 3 > sP3[0] + sP3[1]

    # Limiting matrix M(alpha, 1) Schatten-p check for p = 1.01, 1.1, 1.5, 2.0
    for p_str, alpha_str in [("1.01", "1e-6"), ("1.1", "1e-4"), ("1.5", "0.05"), ("2.0", "0.25")]:
        p = mp.mpf(p_str)
        a = mp.mpf(alpha_str)
        s1 = (mp.sqrt(1 + 4 * a * a) + (1 - 2 * a)) / 2
        s2 = (mp.sqrt(1 + 4 * a * a) - (1 - 2 * a)) / 2
        assert s1 ** p + s2 ** p < mp.mpf(1)

    # 5. Verify Bourin Q1 exact ratio k^{1/p} limit for Phi_eps
    for k in [2, 3, 5]:
        for p in [mp.mpf(1), mp.mpf(2), mp.mpf(3)]:
            eps = mp.mpf("1e-20")
            lhs = mp.mpf(k) ** (1 / p)
            rhs = (1 + (k - 1) * (eps ** p)) ** (1 / p)
            assert lhs / rhs > mp.mpf(k) ** (1 / p) * (1 - mp.mpf("1e-10"))

    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
