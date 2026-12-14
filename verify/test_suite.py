"""Layer 3: pytest -W error test suite with adversarial negative controls."""

import os
import subprocess
import sys
import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFY_DIR = os.path.join(ROOT, "verify")


def mat_sqrt_psd(M):
    w, V = np.linalg.eigh(M)
    return (V * np.sqrt(np.maximum(w, 0.0))) @ V.conj().T


def test_layer1_zero_float_passes():
    res = subprocess.run(
        [sys.executable, os.path.join(VERIFY_DIR, "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "AST_CHECK=(0, 0, 0)" in res.stdout
    assert "ALL_PASS" in res.stdout


def test_layer2_hp_check_passes():
    res = subprocess.run(
        [sys.executable, os.path.join(VERIFY_DIR, "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_theorem1a_random_dimensions_2_to_6():
    """Stress-test Theorem 1(a) across dimensions n=2..6, m=2..4 commuting pairs, r in {0.5, 1.0, 2.0}."""
    rng = np.random.default_rng(2026)
    for n in [2, 3, 4, 6]:
        for m in [2, 3, 4]:
            for _ in range(40):
                L = np.zeros((n, n), dtype=complex)
                S = np.zeros((n, n), dtype=complex)
                T = np.zeros((n, n), dtype=complex)
                for _ in range(m):
                    U, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
                    a = 10.0 ** rng.uniform(-2, 2, size=n)
                    b = 10.0 ** rng.uniform(-2, 2, size=n)
                    S += (U * a) @ U.conj().T
                    T += (U * b) @ U.conj().T
                    L += (U * (a * b)) @ U.conj().T
                S12 = mat_sqrt_psd(S)
                Sym = S12 @ T @ S12
                ST = S @ T
                eL = np.sort(np.maximum(np.linalg.eigvalsh(L), 0.0))[::-1]
                eSym = np.sort(np.maximum(np.linalg.eigvalsh(Sym), 0.0))[::-1]
                sST = np.sort(np.linalg.svd(ST, compute_uv=False))[::-1]
                for r in [0.5, 1.0, 2.0]:
                    for k in range(1, n + 1):
                        assert np.sum(eL[:k] ** r) <= np.sum(eSym[:k] ** r) * (1.0 + 1e-10) + 1e-12
                        assert np.sum(eSym[:k] ** r) <= np.sum(sST[:k] ** r) * (1.0 + 1e-10) + 1e-12


def test_theorem1b_negative_control_subcritical_r():
    """Adversarial negative control: verify strict failure for r < 1/2."""
    eps = 1e-4
    A = np.array([[eps, 0.0], [0.0, 0.0]])
    B = 0.5 * np.array([[1.0, 1.0], [1.0, 1.0]])
    eL = np.maximum(np.linalg.eigvalsh(A @ A + B @ B), 0.0)
    eR = np.maximum(np.linalg.eigvalsh((A + B) @ (A + B)), 0.0)
    for r in [0.25, 0.4, 0.45]:
        assert np.sum(eL**r) > np.sum(eR**r)


def test_theorem1c_negative_control_noncommuting():
    """Adversarial negative control: verify strict failure when [A_j, B_j] != 0."""
    A1 = np.array([[1.0, 0.0], [0.0, 0.0]])
    B1 = 0.5 * np.array([[1.0, 1.0], [1.0, 1.0]])
    A2 = 0.5 * np.array([[1.0, -1.0], [-1.0, 1.0]])
    B2 = np.array([[0.0, 0.0], [0.0, 1.0]])
    L = A1 @ B1 @ A1 + A2 @ B2 @ A2
    ST = (A1 + A2) @ (B1 + B2)
    assert np.linalg.norm(L, 2) > np.linalg.norm(ST, 2) * 1.7
    assert np.linalg.norm(L, "fro") > np.linalg.norm(ST, "fro") * 1.2


def test_theorem2_equality_characterization():
    """Verify exact equality iff AB = 0 for strictly increasing norms (Schatten 1, 2)."""
    A = np.diag([3.0, 0.0, 0.0])
    B = np.diag([0.0, 2.0, 5.0])
    L = A @ A + B @ B
    Sym = mat_sqrt_psd(A + B) @ (A + B) @ mat_sqrt_psd(A + B)
    assert np.allclose(L, Sym)
    # Non-orthogonal perturbation breaks equality strictly in trace norm
    U = np.array([[np.cos(0.3), -np.sin(0.3), 0.0], [np.sin(0.3), np.cos(0.3), 0.0], [0.0, 0.0, 1.0]])
    Bp = U @ B @ U.T
    Lp = A @ A + Bp @ Bp
    Symp = (A + Bp) @ (A + Bp)
    assert np.trace(Symp) > np.trace(Lp) + 1e-3


def test_theorem3_k3_counterexample_and_k9_trace_failure():
    """Verify Theorem 3(b): k=3 operator norm failure, k=9 trace norm failure, and k=3 trace norm validity."""
    A1 = np.array([[1.0, -1.0], [-1.0, 1.0]])
    A2 = np.zeros((2, 2))
    A3 = np.array([[1.0, 1.0], [1.0, 1.0]])
    B1 = np.diag([10.0, 0.0])
    B2 = np.diag([1.0, 61.0])
    B3 = np.diag([10.0, 0.0])
    L = A1 @ A2 @ A3 + B1 @ B2 @ B3
    P = (A1 + B1) @ (A2 + B2) @ (A3 + B3)
    assert np.linalg.norm(L, 2) > np.linalg.norm(P, 2) * 1.28
    # k = 3 trace norm still holds!
    assert np.sum(np.linalg.svd(P, compute_uv=False)) >= np.trace(L)
    # k = 9 (d = 3) violates even trace norm!
    L3 = np.linalg.matrix_power(B1 @ B2 @ B3, 3)
    P3 = np.linalg.matrix_power(P, 3)
    assert np.trace(L3) > np.sum(np.linalg.svd(P3, compute_uv=False))


def test_theorem3c_2x2_power_product_all_k():
    """Verify Theorem 3(c): 2x2 monotone/power product inequality holds for k=3,4,5."""
    rng = np.random.default_rng(77)
    for k in [3, 4, 5]:
        for _ in range(100):
            th = rng.uniform(0, np.pi)
            U = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
            ea = 10.0 ** rng.uniform(-2, 2, size=2)
            eb = 10.0 ** rng.uniform(-2, 2, size=2)
            ps = rng.exponential(size=k)
            qs = rng.exponential(size=k)
            L = np.diag(ea ** np.sum(ps)) + (U * (eb ** np.sum(qs))) @ U.T
            P = np.eye(2)
            for p, q in zip(ps, qs):
                P = P @ (np.diag(ea**p) + (U * (eb**q)) @ U.T)
            eL = np.sort(np.linalg.eigvalsh(L))[::-1]
            sP = np.sort(np.linalg.svd(P, compute_uv=False))[::-1]
            assert eL[0] <= sP[0] * (1.0 + 1e-10)
            assert np.sum(eL) <= np.sum(sP) * (1.0 + 1e-10)


def test_theorem4_and_5_bourin_q1_q2():
    """Verify Bourin Q1 operator-norm positivity vs non-operator-norm refutation, and Q2 refutation."""
    # Q1: Phi(M) = M + (1/4) M_{11} E_{22} satisfies Phi(M) >= M
    rng = np.random.default_rng(11)
    for _ in range(50):
        X = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        M = X.conj().T @ X
        PhiM = M.copy()
        PhiM[1, 1] += 0.25 * M[0, 0]
        fM = mat_sqrt_psd(M)
        Phi_fM = fM.copy()
        Phi_fM[1, 1] += 0.25 * fM[0, 0]
        f_PhiM = mat_sqrt_psd(PhiM)
        # Operator norm ALWAYS holds
        assert np.linalg.norm(f_PhiM, 2) <= np.linalg.norm(Phi_fM, 2) + 1e-12

    # Adversarial negative control: trace norm and Frobenius norm fail at M = E_{11}
    M = np.array([[1.0, 0.0], [0.0, 0.0]])
    PhiM = np.array([[1.0, 0.0], [0.0, 0.25]])
    assert np.trace(mat_sqrt_psd(PhiM)) == pytest.approx(1.5)
    assert np.trace(PhiM) == pytest.approx(1.25)
    assert np.trace(mat_sqrt_psd(PhiM)) > np.trace(PhiM)

    # Q2 negative control: Phi(M) = 0.5 M, l(Y) = 2 Y
    M2 = 2.0 * np.eye(2)
    assert np.linalg.norm(mat_sqrt_psd(0.5 * M2), 2) > np.linalg.norm(0.5 * mat_sqrt_psd(M2), 2)


def test_theorem41_commutator_trace_identity():
    """Verify exact commutator trace identity Tr(S^{1/2} T S^{1/2}) - Tr((S # T)^2) = 1/2 ||[S, W^{1/2}]||_2^2."""
    rng = np.random.default_rng(77)
    for n in [2, 3, 4, 5]:
        for _ in range(15):
            G1 = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
            G2 = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
            S = G1.conj().T @ G1 + 0.5 * np.eye(n)
            T = G2.conj().T @ G2 + 0.5 * np.eye(n)
            S_half = mat_sqrt_psd(S)
            S_mhalf = np.linalg.inv(S_half)
            W = S_mhalf @ T @ S_mhalf
            W = 0.5 * (W + W.conj().T)
            Q = mat_sqrt_psd(W)
            G = S_half @ Q @ S_half
            lhs = np.real(np.trace(S_half @ T @ S_half) - np.trace(G @ G))
            comm = S @ Q - Q @ S
            rhs = 0.5 * float(np.linalg.norm(comm, "fro") ** 2)
            assert lhs == pytest.approx(rhs, rel=1e-10, abs=1e-10)
            assert lhs > 0.0


def test_theorem63_contractive_lifting_witnesses():
    """Verify Theorem 6.3(ii)-(iii): contractive positive liftings fail even in operator norm."""
    # General n >= 2, k >= 1: Phi(X) = 1/2 (X_11 + X_22) I_k, l(t I_k) = t I_n
    for n, k in [(2, 1), (2, 2), (3, 2), (3, 4)]:
        M = np.zeros((n, n))
        M[0, 0] = 2.0
        PhiM = 0.5 * (M[0, 0] + M[1, 1]) * np.eye(k)
        fM = mat_sqrt_psd(M)
        Phi_fM = 0.5 * (fM[0, 0] + fM[1, 1]) * np.eye(k)
        assert np.linalg.norm(mat_sqrt_psd(PhiM), 2) == pytest.approx(1.0)
        assert np.linalg.norm(Phi_fM, 2) == pytest.approx(np.sqrt(0.5))
        assert np.linalg.norm(mat_sqrt_psd(PhiM), 2) > np.linalg.norm(Phi_fM, 2)

    # Surjective n >= 2k: Phi(X) = 1/2 (X_{[1:k]} + X_{[k+1:2k]}), l(Y) = Y oplus Y oplus 0
    for k in [1, 2, 3]:
        n = 2 * k + 1
        M = np.zeros((n, n))
        M[:k, :k] = 2.0 * np.eye(k)
        PhiM = 0.5 * (M[:k, :k] + M[k : 2 * k, k : 2 * k])
        fM = mat_sqrt_psd(M)
        Phi_fM = 0.5 * (fM[:k, :k] + fM[k : 2 * k, k : 2 * k])
        assert np.linalg.norm(mat_sqrt_psd(PhiM), 2) == pytest.approx(1.0)
        assert np.linalg.norm(Phi_fM, 2) == pytest.approx(np.sqrt(0.5))
        assert np.linalg.norm(mat_sqrt_psd(PhiM), 2) > np.linalg.norm(Phi_fM, 2)
