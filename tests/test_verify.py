"""Pytest verification suite with adversarial negative controls for:
1. Theorem 1: 35x35 integer counterexample to Berman-Dur-Shaked-Monderer (2015).
2. Theorem 2: Galois-trace obstruction for totally real fields.
3. Theorem 3: Positive resolution for all rank <= 3 rational CP matrices.
"""

import copy
import os
import sys
from fractions import Fraction
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check  # noqa: E402


def test_ast_zero_float_strict():
    path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert vzf.check_ast_zero_float(path) == (0, 0, 0)


def test_zero_float_certificate_passes():
    summary = vzf.verify_all(verbose=False)
    assert summary["n"] == 35
    assert summary["rank"] == 7
    assert summary["common_den_U"] == 164261
    assert summary["min_A"] == 22366
    assert summary["zero_entries_B"] == 28
    assert summary["coeff_B"] == 14535
    assert summary["det_W_nonzero"] is True
    assert summary["lhs_B_gt_rhs_B"] is True
    assert summary["lhs_A_gt_rhs_A"] is True


def test_hp_check_50_digits_passes():
    hp_check.run_hp_check(verbose=False)


# --- Adversarial Negative Controls ---

def test_negative_control_perturbed_K0_rejected():
    data = copy.deepcopy(vzf.load_certificate_data())
    # Break skew-symmetry slightly -> must fail
    data["K0"][0][1] += 1
    with pytest.raises(AssertionError):
        vzf.verify_all(data=data, verbose=False)


def test_negative_control_perturbed_facet_row_off_Pi_k_perp_rejected():
    data = copy.deepcopy(vzf.load_certificate_data())
    # Perturb a single entry of R_int_28[0] by +1 -> breaks exact orthogonality to Pi_0
    data["R_int_28"][0][0] += 1
    with pytest.raises(AssertionError):
        vzf.verify_all(data=data, verbose=False)


def test_negative_control_weakened_delta_breaks_case_B():
    data = copy.deepcopy(vzf.load_certificate_data())
    # Increase delta past delta_max -> Case B inequality must fail
    data["constants"]["delta"] = [1, 1000]
    with pytest.raises(AssertionError):
        vzf.verify_all(data=data, verbose=False)


def test_negative_control_weakened_eps_breaks_case_A():
    data = copy.deepcopy(vzf.load_certificate_data())
    # Increase eps past eps_max -> Case A inequality must fail
    data["constants"]["eps"] = [1, 1000000]
    with pytest.raises(AssertionError):
        vzf.verify_all(data=data, verbose=False)


def test_negative_control_singular_corner_block_rejected():
    data = copy.deepcopy(vzf.load_certificate_data())
    data["W_int_7"][6] = list(data["W_int_7"][0])
    with pytest.raises(AssertionError):
        vzf.verify_all(data=data, verbose=False)


def test_negative_control_galois_trace_forbids_totally_real_quadratic():
    """Verify Theorem 2 algebraically on a concrete quadratic orthogonal matrix U in Q(sqrt(3))^{4x4}:
    for ANY zero-diagonal symmetric M4, sum_k sigma(u_k)^T Q sigma(u_k) = tr(W^T M4 W) = tr(M4) = 0,
    so all four diagonal entries cannot be strictly positive simultaneously.
    """
    # Represent Q(sqrt(3)) as pairs (a, b) = a + b*sqrt(3)
    def q3_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def q3_mul(x, y): return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def q3_sig(x): return (x[0], -x[1])

    # U = (R_60 (+) R_60) * H, where R_60 = [[1/2, -sqrt(3)/2], [sqrt(3)/2, 1/2]]
    c = (Fraction(1, 2), Fraction(0))
    s = (Fraction(0), Fraction(1, 2))
    ns = (Fraction(0), Fraction(-1, 2))
    z = (Fraction(0), Fraction(0))
    B = [
        [c, ns, z, z],
        [s,  c, z, z],
        [z,  z, c, ns],
        [z,  z, s,  c],
    ]
    H_int = [
        [1,  1,  1,  1],
        [1,  1, -1, -1],
        [1, -1,  1, -1],
        [1, -1, -1,  1],
    ]
    H = [[(Fraction(H_int[i][j], 2), Fraction(0)) for j in range(4)] for i in range(4)]
    U = [[(Fraction(0), Fraction(0)) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            acc = z
            for t in range(4):
                acc = q3_add(acc, q3_mul(B[i][t], H[t][j]))
            U[i][j] = acc
    W = [[(Fraction(0), Fraction(0)) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            acc = z
            for t in range(4):
                acc = q3_add(acc, q3_mul(U[t][i], q3_sig(U[t][j])))
            W[i][j] = acc
    # Arbitrary symmetric zero-diagonal M4 with strictly positive off-diagonal entries
    M4 = [
        [0, 10, 1, 2],
        [10, 0, 3, 4],
        [1, 3, 0, 11],
        [2, 4, 11, 0],
    ]
    tr_val = z
    for k in range(4):
        # (W^T M4 W)_{kk} = sum_{i,j} W[i][k] * M4[i][j] * W[j][k]
        dk = z
        for i in range(4):
            for j in range(4):
                if M4[i][j] != 0:
                    term = q3_mul(W[i][k], W[j][k])
                    term = (term[0] * M4[i][j], term[1] * M4[i][j])
                    dk = q3_add(dk, term)
        tr_val = q3_add(tr_val, dk)
    assert tr_val == z


def test_theorem_3_rank_3_boundary_rational_cp_splitting():
    """Verify Theorem 3 constructive rational splitting for signature (+, 0, -) boundary case:
    G = G1(r1) + G2(r - r1) where F1, F2 are 2D rational faces of P* meeting along e2.
    """
    # G in basis (e1, e2, e3) with G1 on span(e1, e2), G2 on span(e2, e3)
    p1 = Fraction(5, 1)
    q1 = Fraction(3, 1)
    p2 = Fraction(7, 1)
    q2 = Fraction(4, 1)
    r = Fraction(5, 1)  # r1_min = q1^2/p1 = 9/5 = 1.8, r2_min = q2^2/p2 = 16/7 ~ 2.2857; 1.8 + 2.2857 = 4.0857 < 5!
    # Pick rational r1 in [9/5, 5 - 16/7] = [9/5, 19/7]
    lo = q1 * q1 / p1
    hi = r - q2 * q2 / p2
    assert lo < hi
    r1 = lo  # exact rational endpoint (makes G1 rank 1, G2 rank 2!)
    r2 = r - r1
    assert p1 * r1 - q1 * q1 >= 0
    assert p2 * r2 - q2 * q2 >= 0

    # Construct exact rational CP factorization of G = sum alpha_t v_t v_t^T with alpha_t in Q_{>0}, v_t in Q^3
    # G1 = (1/p1) (p1, q1, 0)^T (p1, q1, 0) + ((p1 r1 - q1^2)/p1) e2 e2^T
    # G2 = (1/p2) (0, q2, p2)^T (0, q2, p2) + ((p2 r2 - q2^2)/p2) e2 e2^T
    terms = [
        (Fraction(1, 1) / p1, [p1, q1, Fraction(0)]),
        ((p1 * r1 - q1 * q1) / p1, [Fraction(0), Fraction(1), Fraction(0)]),
        (Fraction(1, 1) / p2, [Fraction(0), q2, p2]),
        ((p2 * r2 - q2 * q2) / p2, [Fraction(0), Fraction(1), Fraction(0)]),
    ]
    G_recon = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for alpha_t, v in terms:
        assert alpha_t >= 0
        for i in range(3):
            for j in range(3):
                G_recon[i][j] += alpha_t * v[i] * v[j]
    G_target = [
        [p1, q1, Fraction(0)],
        [q1, r, q2],
        [Fraction(0), q2, p2],
    ]
    assert G_recon == G_target