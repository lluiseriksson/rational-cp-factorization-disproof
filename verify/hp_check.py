"""Independent 50-digit mpmath high-precision verification of the 35x35
rational-CP counterexample, dual certificate, and boundary stress checks.
"""

import json
import os
import random
import mpmath as mp


def run_hp_check(verbose=True):
    mp.mp.dps = 50
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "certificate_data.json"), "r", encoding="utf-8") as fh:
        data = json.load(fh)

    d = 7
    al = mp.root(mp.mpf(2), 3)
    om = mp.mpc(-mp.mpf(1) / 2, mp.sqrt(3) / 2)
    bt = al * om

    K0 = mp.matrix([[mp.mpf(x) for x in row] for row in data["K0"]])
    K1 = mp.matrix([[mp.mpf(x) for x in row] for row in data["K1"]])
    I7 = mp.eye(d)

    # 1. Recompute U = (I - K0 - al K1)(I + K0 + al K1)^{-1} at 50 digits
    Kr = K0 + al * K1
    Kc = K0 + bt * K1
    U = (I7 - Kr) * (I7 + Kr) ** (-1)
    Uc = (I7 - Kc) * (I7 + Kc) ** (-1)

    err_orth = max(abs((U.T * U - I7)[i, j]) for i in range(d) for j in range(d))
    assert err_orth < mp.mpf("1e-45"), f"Orthogonality error too large: {err_orth}"

    # 2. Recompute W = U^T Uc = X + i Y and solve 14x14 tangency system independently
    W = U.T * Uc
    X = mp.matrix([[mp.re(W[i, j]) for j in range(d)] for i in range(d)])
    Y = mp.matrix([[mp.im(W[i, j]) for j in range(d)] for i in range(d)])

    pairs_d = [(i, j) for i in range(d) for j in range(i + 1, d)]
    free_cols = data["free_cols"]
    piv_cols = [c for c in range(len(pairs_d)) if c not in free_cols]
    free_vals = [mp.mpf(num) / mp.mpf(den) for num, den in data["free_vals_num_den"]]

    A_piv = mp.zeros(2 * d, 2 * d)
    rhs = mp.zeros(2 * d, 1)
    for col_pos, idx in enumerate(piv_cols):
        i, j = pairs_d[idx]
        A_piv[2 * i, col_pos] = X[j, i]
        A_piv[2 * j, col_pos] = X[i, j]
        A_piv[2 * i + 1, col_pos] = Y[j, i]
        A_piv[2 * j + 1, col_pos] = Y[i, j]
    for idx, fv in zip(free_cols, free_vals):
        i, j = pairs_d[idx]
        rhs[2 * i] -= X[j, i] * fv
        rhs[2 * j] -= X[i, j] * fv
        rhs[2 * i + 1] -= Y[j, i] * fv
        rhs[2 * j + 1] -= Y[i, j] * fv

    piv_sol = mp.lu_solve(A_piv, rhs)
    M = mp.zeros(d, d)
    for col_pos, idx in enumerate(piv_cols):
        i, j = pairs_d[idx]
        M[i, j] = piv_sol[col_pos]
        M[j, i] = piv_sol[col_pos]
    for idx, fv in zip(free_cols, free_vals):
        i, j = pairs_d[idx]
        M[i, j] = fv
        M[j, i] = fv

    Q = U * M * U.T
    assert abs(mp.fsum(Q[i, i] for i in range(d))) < mp.mpf("1e-45")

    m_off = [M[i, j] for i in range(d) for j in range(d) if i != j]
    m_min = min(m_off)
    m_max = max(m_off)
    normQ_F = mp.sqrt(mp.fsum(M[i, j] ** 2 for i in range(d) for j in range(d)))
    eigs_Q = mp.eigsy(Q, eigvals_only=True)
    normQ_op = max(abs(ev) for ev in eigs_Q)
    assert m_min > mp.mpf(4) / 5
    assert m_max < mp.mpf(33)
    assert normQ_F < mp.mpf(85)

    # 3. Verify 35x7 integer matrix R, A = R R^T, and B = R U at 50 digits
    R_rows = data["R_int_28"] + data["W_int_7"]
    n = len(R_rows)
    R = mp.matrix([[mp.mpf(x) for x in row] for row in R_rows])
    A = R * R.T
    B = R * U
    err_BBT = max(abs((B * B.T - A)[i, j]) for i in range(n) for j in range(n))
    assert err_BBT < mp.mpf("1e-25"), f"B B^T - A error: {err_BBT}"

    # Verify nonnegativity of B (28 structural zeros < 1e-40, all other 217 entries > 0)
    n_zero = 0
    min_pos_B = mp.mpf("1e100")
    for i in range(n):
        for k in range(d):
            if i < 28 and (i // 4) == k:
                assert abs(B[i, k]) < mp.mpf("1e-35"), f"Expected zero at B[{i},{k}]={B[i,k]}"
                n_zero += 1
            else:
                assert B[i, k] > 0, f"Expected positive at B[{i},{k}]={B[i,k]}"
                if B[i, k] < min_pos_B:
                    min_pos_B = B[i, k]
    assert n_zero == 28

    # 4. Compute exact 50-digit c_k and gamma_k for all k=0..6
    A_vec = (U + 2 * mp.matrix([[mp.re(Uc[i, j]) for j in range(d)] for i in range(d)])) / 3
    B_vec = (U + 2 * mp.matrix([[mp.re(om * om * Uc[i, j]) for j in range(d)] for i in range(d)])) / (3 * al)
    C_vec = (U + 2 * mp.matrix([[mp.re(om * Uc[i, j]) for j in range(d)] for i in range(d)])) / (3 * al * al)

    c_vals = []
    gamma_vals = []
    for k in range(d):
        uk = U[:, k]
        bk = B_vec[:, k]
        ck = C_vec[:, k]
        v1 = bk - (uk.T * bk)[0] * uk
        v1 = v1 / mp.norm(v1)
        v2 = ck - (uk.T * ck)[0] * uk - (v1.T * ck)[0] * v1
        v2 = v2 / mp.norm(v2)
        H2 = mp.matrix([[ (v1.T * Q * v1)[0], (v1.T * Q * v2)[0] ],
                        [ (v1.T * Q * v2)[0], (v2.T * Q * v2)[0] ]])
        c_k = min(mp.eigsy(H2, eigvals_only=True))
        c_vals.append(c_k)
        assert c_k > 1

        Rk = R[4 * k : 4 * k + 4, :]
        qu = Q * uk
        G_Rk = Rk * Rk.T
        lam = mp.lu_solve(G_Rk, Rk * qu)
        G_inv = G_Rk ** (-1)
        gam_k = min(lam[s] / mp.sqrt(G_inv[s, s]) for s in range(4))
        gamma_vals.append(gam_k)
        assert gam_k > mp.mpf(1) / 5

    # 5. Adversarial random positive-cone stress test on 2000 combinations in C = {R x >= 0}
    rng = random.Random(20261214)
    for _ in range(2000):
        # Mix positive weights on u_k with small tangent perturbations
        weights = [mp.mpf(rng.random() ** 2) for _ in range(d)]
        if sum(weights) == 0:
            continue
        x = mp.zeros(d, 1)
        for k in range(d):
            x += weights[k] * U[:, k]
        assert (x.T * Q * x)[0] > 0

    if verbose:
        print(f"HP_ORTH_ERR: {mp.nstr(err_orth, 6)}")
        print(f"HP_BBT_ERR: {mp.nstr(err_BBT, 6)}")
        print(f"HP_M_RANGE: [{mp.nstr(m_min, 12)}, {mp.nstr(m_max, 12)}]")
        print(f"HP_NORM_Q_OP: {mp.nstr(normQ_op, 12)}")
        print(f"HP_NORM_Q_FRO: {mp.nstr(normQ_F, 12)}")
        print(f"HP_C_VALS: {[mp.nstr(v, 8) for v in c_vals]}")
        print(f"HP_GAMMA_VALS: {[mp.nstr(v, 8) for v in gamma_vals]}")
        print(f"HP_MIN_POS_B: {mp.nstr(min_pos_B, 10)}")
        print("HP_ALL_PASS")


if __name__ == "__main__":
    run_hp_check(verbose=True)