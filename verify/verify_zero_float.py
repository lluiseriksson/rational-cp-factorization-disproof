"""Standalone zero-float exact algebraic and rational-interval certificate
for the disproof of the Berman-Dur-Shaked-Monderer Rational CP Conjecture.

Pure Python standard library (ast, fractions, json, os, sys) only:
zero float literals, zero float/math/numpy/scipy imports, AST (0, 0, 0).
"""

import ast
import json
import os
import sys
from fractions import Fraction


def igcd(a, b):
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def ilcm(a, b):
    if a == 0 or b == 0:
        return 0
    return abs(a // igcd(a, b) * b)


def check_ast_zero_float(filepath):
    """Verify strict AST (0, 0, 0): 0 float literals, 0 banned imports, 0 banned calls."""
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics", "random"}
    banned_calls = {"float", "complex", "round"}
    n_floats = 0
    n_banned_imports = 0
    n_banned_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            n_floats += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_modules:
                    n_banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in banned_modules:
                    n_banned_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                n_banned_calls += 1
    return (n_floats, n_banned_imports, n_banned_calls)


# Exact arithmetic in K = Q(alpha), alpha^3 = 2.
# Elements are 3-tuples (x0, x1, x2) of Fractions representing x0 + x1*alpha + x2*alpha^2.
ZERO = (Fraction(0), Fraction(0), Fraction(0))
ONE = (Fraction(1), Fraction(0), Fraction(0))


def qfrom_int(n):
    return (Fraction(n), Fraction(0), Fraction(0))


def qfrom_frac(f):
    return (f, Fraction(0), Fraction(0))


def qadd(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def qsub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def qmul(a, b):
    return (
        a[0] * b[0] + 2 * (a[1] * b[2] + a[2] * b[1]),
        a[0] * b[1] + a[1] * b[0] + 2 * a[2] * b[2],
        a[0] * b[2] + a[1] * b[1] + a[2] * b[0],
    )


def qnorm(a):
    a0, a1, a2 = a
    return a0 * a0 * a0 + 2 * a1 * a1 * a1 + 4 * a2 * a2 * a2 - 6 * a0 * a1 * a2


def qinv(a):
    a0, a1, a2 = a
    n = qnorm(a)
    if n == 0:
        raise ZeroDivisionError("Zero norm in Q(2^{1/3})")
    return (
        (a0 * a0 - 2 * a1 * a2) / n,
        (2 * a2 * a2 - a0 * a1) / n,
        (a1 * a1 - a0 * a2) / n,
    )


def mat_mul_qa(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    C = [[ZERO for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = ZERO
            for t in range(k):
                s = qadd(s, qmul(A[i][t], B[t][j]))
            C[i][j] = s
    return C


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_inv_qa(A):
    n = len(A)
    M = [
        [A[i][j] for j in range(n)] + [ONE if i == j else ZERO for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != ZERO:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix over Q(2^{1/3})")
        M[col], M[piv] = M[piv], M[col]
        invp = qinv(M[col][col])
        M[col] = [qmul(x, invp) for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != ZERO:
                fac = M[r][col]
                M[r] = [qsub(M[r][j], qmul(fac, M[col][j])) for j in range(2 * n)]
    return [row[n:] for row in M]


def rat_solve(A, b):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            raise ValueError("Singular rational linear system")
        M[c], M[piv] = M[piv], M[c]
        invp = Fraction(1, 1) / M[c][c]
        M[c] = [x * invp for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[c][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def rat_solve_qa(A, b_qa):
    sol0 = rat_solve(A, [x[0] for x in b_qa])
    sol1 = rat_solve(A, [x[1] for x in b_qa])
    sol2 = rat_solve(A, [x[2] for x in b_qa])
    return [(sol0[i], sol1[i], sol2[i]) for i in range(len(b_qa))]


def int_det(M):
    """Exact integer determinant via Bareiss fraction-free Gaussian elimination."""
    n = len(M)
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pk - A[i][k] * A[k][j]) // prev_piv
            A[i][k] = 0
        prev_piv = pk
    return sign * A[n - 1][n - 1]


def exact_cbrt2_interval(scale_pow=30):
    """Certify AL_LO < 2^{1/3} < AL_HI via pure integer cubing."""
    q = 10 ** scale_pow
    target = 2 * (q * q * q)
    lo = q
    hi = 2 * q
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= target:
            lo = mid
        else:
            hi = mid
    assert lo * lo * lo < target < (lo + 1) * (lo + 1) * (lo + 1)
    return Fraction(lo, q), Fraction(lo + 1, q)


def qalpha_interval(x, al_lo, al_hi):
    al2_lo = al_lo * al_lo
    al2_hi = al_hi * al_hi
    x0, x1, x2 = x
    lo = x0 + (x1 * al_lo if x1 >= 0 else x1 * al_hi) + (x2 * al2_lo if x2 >= 0 else x2 * al2_hi)
    hi = x0 + (x1 * al_hi if x1 >= 0 else x1 * al_lo) + (x2 * al2_hi if x2 >= 0 else x2 * al2_lo)
    assert lo <= hi
    return lo, hi


def dot_qa(x, y):
    s = ZERO
    for i in range(len(x)):
        s = qadd(s, qmul(x[i], y[i]))
    return s


def qform_qa(Q, x, y):
    d = len(Q)
    Qy = [dot_qa(Q[i], y) for i in range(d)]
    return dot_qa(x, Qy)


def load_certificate_data(path=None):
    if path is None:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate_data.json")
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def verify_all(data=None, verbose=True):
    if data is None:
        data = load_certificate_data()

    d = 7
    K0 = data["K0"]
    K1 = data["K1"]
    free_cols = data["free_cols"]
    free_vals = [Fraction(num, den) for num, den in data["free_vals_num_den"]]
    R_int_28 = data["R_int_28"]
    W_int_7 = data["W_int_7"]
    S_scale = int(data["S_scale"])

    consts = data["constants"]
    L_bound = Fraction(*consts["L"])
    m0_bound = Fraction(*consts["m0"])
    Mmax_bound = Fraction(*consts["Mmax"])
    c0_bound = Fraction(*consts["c0"])
    gamma0 = Fraction(*consts["gamma0"])
    delta = Fraction(*consts["delta"])
    eps = Fraction(*consts["eps"])

    # 1. Exact rational interval for alpha = 2^{1/3}
    al_lo, al_hi = exact_cbrt2_interval(30)

    # 2. Verify skew-symmetry of K0, K1 and build exact Cayley orthogonal U in O(7) cap Q(alpha)^{7x7}
    assert len(K0) == d and len(K1) == d
    for i in range(d):
        assert K0[i][i] == 0 and K1[i][i] == 0
        for j in range(d):
            assert K0[i][j] == -K0[j][i]
            assert K1[i][j] == -K1[j][i]

    IpK = [
        [(Fraction(1 if i == j else 0) + Fraction(K0[i][j]), Fraction(K1[i][j]), Fraction(0)) for j in range(d)]
        for i in range(d)
    ]
    ImK = [
        [(Fraction(1 if i == j else 0) - Fraction(K0[i][j]), Fraction(-K1[i][j]), Fraction(0)) for j in range(d)]
        for i in range(d)
    ]
    U = mat_mul_qa(ImK, mat_inv_qa(IpK))
    UT = mat_T(U)
    UTU = mat_mul_qa(UT, U)
    UUT = mat_mul_qa(U, UT)
    for i in range(d):
        for j in range(d):
            target = ONE if i == j else ZERO
            assert UTU[i][j] == target, f"U^T U != I at ({i},{j})"
            assert UUT[i][j] == target, f"U U^T != I at ({i},{j})"

    common_den_U = 1
    for i in range(d):
        for j in range(d):
            for t in range(3):
                common_den_U = ilcm(common_den_U, U[i][j][t].denominator)

    # 3. Exact Galois conjugate decomposition W = U^T sigma(U) = X + i*sqrt(3)*Yt
    U_re = [[(U[i][j][0], -U[i][j][1] / 2, -U[i][j][2] / 2) for j in range(d)] for i in range(d)]
    U_im = [[(Fraction(0), U[i][j][1] / 2, -U[i][j][2] / 2) for j in range(d)] for i in range(d)]
    X_ex = mat_mul_qa(UT, U_re)
    Yt_ex = mat_mul_qa(UT, U_im)

    # 4. Exact solution of the 14 tangency equations (M X)_{kk} = 0, (M Yt)_{kk} = 0 over Q(alpha)
    pairs_d = [(i, j) for i in range(d) for j in range(i + 1, d)]
    nvars = len(pairs_d)
    Eq_ex = [[ZERO for _ in range(nvars)] for _ in range(2 * d)]
    for idx, (i, j) in enumerate(pairs_d):
        Eq_ex[2 * i][idx] = X_ex[j][i]
        Eq_ex[2 * j][idx] = X_ex[i][j]
        Eq_ex[2 * i + 1][idx] = Yt_ex[j][i]
        Eq_ex[2 * j + 1][idx] = Yt_ex[i][j]

    Rmat = [row[:] for row in Eq_ex]
    piv_cols = []
    row_idx = 0
    for col in range(nvars):
        piv = None
        for r in range(row_idx, 2 * d):
            if Rmat[r][col] != ZERO:
                piv = r
                break
        if piv is None:
            continue
        Rmat[row_idx], Rmat[piv] = Rmat[piv], Rmat[row_idx]
        invp = qinv(Rmat[row_idx][col])
        Rmat[row_idx] = [qmul(x, invp) for x in Rmat[row_idx]]
        for r in range(2 * d):
            if r != row_idx and Rmat[r][col] != ZERO:
                fac = Rmat[r][col]
                Rmat[r] = [qsub(Rmat[r][j], qmul(fac, Rmat[row_idx][j])) for j in range(nvars)]
        piv_cols.append(col)
        row_idx += 1

    computed_free = [c for c in range(nvars) if c not in piv_cols]
    assert computed_free == free_cols, f"Free columns mismatch: {computed_free} vs {free_cols}"

    m_ex = [None] * nvars
    for c, fv in zip(free_cols, free_vals):
        m_ex[c] = qfrom_frac(fv)
    for r, pc in enumerate(piv_cols):
        s = ZERO
        for fc in free_cols:
            s = qsub(s, qmul(Rmat[r][fc], m_ex[fc]))
        m_ex[pc] = s

    M_ex = [[ZERO for _ in range(d)] for _ in range(d)]
    for idx, (i, j) in enumerate(pairs_d):
        M_ex[i][j] = m_ex[idx]
        M_ex[j][i] = m_ex[idx]

    # Verify exact tangency and M bounds
    MX_ex = mat_mul_qa(M_ex, X_ex)
    MY_ex = mat_mul_qa(M_ex, Yt_ex)
    for k in range(d):
        assert M_ex[k][k] == ZERO
        assert MX_ex[k][k] == ZERO
        assert MY_ex[k][k] == ZERO

    m_min_lo = None
    m_max_hi = None
    for i in range(d):
        for j in range(d):
            if i != j:
                lo, hi = qalpha_interval(M_ex[i][j], al_lo, al_hi)
                assert lo > m0_bound, f"M[{i},{j}] lower bound fails m0"
                assert hi < Mmax_bound, f"M[{i},{j}] upper bound fails Mmax"
                if m_min_lo is None or lo < m_min_lo:
                    m_min_lo = lo
                if m_max_hi is None or hi > m_max_hi:
                    m_max_hi = hi

    # 5. Construct Q = U M U^T, verify tr(Q) = 0, Q u_k perp Pi_k, and ||Q||_F^2 = tr(M^2) < L^2
    Q_ex = mat_mul_qa(mat_mul_qa(U, M_ex), UT)
    trQ = ZERO
    for i in range(d):
        trQ = qadd(trQ, Q_ex[i][i])
        for j in range(d):
            assert Q_ex[i][j] == Q_ex[j][i]
    assert trQ == ZERO

    trM2 = ZERO
    for i in range(d):
        for j in range(d):
            trM2 = qadd(trM2, qmul(M_ex[i][j], M_ex[i][j]))
    trM2_lo, trM2_hi = qalpha_interval(trM2, al_lo, al_hi)
    assert trM2_hi < L_bound * L_bound

    # 6. Verify exact tangency Q u_k perp {a_k, b_k, c_k}, linear independence of (a_k, b_k, c_k),
    #    and exact 2x2 Sylvester criterion H_k - c0 * G_k > 0 on Pi_k cap u_k^perp
    for k in range(d):
        uk = [U[i][k] for i in range(d)]
        ak = [qfrom_frac(U[i][k][0]) for i in range(d)]
        bk = [qfrom_frac(U[i][k][1]) for i in range(d)]
        ck = [qfrom_frac(U[i][k][2]) for i in range(d)]
        assert qform_qa(Q_ex, uk, ak) == ZERO
        assert qform_qa(Q_ex, uk, bk) == ZERO
        assert qform_qa(Q_ex, uk, ck) == ZERO

        dot_ub = dot_qa(uk, bk)
        dot_uc = dot_qa(uk, ck)
        v1 = [qsub(bk[i], qmul(dot_ub, uk[i])) for i in range(d)]
        v2 = [qsub(ck[i], qmul(dot_uc, uk[i])) for i in range(d)]
        g11, g12, g22 = dot_qa(v1, v1), dot_qa(v1, v2), dot_qa(v2, v2)
        h11, h12, h22 = qform_qa(Q_ex, v1, v1), qform_qa(Q_ex, v1, v2), qform_qa(Q_ex, v2, v2)

        detG = qsub(qmul(g11, g22), qmul(g12, g12))
        assert qalpha_interval(g11, al_lo, al_hi)[0] > 0
        assert qalpha_interval(detG, al_lo, al_hi)[0] > 0

        d11 = qsub(h11, qmul(qfrom_frac(c0_bound), g11))
        d12 = qsub(h12, qmul(qfrom_frac(c0_bound), g12))
        d22 = qsub(h22, qmul(qfrom_frac(c0_bound), g22))
        detD = qsub(qmul(d11, d22), qmul(d12, d12))
        assert qalpha_interval(d11, al_lo, al_hi)[0] > 0
        assert qalpha_interval(detD, al_lo, al_hi)[0] > 0

    # 7. Verify all 28 integer facet rows r_{k, s} in Pi_k^perp cap Z^7 and exact gamma_k^2 > gamma0^2
    assert len(R_int_28) == 28
    gamma_sq_min = None
    for k in range(d):
        R_k = R_int_28[4 * k : 4 * k + 4]
        A_k = [U[i][k][0] for i in range(d)]
        B_k = [U[i][k][1] for i in range(d)]
        C_k = [U[i][k][2] for i in range(d)]

        for r_vec in R_k:
            assert len(r_vec) == d
            # Exact orthogonality to Pi_k = span(a_k, b_k, c_k)
            assert sum(r_vec[i] * A_k[i] for i in range(d)) == 0
            assert sum(r_vec[i] * B_k[i] for i in range(d)) == 0
            assert sum(r_vec[i] * C_k[i] for i in range(d)) == 0
            # Strict positivity on u_j for all j != k
            for j in range(d):
                if j == k:
                    continue
                dot_rj = dot_qa([qfrom_int(x) for x in r_vec], [U[i][j] for i in range(d)])
                assert qalpha_interval(dot_rj, al_lo, al_hi)[0] > 0

        # Exact Q u_k = sum_{s=0}^3 lam_s r_{k, s} and dual-basis bound gamma_k^2 > gamma0^2
        uk = [U[i][k] for i in range(d)]
        qu_qa = [dot_qa(Q_ex[i], uk) for i in range(d)]
        G_Rk = [
            [Fraction(sum(R_k[p][i] * R_k[q][i] for i in range(d))) for q in range(4)]
            for p in range(4)
        ]
        assert int_det([[int(G_Rk[p][q]) for q in range(4)] for p in range(4)]) > 0
        rhs_qa = [dot_qa([qfrom_int(x) for x in R_k[p]], qu_qa) for p in range(4)]
        lam_qa = rat_solve_qa(G_Rk, rhs_qa)

        for i in range(d):
            recon = ZERO
            for s in range(4):
                recon = qadd(recon, qmul(lam_qa[s], qfrom_int(R_k[s][i])))
            assert recon == qu_qa[i], f"Q u_{k} exact reconstruction failed at i={i}"

        for s in range(4):
            lam_lo, _ = qalpha_interval(lam_qa[s], al_lo, al_hi)
            assert lam_lo > 0, f"lam[{k},{s}] not positive"
            e_s = [Fraction(1 if i == s else 0) for i in range(4)]
            col_inv = rat_solve(G_Rk, e_s)
            bnorm_sq = col_inv[s]
            assert bnorm_sq > 0
            ratio_lo = qalpha_interval(qmul(lam_qa[s], lam_qa[s]), al_lo, al_hi)[0] / bnorm_sq
            assert ratio_lo > gamma0 * gamma0, f"gamma_{k},{s}^2 <= gamma0^2"
            if gamma_sq_min is None or ratio_lo < gamma_sq_min:
                gamma_sq_min = ratio_lo

    # 8. Verify all 7 integer corner rows W_int_7, rank(R_35) = 7, and ||S^{-1} w_k - u_k||_2^2 < eps^2
    assert len(W_int_7) == d
    det_W = int_det(W_int_7)
    assert det_W != 0, "Corner block W_int_7 is singular"

    max_corner_err_sq = Fraction(0)
    for k in range(d):
        w_int = W_int_7[k]
        assert len(w_int) == d
        w_rat = [Fraction(x, S_scale) for x in w_int]
        for j in range(d):
            dot_wj = dot_qa([qfrom_frac(x) for x in w_rat], [U[i][j] for i in range(d)])
            assert qalpha_interval(dot_wj, al_lo, al_hi)[0] > 0
        diff_sq = ZERO
        for i in range(d):
            df = qsub(qfrom_frac(w_rat[i]), U[i][k])
            diff_sq = qadd(diff_sq, qmul(df, df))
        _, diff_hi = qalpha_interval(diff_sq, al_lo, al_hi)
        assert diff_hi < eps * eps
        if diff_hi > max_corner_err_sq:
            max_corner_err_sq = diff_hi

    # 9. Verify pure rational Case B and Case A global copositivity margin inequalities
    coeff_B = 2 * L_bound * L_bound / c0_bound + L_bound
    lhs_B = 4 * (1 - delta * delta) * gamma0 * gamma0
    rhs_B = (coeff_B * delta) * (coeff_B * delta)
    assert lhs_B > rhs_B, "Case B margin inequality failed"

    lhs_A = 4 * m0_bound * m0_bound * (1 - 6 * eps * eps) * (delta * delta - 6 * eps * eps) / 42
    rhs_A = 1008 * Mmax_bound * Mmax_bound * eps * eps
    assert lhs_A > rhs_A, "Case A margin inequality failed"

    # 10. Form A = R_35 R_35^T in Z^{35x35} and B = R_35 U in Q(alpha)_{>=0}^{35x7}; verify B B^T = A identically!
    R_35 = R_int_28 + W_int_7
    n = len(R_35)
    assert n == 35
    A_35 = [[sum(R_35[i][t] * R_35[j][t] for t in range(d)) for j in range(n)] for i in range(n)]
    min_A = min(A_35[i][j] for i in range(n) for j in range(n))
    max_A = max(A_35[i][j] for i in range(n) for j in range(n))
    assert min_A > 0, "Expected strictly positive integer matrix A_35"

    # Compute B = R_35 U over Q(alpha) and verify entrywise nonnegativity and B B^T == A_35 identically!
    R_35_qa = [[qfrom_int(R_35[i][t]) for t in range(d)] for i in range(n)]
    B_qa = mat_mul_qa(R_35_qa, U)
    zero_entries_B = 0
    for i in range(n):
        for k in range(d):
            if B_qa[i][k] == ZERO:
                zero_entries_B += 1
            else:
                lo, _ = qalpha_interval(B_qa[i][k], al_lo, al_hi)
                assert lo > 0, f"B[{i},{k}] not nonnegative!"
    assert zero_entries_B == 28  # Exactly 4 zeros per column (from the 4 rows in Pi_k^perp)

    BBT = mat_mul_qa(B_qa, mat_T(B_qa))
    for i in range(n):
        for j in range(n):
            assert BBT[i][j] == qfrom_int(A_35[i][j]), f"B B^T != A at ({i},{j})"

    # 11. Verify irrationality of coordinate ratios of EVERY column u_k (in fact u_k[1]/u_k[0] not in Q)
    for k in range(d):
        # Pick first coordinate q with u_k[q] != 0
        q_idx = next(i for i in range(d) if U[i][k] != ZERO)
        inv_uq = qinv(U[q_idx][k])
        has_irrational = False
        for p_idx in range(d):
            ratio = qmul(U[p_idx][k], inv_uq)
            if ratio[1] != 0 or ratio[2] != 0:
                has_irrational = True
                break
        assert has_irrational, f"Column u_{k} has all rational ratios!"

    summary = {
        "n": n,
        "rank": d,
        "common_den_U": common_den_U,
        "trM2_lt_7225": trM2_hi < 7225,
        "coeff_B": int(coeff_B),
        "det_W_nonzero": det_W != 0,
        "min_A": min_A,
        "max_A": max_A,
        "zero_entries_B": zero_entries_B,
        "lhs_B_gt_rhs_B": lhs_B > rhs_B,
        "lhs_A_gt_rhs_A": lhs_A > rhs_A,
    }
    if verbose:
        ast_tuple = check_ast_zero_float(os.path.abspath(__file__))
        print(f"AST_ZERO_FLOAT_AUDIT: {ast_tuple}")
        assert ast_tuple == (0, 0, 0), f"AST zero-float audit failed: {ast_tuple}"
        print(f"EXACT_U_COMMON_DENOMINATOR: {common_den_U}")
        print(f"EXACT_DET_W7_DIGITS: {len(str(abs(det_W)))}")
        print(f"EXACT_A35_MIN_ENTRY: {min_A}")
        print(f"EXACT_A35_MAX_ENTRY: {max_A}")
        print(f"EXACT_B_ZERO_ENTRIES: {zero_entries_B}")
        print(f"EXACT_COEFF_B: {int(coeff_B)}")
        print("ZERO_FLOAT_ALL_PASS")
    return summary


if __name__ == "__main__":
    verify_all(verbose=True)