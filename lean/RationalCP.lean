/-
  RationalCP.lean
  Pure Init-only Lean 4.36.0 formalization accompanying:
  "Disproof of the Rational Completely Positive Factorization Conjecture,
   Cubic-Field Galois Obstruction, and Positive Resolution for Rank at Most Three"
  Author: Lluis Eriksson
  Constructive kernel proofs; axioms <= {propext, Quot.sound}.
-/

namespace RationalCP

/-! ## 1. Exact Cubic Ring Z[alpha] (alpha^3 = 2) and Field Generation Identity -/

structure ZAlpha where
  a0 : Int
  a1 : Int
  a2 : Int
  deriving DecidableEq, Repr

def ZAlpha.add (x y : ZAlpha) : ZAlpha :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2⟩

def ZAlpha.sub (x y : ZAlpha) : ZAlpha :=
  ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2⟩

def ZAlpha.mul (x y : ZAlpha) : ZAlpha :=
  ⟨x.a0 * y.a0 + 2 * (x.a1 * y.a2 + x.a2 * y.a1),
   x.a0 * y.a1 + x.a1 * y.a0 + 2 * x.a2 * y.a2,
   x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0⟩

def ZAlpha.norm (x : ZAlpha) : Int :=
  x.a0 * x.a0 * x.a0 + 2 * x.a1 * x.a1 * x.a1 + 4 * x.a2 * x.a2 * x.a2
    - 6 * x.a0 * x.a1 * x.a2

def ZAlpha.adj (x : ZAlpha) : ZAlpha :=
  ⟨x.a0 * x.a0 - 2 * x.a1 * x.a2,
   2 * x.a2 * x.a2 - x.a0 * x.a1,
   x.a1 * x.a1 - x.a0 * x.a2⟩

def ZAlpha.ofInt (n : Int) : ZAlpha := ⟨n, 0, 0⟩
def ZAlpha.alpha : ZAlpha := ⟨0, 1, 0⟩

/-- Exact norm-adjoint identity in Z[2^(1/3)]: x * adj(x) = norm(x). -/
theorem zalpha_mul_adj (x : ZAlpha) :
    ZAlpha.mul x (ZAlpha.adj x) = ZAlpha.ofInt (ZAlpha.norm x) := by
  cases x with
  | mk a0 a1 a2 =>
    simp only [ZAlpha.mul, ZAlpha.adj, ZAlpha.ofInt, ZAlpha.norm, ZAlpha.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : a0 * (a0 * a0 - 2 * a1 * a2) = a0 * a0 * a0 - 2 * (a0 * a1 * a2) := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have h2 : a1 * (a1 * a1 - a0 * a2) = a1 * a1 * a1 - a0 * a1 * a2 := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have h3 : a2 * (2 * a2 * a2 - a0 * a1) = 2 * (a2 * a2 * a2) - a0 * a1 * a2 := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have h4 : 2 * a1 * a1 * a1 = 2 * (a1 * a1 * a1) := by ac_rfl
      have h5 : 4 * a2 * a2 * a2 = 4 * (a2 * a2 * a2) := by ac_rfl
      have h6 : 6 * a0 * a1 * a2 = 6 * (a0 * a1 * a2) := by ac_rfl
      rw [h1, h2, h3, h4, h5, h6]
      omega
    · have h1 : a0 * (2 * a2 * a2 - a0 * a1) = 2 * (a0 * a2 * a2) - a0 * a0 * a1 := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have h2 : a1 * (a0 * a0 - 2 * a1 * a2) = a0 * a0 * a1 - 2 * (a1 * a1 * a2) := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have h3 : 2 * a2 * (a1 * a1 - a0 * a2) = 2 * (a1 * a1 * a2) - 2 * (a0 * a2 * a2) := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      rw [h1, h2, h3]
      omega
    · have h1 : a0 * (a1 * a1 - a0 * a2) = a0 * a1 * a1 - a0 * a0 * a2 := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have h2 : a1 * (2 * a2 * a2 - a0 * a1) = 2 * (a1 * a2 * a2) - a0 * a1 * a1 := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have h3 : a2 * (a0 * a0 - 2 * a1 * a2) = a0 * a0 * a2 - 2 * (a1 * a2 * a2) := by
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      rw [h1, h2, h3]
      omega

/-- Exact cubic field generation identity (primality of [Q(2^(1/3)) : Q] = 3):
    for y = a1 * alpha + a2 * alpha^2,
    a1^2 * y - a2 * y^2 + 4 * a1 * a2^2 = (a1^3 - 2 * a2^3) * alpha. -/
theorem cubic_generator_recovery (a1 a2 : Int) :
    let y : ZAlpha := ⟨0, a1, a2⟩
    let lhs := ZAlpha.add
      (ZAlpha.sub (ZAlpha.mul (ZAlpha.ofInt (a1 * a1)) y)
                  (ZAlpha.mul (ZAlpha.ofInt a2) (ZAlpha.mul y y)))
      (ZAlpha.ofInt (4 * a1 * a2 * a2))
    let rhs := ZAlpha.mul (ZAlpha.ofInt (a1 * a1 * a1 - 2 * a2 * a2 * a2)) ZAlpha.alpha
    lhs = rhs := by
  simp only [ZAlpha.add, ZAlpha.sub, ZAlpha.mul, ZAlpha.ofInt, ZAlpha.alpha, ZAlpha.mk.injEq,
    Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : a2 * (2 * (a1 * a2 + a2 * a1)) = 4 * a1 * a2 * a2 := by
      have hc : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
      rw [hc, Int.mul_add, Int.mul_add]
      have ha : a2 * (2 * (a1 * a2)) = 2 * (a1 * a2 * a2) := by ac_rfl
      have hb : 4 * a1 * a2 * a2 = 4 * (a1 * a2 * a2) := by ac_rfl
      rw [ha, hb]
      omega
    rw [h1]
    omega
  · have h1 : a2 * (2 * a2 * a2) = 2 * a2 * a2 * a2 := by ac_rfl
    rw [h1]
  · have h1 : a2 * (a1 * a1) = a1 * a1 * a2 := by ac_rfl
    rw [h1]
    omega

/-- Odd cube is odd on Nat. -/
private theorem odd_cube_mod2 (m : Nat) : (2 * m + 1) * (2 * m + 1) * (2 * m + 1) % 2 = 1 := by
  have h1 : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    have ha : 2 * m * (2 * m) = 4 * (m * m) := by
      calc 2 * m * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
        _ = 4 * (m * m) := rfl
    have hb : 2 * (2 * m * m + 2 * m) = 4 * (m * m) + 4 * m := by
      rw [Nat.mul_add]
      have h22 : 2 * (2 * m * m) = 4 * (m * m) := by
        calc 2 * (2 * m * m) = (2 * 2) * (m * m) := by ac_rfl
          _ = 4 * (m * m) := rfl
      have h2m : 2 * (2 * m) = 4 * m := by omega
      rw [h22, h2m]
    omega
  rw [h1, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have h2 : 2 * (2 * m * m + 2 * m) * (2 * m) = 2 * ((2 * m * m + 2 * m) * (2 * m)) := by ac_rfl
  omega

/-- Cube of even Nat: (2*m)^3 = 8 * m^3. -/
private theorem even_cube (m : Nat) : (2 * m) * (2 * m) * (2 * m) = 8 * (m * m * m) := by
  calc (2 * m) * (2 * m) * (2 * m) = (2 * 2 * 2) * (m * m * m) := by ac_rfl
    _ = 8 * (m * m * m) := rfl

/-- Constructive infinite-descent proof of irrationality of 2^(1/3):
    for all natural numbers p, q with q > 0, p^3 != 2 * q^3. -/
theorem nat_cbrt2_irrational : ∀ n : Nat, ∀ p q : Nat,
    p + q ≤ n → q > 0 → p * p * p ≠ 2 * (q * q * q) := by
  intro n
  induction n with
  | zero =>
    intro p q hle hq
    omega
  | succ k ih =>
    intro p q hle hq heq
    have hp_even : p % 2 = 0 := by
      have hp1 : p % 2 = 0 ∨ p % 2 = 1 := by omega
      rcases hp1 with h0 | h1
      · exact h0
      · exfalso
        have hp : p = 2 * (p / 2) + 1 := by omega
        have hmod : p * p * p % 2 = 1 := by
          rw [hp]
          exact odd_cube_mod2 (p / 2)
        omega
    let p' := p / 2
    have hp_eq : p = 2 * p' := by omega
    have hcube_p : p * p * p = 8 * (p' * p' * p') := by
      rw [hp_eq]
      exact even_cube p'
    have hq_cube : q * q * q = 4 * (p' * p' * p') := by omega
    have hq_even : q % 2 = 0 := by
      have hq1 : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hq1 with h0 | h1
      · exact h0
      · exfalso
        have hqq : q = 2 * (q / 2) + 1 := by omega
        have hmod : q * q * q % 2 = 1 := by
          rw [hqq]
          exact odd_cube_mod2 (q / 2)
        omega
    let q' := q / 2
    have hq_eq : q = 2 * q' := by omega
    have hcube_q : q * q * q = 8 * (q' * q' * q') := by
      rw [hq_eq]
      exact even_cube q'
    have hnext : p' * p' * p' = 2 * (q' * q' * q') := by omega
    have hq'_pos : q' > 0 := by omega
    have hsum : p' + q' ≤ k := by omega
    exact ih p' q' hsum hq'_pos hnext

/-- Integer version: a1^3 - 2 * a2^3 != 0 for all (a1, a2) != (0, 0). -/
theorem int_cbrt2_nonzero (a1 a2 : Int) (hne : a1 ≠ 0 ∨ a2 ≠ 0) :
    a1 * a1 * a1 - 2 * a2 * a2 * a2 ≠ 0 := by
  intro hzero
  have h2assoc : 2 * a2 * a2 * a2 = 2 * (a2 * a2 * a2) := by ac_rfl
  have heq : a1 * a1 * a1 = 2 * (a2 * a2 * a2) := by omega
  cases Decidable.em (a2 = 0) with
  | inl ha2 =>
    subst ha2
    have h0 : a1 * a1 * a1 = 0 := by
      simp only [Int.mul_zero] at heq
      exact heq
    have ha1 : a1 = 0 := by
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · rcases Int.mul_eq_zero.mp h1 with h3 | h4
        · exact h3
        · exact h4
      · exact h2
    rcases hne with h | h <;> contradiction
  | inr ha2 =>
    have hnat : a1.natAbs * a1.natAbs * a1.natAbs = 2 * (a2.natAbs * a2.natAbs * a2.natAbs) := by
      have h1 : (a1 * a1 * a1).natAbs = (2 * (a2 * a2 * a2)).natAbs := congrArg Int.natAbs heq
      simp only [Int.natAbs_mul] at h1
      exact h1
    have hq_pos : a2.natAbs > 0 := Int.natAbs_pos.mpr ha2
    exact nat_cbrt2_irrational (a1.natAbs + a2.natAbs) a1.natAbs a2.natAbs (Nat.le_refl _) hq_pos hnat

/-- Certified 12-digit rational enclosure for 2^(1/3):
    1259921049894^3 < 2 * 10^36 < 1259921049895^3. -/
theorem cbrt2_enclosure_12 :
    (1259921049894 : Nat) ^ 3 < 2 * (10 ^ 12) ^ 3 ∧
    2 * (10 ^ 12) ^ 3 < (1259921049895 : Nat) ^ 3 := by
  decide

/-! ## 2. Exact Case A and Case B Analytic Margin Inequalities (Theorem 1) -/

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  cases Int.le_total 0 t with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -t := by omega
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- AM-GM / Cauchy-Schwarz quadratic inequality used in Case B:
    4 * c0 * L * v * z <= c0^2 * v^2 + 4 * L^2 * z^2. -/
theorem case_B_amgm (c0 L v z : Int) :
    4 * c0 * L * v * z ≤ c0 * c0 * (v * v) + 4 * L * L * (z * z) := by
  have hsq : 0 ≤ (c0 * v - 2 * L * z) * (c0 * v - 2 * L * z) := int_sq_nonneg _
  have h1 : (c0 * v) * (c0 * v) = c0 * c0 * (v * v) := by ac_rfl
  have h2 : (2 * L * z) * (2 * L * z) = 4 * L * L * (z * z) := by
    calc (2 * L * z) * (2 * L * z) = (2 * 2) * (L * L * (z * z)) := by ac_rfl
      _ = 4 * (L * L * (z * z)) := rfl
      _ = 4 * L * L * (z * z) := by ac_rfl
  have h3 : (c0 * v) * (2 * L * z) = 2 * (c0 * L * v * z) := by ac_rfl
  have h4 : (2 * L * z) * (c0 * v) = 2 * (c0 * L * v * z) := by ac_rfl
  have h5 : 4 * c0 * L * v * z = 4 * (c0 * L * v * z) := by ac_rfl
  have hexp : (c0 * v - 2 * L * z) * (c0 * v - 2 * L * z) =
      (c0 * v) * (c0 * v) - (c0 * v) * (2 * L * z) - ((2 * L * z) * (c0 * v) - (2 * L * z) * (2 * L * z)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [hexp, h1, h2, h3, h4] at hsq
  rw [h5]
  omega

/-- Exact Case B rational margin inequality with cleared denominators:
    L = 85, c0 = 1, coeff_B = 2 * 85^2 + 85 = 14535, gamma0 = 1/5, delta = 1/50000:
    4 * (50000^2 - 1) > 25 * 14535^2. -/
theorem case_B_margin_certified :
    let L : Nat := 85
    let coeffB : Nat := 2 * L * L + L
    coeffB = 14535 ∧ 4 * (50000 ^ 2 - 1) > 25 * (coeffB ^ 2) := by
  decide

/-- Exact Case A rational margin inequality with cleared denominators:
    m0 = 4/5, Mmax = 33, delta = 1/50000, eps = 1/500000000 (delta / eps = 10000):
    4 * 4^2 * (500000000^2 - 6) * (10000^2 - 6) > 42 * 25 * 1008 * 33^2 * 500000000^2. -/
theorem case_A_margin_certified :
    4 * 16 * (500000000 ^ 2 - 6) * (10000 ^ 2 - 6) >
    42 * 25 * 1008 * (33 ^ 2) * (500000000 ^ 2) := by
  decide

/-! ## 3. Exact Nonnegativity-Sum Vanishing & Galois-Trace Obstruction (Theorems 1 & 2) -/

/-- If a sum of positively weighted nonnegative terms is zero, every term is zero. -/
theorem weighted_sum_zero_all_zero :
    ∀ terms : List (Int × Int),
      (∀ p ∈ terms, p.1 > 0 ∧ p.2 ≥ 0) →
      (terms.foldl (fun acc p => acc + p.1 * p.2) 0 = 0) →
      ∀ p ∈ terms, p.2 = 0 := by
  intro terms
  suffices hgen : ∀ (init : Int), init ≥ 0 →
      (∀ p ∈ terms, p.1 > 0 ∧ p.2 ≥ 0) →
      (terms.foldl (fun acc p => acc + p.1 * p.2) init = 0) →
      init = 0 ∧ ∀ p ∈ terms, p.2 = 0 by
    intro hall hsum
    exact (hgen 0 (by omega) hall hsum).2
  induction terms with
  | nil =>
    intro init _ _ hsum
    exact ⟨hsum, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    intro init hinit hall hsum
    have hhd : hd.1 > 0 ∧ hd.2 ≥ 0 := hall hd (by simp)
    have hprod : hd.1 * hd.2 ≥ 0 := Int.mul_nonneg (by omega) hhd.2
    have htl : ∀ p ∈ tl, p.1 > 0 ∧ p.2 ≥ 0 := fun p hp => hall p (by simp [hp])
    have hrec := ih (init + hd.1 * hd.2) (by omega) htl hsum
    have hinit0 : init = 0 := by omega
    have hprod0 : hd.1 * hd.2 = 0 := by omega
    have hhd2 : hd.2 = 0 := by
      rcases Int.mul_eq_zero.mp hprod0 with h1 | h2
      · omega
      · exact h2
    refine ⟨hinit0, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact hhd2
    · exact hrec.2 p hmem

/-- Galois-Trace Obstruction (Theorem 2): if q_k >= 0 for all k and sum_k q_k = 0,
    then every q_k = 0 (forbidding strictly positive transverse curvature under real embeddings). -/
theorem galois_trace_obstruction (qs : List Int)
    (hnn : ∀ q ∈ qs, q ≥ 0)
    (hsum : qs.foldl (· + ·) 0 = 0) :
    ∀ q ∈ qs, q = 0 := by
  have h1 : ∀ p ∈ qs.map (fun q => ((1 : Int), q)), p.1 > 0 ∧ p.2 ≥ 0 := by
    intro p hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨by omega, hnn q hq⟩
  have hfold : ∀ (l : List Int) (acc : Int),
      (l.map (fun q => ((1 : Int), q))).foldl (fun a p => a + p.1 * p.2) acc =
      l.foldl (· + ·) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, Int.one_mul]
      exact ih (acc + x)
  have hsum' : (qs.map (fun q => ((1 : Int), q))).foldl (fun a p => a + p.1 * p.2) 0 = 0 := by
    rw [hfold]
    exact hsum
  have hall := weighted_sum_zero_all_zero _ h1 hsum'
  intro q hq
  exact hall (1, q) (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-! ## 4. Rank-2 Schur Decomposition & Rank-3 Rational Interval Splitting (Theorem 3) -/

/-- Exact 2x2 Schur complement identity (cleared denominator p > 0):
    p * [[p, q], [q, r]] = [p, q]^T [p, q] + (p*r - q^2) * [0, 1]^T [0, 1]. -/
theorem rank2_schur_identity (p q r : Int) :
    p * p = p * p + (p * r - q * q) * 0 ∧
    p * q = p * q + (p * r - q * q) * 0 ∧
    p * r = q * q + (p * r - q * q) * 1 := by
  simp only [Int.mul_zero, Int.add_zero, Int.mul_one]
  refine ⟨trivial, trivial, by omega⟩

/-- Exact Rank-3 signature (+, 0, -) rational interval intersection witness:
    given rational endpoints a1/d1 <= b1/d1 and a2/d2 <= b2/d2 with nonempty intersection
    (a1 * d2 <= b2 * d1 and a2 * d1 <= b1 * d2), choosing the larger lower endpoint
    gives an exact rational split r1 = num / (d1 * d2) inside both intervals. -/
theorem rank3_rational_interval_witness (a1 b1 d1 a2 b2 d2 : Int)
    (hd1 : d1 > 0) (hd2 : d2 > 0)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (hcross1 : a1 * d2 ≤ b2 * d1) (hcross2 : a2 * d1 ≤ b1 * d2) :
    let num := if a1 * d2 ≥ a2 * d1 then a1 * d2 else a2 * d1
    a1 * d2 ≤ num ∧ num ≤ b1 * d2 ∧ a2 * d1 ≤ num ∧ num ≤ b2 * d1 := by
  have hb1 : a1 * d2 ≤ b1 * d2 := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have hb2 : a2 * d1 ≤ b2 * d1 := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  dsimp only
  split
  · refine ⟨by omega, hb1, by omega, hcross1⟩
  · refine ⟨by omega, hcross2, by omega, hb2⟩

/-! ## 5. Kernel-Verified Exact Matrix Identities for the 35x35 Counterexample -/

def K0 : List (List Int) := [
    [0, -1, 0, 0, 0, 1, 1],
    [1, 0, 0, -1, 0, -1, -1],
    [0, 0, 0, 0, 1, 0, -1],
    [0, 1, 0, 0, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1],
    [-1, 1, 0, 0, 0, 0, 0],
    [-1, 1, 1, 0, 1, 0, 0]
  ]

def K1 : List (List Int) := [
    [0, 1, 0, 1, 0, 0, 0],
    [-1, 0, 1, 0, -1, 1, -1],
    [0, -1, 0, 1, 0, 0, 0],
    [-1, 0, -1, 0, 0, 0, -1],
    [0, 1, 0, 0, 0, 1, 0],
    [0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, 1, 0, -1, 0]
  ]

def R28 : List (List Int) := [
    [-7196140, -2095565, -4141120, -3871500, 5133609, 6372489, -7495224],
    [-4854118, -1348991, -2736023, -2539704, 3406920, 4052170, -5162000],
    [-7032242, -1856416, -4164977, -3825042, 5272983, 6295059, -7743000],
    [-7269670, -1784561, -3989377, -3871500, 5234268, 6163428, -7464252],
    [-475179, -33416, 161630, -386291, 94333, 518041, -69564],
    [-534450, -25328, 201533, -379967, 94333, 499069, -72726],
    [-513928, -50872, 197565, -385237, 91171, 527527, -17918],
    [-482818, -4020, 205045, -355725, 69037, 527527, -53754],
    [-7042418, 295778, 1421512, 7194500, -7626170, 4561313, -1438900],
    [-7214069, 110687, 1539798, 7194500, -7482280, 4259144, -1064786],
    [-7065735, 481875, 1643482, 7194500, -7280834, 4546924, -1064786],
    [-7386170, 482077, 1559904, 7194500, -7381557, 4287922, -1410122],
    [-23092, 5431, 7283, 3330, -14060, 15942, 5328],
    [-22232, 6629, 7279, 2886, -11766, 14106, 4218],
    [-7572, 2335, 2393, 962, -4366, 5734, 1554],
    [-11346, 2865, 3759, 666, -6068, 7992, 2442],
    [-985289, -1290862, -445095, 211464, -1255968, 231489, -1326456],
    [-1267616, -1242193, -61875, 269136, -1307232, -31239, -884304],
    [-3427039, -3015497, -666342, 2018520, -4998240, 850662, -3633336],
    [-235712, -139900, -34524, 50463, -193842, 14418, -230688],
    [-19263274, -21968015, -17826059, -19303925, -13035827, 29432808, -22710500],
    [-167521, -192491, -160463, -165401, -106268, 236532, -214250],
    [-18839963, -18390871, -16567614, -17350822, -11218987, 26798390, -22710500],
    [-18823904, -20461642, -17212161, -19939819, -10128883, 27525126, -22710500],
    [-1288160, 126335, 129535, 2479292, -2387614, 1993000, -813144],
    [-607563, 8733, 8707, 1076220, -1102129, 996500, -426502],
    [-1451226, 11173, -7515, 2391600, -2447404, 1909294, -908808],
    [-726059, 52684, 49331, 1110101, -1132024, 996500, -362726]
  ]

/-- Exact integer-cleared (x 164261) rational coordinate components (a_k, b_k, c_k)
    of the 7 orthonormal columns u_k = (a_k + alpha * b_k + alpha^2 * c_k) / 164261. -/
def A_cols : List (List Int) := [
    [24701, 97902, 74236, -200112, -224056, 70810, -81996],
    [92714, -128611, 154566, -104680, -102916, -41274, -78038],
    [-41856, -129334, -155951, 173254, 228670, 84512, -53574],
    [-143104, 11916, -336278, 34263, 149886, 1612, 196592],
    [-205044, 132060, -550122, -30682, -94137, -75762, 279406],
    [79990, 298326, -88640, -440656, -387762, -218523, 27082],
    [-56248, -47658, 194454, -316, 77922, -17034, -158835]
  ]
def B_cols : List (List Int) := [
    [-4767, -88313, 158167, 150392, 119123, 39388, -20724],
    [-5823, -51641, 6925, 120856, 100027, 56590, -33378],
    [-52191, 95177, -123265, -100880, -81417, 5542, 97906],
    [71720, 137536, 5540, -184160, -236166, -100606, -44018],
    [168401, 110087, 275615, -332190, -253657, -18908, -140784],
    [55026, -178696, 438768, 105510, 91618, 117204, -208596],
    [-15226, -8824, -91964, 71894, 80562, 18436, 35940]
  ]
def C_cols : List (List Int) := [
    [-43442, 45206, -183374, 79118, 8352, -37114, 63683],
    [-44382, 47984, -75344, -16860, -63400, -10602, 33753],
    [33806, -39096, 158444, -20112, -18342, -11244, -55955],
    [9088, -106542, 136838, 84950, 54834, 61018, -130024],
    [-18714, -156486, 155120, 223216, 236502, 134986, -50655],
    [-178744, -64492, -266474, 187250, 162440, 7266, 180172],
    [25023, 71787, -4709, -61688, -81349, -10966, -5340]
  ]

def getElemInt (l : List Int) (i : Nat) : Int :=
  match l, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getElemInt xs n

def getRowInt (m : List (List Int)) (i : Nat) : List Int :=
  match m, i with
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => getRowInt rs n

def allNat (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allNat k f

def intEqZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => true
  | _ => false

def isSkewAux (M : List (List Int)) (n : Nat) : Bool :=
  allNat n fun i =>
    allNat n fun j =>
      intEqZero (getElemInt (getRowInt M i) j + getElemInt (getRowInt M j) i)

def dotInt (u v : List Int) : Int :=
  match u, v with
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def allFacetRowsOrthogonalToPi : Bool :=
  allNat 7 fun k =>
    let ak := getRowInt A_cols k
    let bk := getRowInt B_cols k
    let ck := getRowInt C_cols k
    allNat 4 fun s =>
      let r := getRowInt R28 (4 * k + s)
      intEqZero (dotInt r ak) && intEqZero (dotInt r bk) && intEqZero (dotInt r ck)

/-- Exact kernel verification that K0 and K1 are 7x7 skew-symmetric integer matrices. -/
theorem K0_K1_skew_symmetric : isSkewAux K0 7 = true ∧ isSkewAux K1 7 = true := by
  constructor <;> rfl

/-- Exact kernel verification that all 28 integer facet rows r_{k,s} lie identically
    in Pi_k^perp = span(a_k, b_k, c_k)^perp (84 exact integer dot-product zeros). -/
theorem all_28_facets_orthogonal_to_Pi : allFacetRowsOrthogonalToPi = true := by
  rfl


def W7 : List (List Int) := [
    [-3060064177, 3554991402, -1069891685, 6998742426, -3696096529, 3745317981, -427133809],
    [908642113, -7153538020, 2659779766, 1267826001, -4719994633, 803313402, -4049171569],
    [-3284337705, -4351582285, -3636955573, 866143182, 5903707988, 4483458949, -1159325438],
    [-2332639006, 978663142, -6823363564, -3830144781, -3690526990, -1721868230, -3973398383],
    [-1374559914, 1360937021, 2640236657, -5776286541, -2331732436, 6982322718, 1316166016],
    [-8183317889, -1777142510, 2506494621, -638062781, -881105459, -3611396327, 3060539689],
    [-2173980520, 3359240232, 4329180330, -466259924, 3061607529, -682665724, -7429040314]
  ]

def R35 : List (List Int) := R28 ++ W7

def getU (i k : Nat) : ZAlpha :=
  ⟨getElemInt (getRowInt A_cols k) i,
   getElemInt (getRowInt B_cols k) i,
   getElemInt (getRowInt C_cols k) i⟩

def dotZAlphaCol (j k : Nat) : ZAlpha :=
  let rec go : Nat → ZAlpha → ZAlpha
    | 0, acc => acc
    | i + 1, acc => go i (ZAlpha.add acc (ZAlpha.mul (getU i j) (getU i k)))
  go 7 ⟨0, 0, 0⟩

def zalphaEq (x y : ZAlpha) : Bool :=
  intEqZero (x.a0 - y.a0) && intEqZero (x.a1 - y.a1) && intEqZero (x.a2 - y.a2)

def uOrthogonalExact : Bool :=
  let dsq : Int := 164261 * 164261
  allNat 7 fun j =>
    allNat 7 fun k =>
      let target : ZAlpha := if j == k then ⟨dsq, 0, 0⟩ else ⟨0, 0, 0⟩
      zalphaEq (dotZAlphaCol j k) target

def aBoundsExact : Bool :=
  allNat 35 fun i =>
    let ri := getRowInt R35 i
    allNat 35 fun j =>
      let v := dotInt ri (getRowInt R35 j)
      decide (22366 ≤ v ∧ v ≤ 100000000023405427513)

/-- Exact kernel verification of U^T U = I_7 in Z[2^(1/3)] (cleared denominator 164261). -/
theorem U_orthogonality_exact : uOrthogonalExact = true := by
  rfl

/-- Exact kernel verification that all 1225 entries of A = R R^T in Z^(35x35)
    satisfy 22366 <= A_ij <= 100000000023405427513. -/
theorem A_bounds_exact : aBoundsExact = true := by
  rfl

end RationalCP
