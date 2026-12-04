import OMAReductions.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1
-- Reduction wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R1.H2.R1 of step wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R1.H2
-- Credit: @liuyd07

namespace PiltzHyperbola

open Finset OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x

private def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => p.1 * p.2 ≤ N

private theorem mem_pairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs N ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ N := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hab⟩
    exact ⟨ha, hb, hab⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right _ hb).trans hab⟩,
      ⟨hb, (Nat.le_mul_of_pos_left _ ha).trans hab⟩⟩, hab⟩

private theorem dk_two_eq_fiber (N n : ℕ) (hn : n ∈ Icc 1 N) :
    dk 2 n = ((pairs N).filter fun p => p.1 * p.2 = n).card := by
  let e : {f : Fin 2 → ℕ // (∀ i, 0 < f i) ∧ ∏ i, f i = n} ≃
      ↥((pairs N).filter fun p => p.1 * p.2 = n) :=
    { toFun := fun f => by
        have hmul : f.val 0 * f.val 1 = n := by
          simpa only [Fin.prod_univ_two] using f.property.2
        exact
        ⟨(f.val 0, f.val 1), mem_filter.mpr ⟨mem_pairs.mpr
          ⟨f.property.1 0, f.property.1 1, hmul.le.trans (mem_Icc.mp hn).2⟩, hmul⟩⟩
      invFun := fun p =>
        ⟨![p.val.1, p.val.2], by
          have hp := mem_pairs.mp (mem_filter.mp p.property).1
          refine ⟨?_, ?_⟩
          · intro i
            fin_cases i
            · exact hp.1
            · exact hp.2.1
          · simpa [Fin.prod_univ_two] using (mem_filter.mp p.property).2⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext rfl rfl }
  rw [dk, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem D_two_eq_pair_count (N : ℕ) :
    Dk 2 (N : ℝ) = ((pairs N).card : ℝ) := by
  have hfiber : (∑ n ∈ Icc 1 N, ((pairs N).filter
      fun p => p.1 * p.2 = n).card) = (pairs N).card := by
    symm
    apply card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 * p.2)
    intro p hp
    have h := mem_pairs.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos h.1 h.2.1, h.2.2⟩
  rw [Dk, Nat.floor_natCast, ← hfiber, Nat.cast_sum]
  exact sum_congr rfl fun n hn => by rw [dk_two_eq_fiber N n hn]

private def leftPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (pairs N).filter fun p => p.1 ≤ N.sqrt

private def rightPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (pairs N).filter fun p => p.2 ≤ N.sqrt

private theorem pair_union (N : ℕ) :
    leftPairs N ∪ rightPairs N = pairs N := by
  ext p
  simp only [leftPairs, rightPairs, mem_union, mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hp
    by_cases ha : p.1 ≤ N.sqrt
    · exact Or.inl ⟨hp, ha⟩
    by_cases hb : p.2 ≤ N.sqrt
    · exact Or.inr ⟨hp, hb⟩
    have hlarge := (Nat.lt_succ_sqrt N).trans_le
      (Nat.mul_le_mul (by omega : N.sqrt + 1 ≤ p.1) (by omega : N.sqrt + 1 ≤ p.2))
    exact ((not_le_of_gt hlarge) (mem_pairs.mp hp).2.2).elim

private theorem pair_inter (N : ℕ) :
    leftPairs N ∩ rightPairs N = Icc 1 N.sqrt ×ˢ Icc 1 N.sqrt := by
  ext p
  simp only [leftPairs, rightPairs, mem_inter, mem_filter, mem_pairs, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, hb, _⟩, hs⟩, _, ht⟩
    exact ⟨⟨ha, hs⟩, ⟨hb, ht⟩⟩
  · rintro ⟨⟨ha, hs⟩, ⟨hb, ht⟩⟩
    have hp := (Nat.mul_le_mul hs ht).trans (Nat.sqrt_le N)
    exact ⟨⟨⟨ha, hb, hp⟩, hs⟩, ⟨⟨ha, hb, hp⟩, ht⟩⟩

private theorem pair_side_card (N : ℕ) : (leftPairs N).card = (rightPairs N).card := by
  refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_filter.mp hp
    have hp' := mem_pairs.mp h.1
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hp'.2.1, hp'.1,
      Nat.mul_comm p.2 p.1 ▸ hp'.2.2⟩, h.2⟩
  · intro p hp
    have h := mem_filter.mp hp
    have hp' := mem_pairs.mp h.1
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hp'.2.1, hp'.1,
      Nat.mul_comm p.2 p.1 ▸ hp'.2.2⟩, h.2⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

private theorem leftPair_card (N : ℕ) :
    (leftPairs N).card = ∑ a ∈ Icc 1 N.sqrt, N / a := by
  have hfiber : (∑ a ∈ Icc 1 N.sqrt,
      ((leftPairs N).filter fun p => p.1 = a).card) = (leftPairs N).card := by
    symm
    apply card_eq_sum_card_fiberwise (f := Prod.fst)
    intro p hp
    have hp' := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_pairs.mp hp'.1).1, hp'.2⟩
  rw [← hfiber]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_Icc.mp ha
  have heq : (leftPairs N).filter (fun p => p.1 = a) =
      {a} ×ˢ Icc 1 (N / a) := by
    ext p
    simp only [leftPairs, mem_filter, mem_pairs, mem_product, mem_singleton, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hb, hab⟩, _⟩, rfl⟩
      exact ⟨rfl, hb, (Nat.le_div_iff_mul_le ha'.1).2 (by simpa [Nat.mul_comm] using hab)⟩
    · rintro ⟨rfl, hb, hab⟩
      exact ⟨⟨⟨ha'.1, hb, by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha'.1).1 hab⟩, ha'.2⟩, rfl⟩
  simp [heq, Nat.card_Icc]

/-- The Dirichlet hyperbola identity for the Piltz statement's exact counting function. -/
theorem D_two_hyperbola (N : ℕ) :
    Dk 2 (N : ℝ) = 2 * (∑ a ∈ Icc 1 N.sqrt, (N / a : ℕ) : ℝ) - (N.sqrt : ℝ)^2 := by
  have hc := card_union_add_card_inter (leftPairs N) (rightPairs N)
  rw [pair_union, pair_inter, card_product, leftPair_card, ← pair_side_card,
    leftPair_card, Nat.card_Icc] at hc
  have hs : N.sqrt + 1 - 1 = N.sqrt := by omega
  rw [hs] at hc
  have hreal := congrArg (fun a : ℕ => (a : ℝ)) hc
  push_cast at hreal
  rw [D_two_eq_pair_count]
  linarith [hreal]

end PiltzHyperbola

/-! The harmonic main-term estimate in Dirichlet's divisor problem. -/

namespace DirichletHyperbolaHarmonic

private theorem log_interval_width {s : ℝ} (hs : 0 < s) :
    Real.log (s + 1) - Real.log s ≤ 1 / s := by
  rw [← Real.log_div (by positivity) hs.ne']
  calc
    _ ≤ (s + 1) / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = _ := by rw [add_div, div_self hs.ne']; ring

/-- For an integer cutoff, the real square root logarithm and the shifted
harmonic number lie in the same logarithmic unit interval. -/
theorem harmonic_sqrt_log_error (N : ℕ) (hN : 0 < N) :
    |(harmonic (Nat.sqrt N) : ℝ) - Real.log (Real.sqrt (N : ℝ)) -
      Real.eulerMascheroniConstant| ≤ 1 / (Nat.sqrt N : ℝ) := by
  let s := Nat.sqrt N
  let x := Real.sqrt (N : ℝ)
  have hs : 0 < s := Nat.sqrt_pos.mpr hN
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsx : (s : ℝ) ≤ x := Real.nat_sqrt_le_real_sqrt
  have hxs : x ≤ (s : ℝ) + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hx : 0 < x := hsR.trans_le hsx
  have hLogLower := Real.log_le_log hsR hsx
  have hLogUpper := Real.log_le_log hx hxs
  have hEulerUpper := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
  have hEulerLower := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', hs.ne', if_false] at hEulerUpper hEulerLower
  have hWidth := log_interval_width hsR
  change |(harmonic s : ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ 1 / (s : ℝ)
  rw [abs_le]
  constructor <;> linarith

/-- The main term obtained from the harmonic sum differs from the classical
main term by at most six times the square root of the cutoff. -/
theorem main_term_error (N : ℕ) (hN : 0 < N) :
    |2 * (N : ℝ) * (harmonic (Nat.sqrt N) : ℝ) - (Nat.sqrt N : ℝ) ^ 2 -
      (N : ℝ) * (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant - 1)| ≤
        6 * Real.sqrt (N : ℝ) := by
  let s := Nat.sqrt N
  let x := Real.sqrt (N : ℝ)
  let e := (harmonic s : ℝ) - Real.log x - Real.eulerMascheroniConstant
  have hs : 1 ≤ s := Nat.sqrt_pos.mpr hN
  have hsOne : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hsPos : 0 < (s : ℝ) := by linarith
  have hsx : (s : ℝ) ≤ x := Real.nat_sqrt_le_real_sqrt
  have hxs : x ≤ (s : ℝ) + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hxPos : 0 < x := hsPos.trans_le hsx
  have hxSq : x ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hLogN : Real.log (N : ℝ) = 2 * Real.log x := by
    rw [← hxSq, Real.log_pow]
    norm_num
  have he : |e| ≤ 1 / (s : ℝ) := harmonic_sqrt_log_error N hN
  have hRatio : (N : ℝ) / (s : ℝ) ≤ 2 * x := by
    apply (div_le_iff₀ hsPos).mpr
    have hTwo : x ≤ 2 * (s : ℝ) := by linarith
    nlinarith only [hxSq, mul_le_mul_of_nonneg_left hTwo hxPos.le]
  have hRemainder : (N : ℝ) - (s : ℝ) ^ 2 = (x - s) * (x + s) := by
    rw [← hxSq]
    ring
  have hRemainderNonneg : 0 ≤ (N : ℝ) - (s : ℝ) ^ 2 := by
    rw [hRemainder]
    exact mul_nonneg (sub_nonneg.mpr hsx) (by positivity)
  have hRemainderBound : (N : ℝ) - (s : ℝ) ^ 2 ≤ 2 * x := by
    rw [hRemainder]
    calc
      _ ≤ 1 * (2 * x) := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = _ := one_mul _
  have hRewrite : 2 * (N : ℝ) * (harmonic s : ℝ) - (s : ℝ) ^ 2 -
      (N : ℝ) * (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant - 1) =
        2 * (N : ℝ) * e + ((N : ℝ) - (s : ℝ) ^ 2) := by
    rw [hLogN]
    dsimp only [e]
    ring
  change |2 * (N : ℝ) * (harmonic s : ℝ) - (s : ℝ) ^ 2 -
    (N : ℝ) * (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant - 1)| ≤ 6 * x
  rw [hRewrite]
  calc
    _ ≤ |2 * (N : ℝ) * e| + |(N : ℝ) - (s : ℝ) ^ 2| := abs_add_le _ _
    _ = 2 * (N : ℝ) * |e| + ((N : ℝ) - (s : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ)),
        abs_of_nonneg hRemainderNonneg]
    _ ≤ 2 * (N : ℝ) * (1 / (s : ℝ)) + 2 * x :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) hRemainderBound
    _ = 2 * ((N : ℝ) / (s : ℝ)) + 2 * x := by ring
    _ ≤ 6 * x := by linarith


end DirichletHyperbolaHarmonic

/-! Rounding error in the divisor hyperbola sum. -/

namespace DirichletHyperbolaRounding

/-- The difference between real division and the natural quotient is
the scaled remainder. -/
theorem div_sub_nat_div (N : ℕ) {a : ℕ} (ha : 0 < a) :
    (N : ℝ) / (a : ℝ) - ((N / a : ℕ) : ℝ) = ((N % a : ℕ) : ℝ) / (a : ℝ) := by
  have hA : 0 < (a : ℝ) := by exact_mod_cast ha
  have hRem : ((N / a : ℕ) : ℝ) * (a : ℝ) + ((N % a : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod' N a
  apply (eq_div_iff hA.ne').mpr
  rw [sub_mul, div_mul_cancel₀ _ hA.ne']
  linarith only [hRem]

/-- Each rounded quotient changes the real sum by less than one. -/
theorem abs_nat_div_sub_div_lt_one (N : ℕ) {a : ℕ} (ha : 0 < a) :
    |((N / a : ℕ) : ℝ) - (N : ℝ) / (a : ℝ)| < 1 := by
  have hA : 0 < (a : ℝ) := by exact_mod_cast ha
  rw [abs_sub_comm, div_sub_nat_div N ha, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hA).mpr
  rw [one_mul]
  exact_mod_cast Nat.mod_lt N ha

/-- Doubling the hyperbola sum gives an error of at most twice the
number of summands when the quotients are replaced by real division. -/
theorem rounding_error (N s : ℕ) :
    |2 * (↑(∑ a ∈ Finset.Icc 1 s, N / a) : ℝ) -
      2 * (N : ℝ) * (harmonic s : ℝ)| ≤ 2 * (s : ℝ) := by
  simp only [Nat.cast_sum]
  have hH : (harmonic s : ℝ) = ∑ a ∈ Finset.Icc 1 s, ((a : ℝ)⁻¹) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hSum : (∑ a ∈ Finset.Icc 1 s, (N : ℝ) / (a : ℝ)) =
      (N : ℝ) * (harmonic s : ℝ) := by
    simp only [div_eq_mul_inv, hH, Finset.mul_sum]
  have hEq : 2 * (∑ a ∈ Finset.Icc 1 s, ((N / a : ℕ) : ℝ)) -
      2 * (N : ℝ) * (harmonic s : ℝ) =
      2 * (∑ a ∈ Finset.Icc 1 s, (((N / a : ℕ) : ℝ) - (N : ℝ) / (a : ℝ))) := by
    rw [Finset.sum_sub_distrib, hSum]
    ring
  rw [hEq, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 s, |((N / a : ℕ) : ℝ) - (N : ℝ) / (a : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Finset.Icc 1 s, (1 : ℝ) :=
      Finset.sum_le_sum fun a ha =>
        (abs_nat_div_sub_div_lt_one N (Finset.mem_Icc.mp ha).1).le
    _ = _ := by simp [Nat.card_Icc]


end DirichletHyperbolaRounding

namespace PiltzHyperbola

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x

theorem divisorPolynomial_degree : (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).natDegree = 1 :=
  Polynomial.natDegree_X_add_C _

theorem divisorPolynomial_eval (x : ℝ) :
    (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).eval x = x + 2 * Real.eulerMascheroniConstant - 1 := by
  simp [add_sub_assoc]

/-- Explicit elementary error bound at each positive integer cutoff. -/
theorem D_two_classical_error (N : ℕ) (hN : 0 < N) :
    |Dk 2 (N : ℝ) - (N : ℝ) * (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).eval (Real.log (N : ℝ))| ≤
      8 * Real.sqrt (N : ℝ) := by
  let s := N.sqrt
  let A : ℝ := 2 * (∑ a ∈ Finset.Icc 1 s, (N / a : ℕ) : ℝ)
  let B : ℝ := 2 * (N : ℝ) * (harmonic s : ℝ)
  have hRound : |A - B| ≤ 2 * (s : ℝ) := by
    simpa only [A, B, Nat.cast_sum] using DirichletHyperbolaRounding.rounding_error N s
  rw [divisorPolynomial_eval, D_two_hyperbola]
  change |A - (s : ℝ)^2 -
    (N : ℝ) * (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant - 1)| ≤ _
  calc
    _ = |(A - B) + (B - (s : ℝ)^2 -
        (N : ℝ) * (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant - 1))| := by
      congr 1
      ring
    _ ≤ |A - B| + |B - (s : ℝ)^2 -
        (N : ℝ) * (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant - 1)| := abs_add_le _ _
    _ ≤ 2 * (s : ℝ) + 6 * Real.sqrt (N : ℝ) :=
      add_le_add hRound (DirichletHyperbolaHarmonic.main_term_error N hN)
    _ ≤ 8 * Real.sqrt (N : ℝ) := by
      linarith [Real.nat_sqrt_le_real_sqrt (a := N)]

/-- The exact H2 exponent at k = 2 is covered by the classical bound for m ≤ 3. -/
theorem D_two_H2_through_three (m : ℕ) (hm : m ≤ 3) (N : ℕ) (hN : 1 ≤ N) :
    |Dk 2 (N : ℝ) - (N : ℝ) * (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).eval (Real.log (N : ℝ))| ≤
      8 * (N : ℝ) ^ (((2 : ℝ) - 1) / (2 * (2 : ℕ)) + 1 / ((m : ℝ) + 1)) := by
  refine (D_two_classical_error N hN).trans ?_
  rw [Real.sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  have hm' : (m : ℝ) ≤ 3 := by exact_mod_cast hm
  have hr : (1 / 4 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  calc
    (1 / 2 : ℝ) = 1 / 4 + 1 / 4 := by norm_num
    _ ≤ 1 / 4 + 1 / ((m : ℝ) + 1) := add_le_add (le_refl _) hr
    _ = _ := by norm_num

end PiltzHyperbola

/-! A second-order estimate for harmonic numbers using a logarithmic series. -/

namespace HarmonicSecondOrder

open Filter
open scoped Topology

private theorem log_step_sandwich {a : ℝ} (ha : 0 < a) :
    2 / (2 * a + 1) ≤ Real.log ((a + 1) / a) ∧
      Real.log ((a + 1) / a) ≤ (1 / a + 1 / (a + 1)) / 2 := by
  let r : ℝ := 1 / (2 * a + 1)
  let f (j : ℕ) : ℝ := 2 * (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * j + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    apply (div_lt_one (by positivity)).2
    linarith
  have hS : HasSum f (Real.log ((a + 1) / a)) := by
    simpa only [f, r, add_div, div_self ha.ne', one_div] using Real.hasSum_log_one_add_inv ha
  constructor
  · have hLow := Summable.sum_le_tsum ({0} : Finset ℕ) (fun j _ => by
      change 0 ≤ f j
      dsimp [f]
      positivity) hS.summable
    rw [hS.tsum_eq] at hLow
    simpa only [Finset.sum_singleton, f, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one,
      pow_one, r, div_eq_mul_inv, inv_one, one_mul] using hLow
  · have hrSq : r ^ 2 < 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1.le)]
    have hGeo := (hasSum_geometric_of_lt_one (sq_nonneg r) hrSq).mul_left (2 * r)
    have hTerms (j : ℕ) : f j ≤ (2 * r) * (r ^ 2) ^ j := by
      have hCoeff : (1 : ℝ) / (2 * (j : ℝ) + 1) ≤ 1 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
      dsimp only [f]
      rw [pow_succ, pow_mul]
      calc
        _ = (1 / (2 * (j : ℝ) + 1)) * ((2 * r) * (r ^ 2) ^ j) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hCoeff
    have hUpper := hasSum_le hTerms hS hGeo
    calc
      _ ≤ 2 * r * (1 - r ^ 2)⁻¹ := hUpper
      _ = _ := by
        have hDen : (1 : ℝ) - r ^ 2 ≠ 0 := by linarith
        rw [← div_eq_mul_inv]
        apply (div_eq_iff hDen).mpr
        dsimp only [r]
        field_simp [ha.ne', (show a + 1 ≠ 0 by positivity),
          (show 2 * a + 1 ≠ 0 by positivity)]
        ring

private noncomputable def correctedHarmonic (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log (n : ℝ) - 1 / (2 * (n : ℝ))

private theorem corrected_step {n : ℕ} (hn : 0 < n) :
    0 ≤ correctedHarmonic (n + 1) - correctedHarmonic n ∧
      correctedHarmonic (n + 1) - correctedHarmonic n ≤
        1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2 := by
  let a : ℝ := n
  have ha : 0 < a := by
    change 0 < (n : ℝ)
    exact_mod_cast hn
  have ha1 : 0 < a + 1 := by positivity
  have ha2 : 0 < 2 * a + 1 := by positivity
  have hLog := log_step_sandwich ha
  have hStep : correctedHarmonic (n + 1) - correctedHarmonic n =
      (1 / a + 1 / (a + 1)) / 2 - Real.log ((a + 1) / a) := by
    rw [Real.log_div ha1.ne' ha.ne']
    simp only [correctedHarmonic, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_add_one, Rat.cast_one]
    change ((harmonic n : ℝ) + (a + 1)⁻¹ - Real.log (a + 1) - 1 / (2 * (a + 1))) -
      ((harmonic n : ℝ) - Real.log a - 1 / (2 * a)) =
        (1 / a + 1 / (a + 1)) / 2 - (Real.log (a + 1) - Real.log a)
    field_simp [ha.ne', ha1.ne']
    ring
  rw [hStep]
  refine ⟨sub_nonneg.mpr hLog.2, ?_⟩
  have hDiff : (1 / a + 1 / (a + 1)) / 2 - 2 / (2 * a + 1) =
      1 / (2 * a * (a + 1) * (2 * a + 1)) := by
    field_simp [ha.ne', ha1.ne', ha2.ne']
    ring
  have hTel : 1 / a ^ 2 - 1 / (a + 1) ^ 2 = (2 * a + 1) / (a ^ 2 * (a + 1) ^ 2) := by
    field_simp [ha.ne', ha1.ne']
    ring
  change _ ≤ 1 / a ^ 2 - 1 / (a + 1) ^ 2
  calc
    _ ≤ (1 / a + 1 / (a + 1)) / 2 - 2 / (2 * a + 1) := sub_le_sub_left hLog.1 _
    _ = 1 / (2 * a * (a + 1) * (2 * a + 1)) := hDiff
    _ ≤ 1 / a ^ 2 - 1 / (a + 1) ^ 2 := by
      rw [hTel]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hCore : a * (a + 1) ≤ 2 * (2 * a + 1) ^ 2 := by
        nlinarith only [ha.le, sq_nonneg a]
      convert mul_le_mul_of_nonneg_left hCore (show 0 ≤ a * (a + 1) by positivity) using 1 <;> ring

/-- After subtracting half the last reciprocal from a harmonic
number, its difference from `log n + γ` is at most `1/n²`. -/
theorem corrected_harmonic_error (n : ℕ) (hn : 0 < n) :
    |(harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant -
      1 / (2 * (n : ℝ))| ≤ 1 / (n : ℝ) ^ 2 := by
  let lower (j : ℕ) := correctedHarmonic (j + 1)
  let upper (j : ℕ) := correctedHarmonic (j + 1) + 1 / ((j : ℝ) + 1) ^ 2
  have hMono : Monotone lower := monotone_nat_of_le_succ fun j =>
    sub_nonneg.mp (corrected_step (Nat.succ_pos j)).1
  have hAnti : Antitone upper := antitone_nat_of_succ_le fun j => by
    have hs := (corrected_step (Nat.succ_pos j)).2
    dsimp only [upper]
    push_cast at hs ⊢
    linarith only [hs]
  have hHarmonic : Tendsto
      (fun j : ℕ => (harmonic (j + 1) : ℝ) - Real.log ((j : ℝ) + 1))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [Nat.cast_add_one] using
      (tendsto_add_atTop_iff_nat 1).2 Real.tendsto_harmonic_sub_log
  have hInv : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hLower : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [lower, correctedHarmonic, Nat.cast_add_one, zero_div, sub_zero, div_div,
      mul_comm ((_: ℝ) + 1) 2] using hHarmonic.sub (hInv.div_const 2)
  have hUpper : Tendsto upper atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [upper, lower, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, div_pow, one_pow]
      using hLower.add (hInv.pow 2)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hl := hMono.ge_of_tendsto hLower j
  have hu := hAnti.le_of_tendsto hUpper j
  dsimp only [lower, upper, correctedHarmonic] at hl hu
  push_cast at hl hu ⊢
  rw [abs_le]
  constructor <;> linarith only [hl, hu, show 0 ≤ (1 : ℝ) / ((j : ℝ) + 1) ^ 2 by positivity]


end HarmonicSecondOrder

namespace PiltzHyperbola

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x

private theorem divisor_sawtooth_identity (N : ℕ) :
    Dk 2 (N : ℝ) + 2 * (∑ a ∈ Finset.Icc 1 N.sqrt, ((N : ℝ) / (a : ℝ) - ((N / a : ℕ) : ℝ) - 1 / 2)) =
      2 * (N : ℝ) * (harmonic N.sqrt : ℝ) - (N.sqrt : ℝ)^2 - (N.sqrt : ℝ) := by
  have hH : (∑ a ∈ Finset.Icc 1 N.sqrt, (N : ℝ) / (a : ℝ)) =
      (N : ℝ) * (harmonic N.sqrt : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      div_eq_mul_inv, Finset.mul_sum]
  have hConst : (∑ _a ∈ Finset.Icc 1 N.sqrt, (1 / 2 : ℝ)) = (N.sqrt : ℝ) / 2 := by
    simp [Nat.card_Icc, div_eq_mul_inv]
  rw [D_two_hyperbola, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hH, hConst]
  ring

private theorem log_remainder (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ t - Real.log (1 + t) ∧ t - Real.log (1 + t) ≤ t^2 := by
  have hp : 0 < 1 + t := by linarith
  have hb := Real.log_le_sub_one_of_pos hp
  have ha := Real.one_sub_inv_le_log_of_pos hp
  constructor
  · linarith
  · have hh : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp
      ring
    rw [hh] at ha
    have he : t - t / (1 + t) = t^2 / (1 + t) := by
      field_simp
      ring
    calc
      _ ≤ t - t / (1 + t) := sub_le_sub_left ha _
      _ = _ := he
      _ ≤ t^2 := (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg (sq_nonneg t) ht])

/-- A quantitative reduction to cancellation in a centered sawtooth sum.
The hypothesis is the standard first correction to the harmonic asymptotic. -/
theorem D_two_centered_sawtooth_remainder
    (hHarmonic : ∀ s : ℕ, 0 < s →
      |(harmonic s : ℝ) - Real.log (s : ℝ) - Real.eulerMascheroniConstant -
        1 / (2 * (s : ℝ))| ≤ 1 / (s : ℝ)^2)
    (N : ℕ) (hN : 0 < N) :
    |(Dk 2 (N : ℝ) - (N : ℝ) * (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).eval (Real.log (N : ℝ))) +
      2 * (∑ a ∈ Finset.Icc 1 N.sqrt, ((N : ℝ) / (a : ℝ) - ((N / a : ℕ) : ℝ) - 1 / 2))| ≤ 20 := by
  let x := Real.sqrt (N : ℝ)
  let s := N.sqrt
  let d : ℝ := x - s
  let t : ℝ := d / s
  let u : ℝ := (N : ℝ) / s - s
  let e : ℝ := (harmonic s : ℝ) - Real.log (s : ℝ) -
    Real.eulerMascheroniConstant - 1 / (2 * (s : ℝ))
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsNat : 0 < s := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ N from hN))
  have hs : 0 < (s : ℝ) := by exact_mod_cast hsNat
  have hsOne : 1 ≤ (s : ℝ) := by exact_mod_cast hsNat
  have hxSq : x^2 = (N : ℝ) := Real.sq_sqrt hn.le
  have hxPos : 0 < x := Real.sqrt_pos.2 hn
  have hsx : (s : ℝ) ≤ x := Real.nat_sqrt_le_real_sqrt
  have hxs : x < (s : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hd : 0 ≤ d := sub_nonneg.mpr hsx
  have hdOne : d ≤ 1 := by dsimp [d]; linarith
  have ht : 0 ≤ t := div_nonneg hd hs.le
  have htOne : t ≤ 1 / (s : ℝ) := div_le_div_of_nonneg_right hdOne hs.le
  have htSq : t^2 ≤ 1 / (s : ℝ)^2 := by
    calc
      t^2 ≤ (1 / (s : ℝ))^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr htOne) (show 0 ≤ t + 1 / (s : ℝ) by positivity)]
      _ = 1 / (s : ℝ)^2 := by simp
  have hlogN : Real.log (N : ℝ) = 2 * (Real.log (s : ℝ) + Real.log (1 + t)) := by
    have hxt : 1 + t = x / (s : ℝ) := by
      dsimp [t, d]
      field_simp
      ring
    rw [hxt, Real.log_div hxPos.ne' hs.ne', ← hxSq, Real.log_pow]
    push_cast
    ring
  have hNBound : (N : ℝ) ≤ 4 * (s : ℝ)^2 := by
    have hh : x ≤ 2 * (s : ℝ) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2 * (s : ℝ) + x by positivity)]
  have hNh : 2 * (N : ℝ) * (1 / (s : ℝ)^2) ≤ 8 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hNBound]
  have he : |e| ≤ 1 / (s : ℝ)^2 := hHarmonic s hsNat
  have hr1 : |2 * (N : ℝ) * e| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ))]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hNh
  have hlog := log_remainder t ht
  have hr2 : |2 * (N : ℝ) * (t - Real.log (1 + t))| ≤ 8 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hlog.1)]
    exact (mul_le_mul_of_nonneg_left (hlog.2.trans htSq) (by positivity)).trans hNh
  have huEq : u = d * (x + (s : ℝ)) / (s : ℝ) := by
    dsimp [u, d]
    rw [← hxSq]
    field_simp
    ring
  have hu : 0 ≤ u := by
    rw [huEq]
    positivity
  have huThree : u ≤ 3 := by
    rw [huEq]
    apply (div_le_iff₀ hs).mpr
    have hh : x + (s : ℝ) ≤ 3 * (s : ℝ) := by linarith
    nlinarith [mul_le_mul hdOne hh (by positivity : 0 ≤ x + (s : ℝ)) (by norm_num : 0 ≤ (1 : ℝ))]
  have hr3 : |(1 - 2 * d) * u + d^2| ≤ 4 := by
    have hdAbs : |1 - 2 * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdSq : d^2 ≤ 1 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hdOne)]
    calc
      _ ≤ |(1 - 2 * d) * u| + |d^2| := abs_add_le _ _
      _ = |1 - 2 * d| * u + d^2 := by rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg (sq_nonneg d)]
      _ ≤ 1 * 3 + 1 := add_le_add (mul_le_mul hdAbs huThree hu (by norm_num)) hdSq
      _ = _ := by norm_num
  have hRewrite : (Dk 2 (N : ℝ) - (N : ℝ) * (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).eval (Real.log (N : ℝ))) +
      2 * (∑ a ∈ Finset.Icc 1 N.sqrt, ((N : ℝ) / (a : ℝ) - ((N / a : ℕ) : ℝ) - 1 / 2)) =
      (2 * (N : ℝ) * e + 2 * (N : ℝ) * (t - Real.log (1 + t))) +
        ((1 - 2 * d) * u + d^2) := by
    rw [divisorPolynomial_eval, sub_add_eq_add_sub, divisor_sawtooth_identity, hlogN]
    dsimp only [e, t, u, d]
    rw [← hxSq]
    field_simp
    ring
  rw [hRewrite]
  calc
    _ ≤ |2 * (N : ℝ) * e + 2 * (N : ℝ) * (t - Real.log (1 + t))| +
        |(1 - 2 * d) * u + d^2| := abs_add_le _ _
    _ ≤ (|2 * (N : ℝ) * e| + |2 * (N : ℝ) * (t - Real.log (1 + t))|) +
        |(1 - 2 * d) * u + d^2| := add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ (8 + 8) + 4 := add_le_add (add_le_add hr1 hr2) hr3
    _ = _ := by norm_num

end PiltzHyperbola

/-! A bounded remainder transfers power bounds between the divisor error
and the associated centered sawtooth sum. -/

namespace DirichletSawtoothTransfer

open Filter

private theorem abs_le_abs_add_add_abs (x y : ℝ) : |x| ≤ |x + y| + |y| := by
  calc
    |x| = |(x + y) + (-y)| := congrArg abs (by ring)
    _ ≤ |x + y| + |-y| := abs_add_le _ _
    _ = _ := by rw [abs_neg]

/-- If `E + 2 * S` is bounded, then each of `E` and `S` has an
eventual bound by a constant times a given nonnegative power exactly
when the other one does. -/
theorem power_bound_iff (E S : ℕ → ℝ) {K α : ℝ} (hα : 0 ≤ α)
    (h : ∀ n : ℕ, 1 ≤ n → |E n + 2 * S n| ≤ K) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |E n| ≤ C * (n : ℝ) ^ α) ↔
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |S n| ≤ C * (n : ℝ) ^ α := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 1 le_rfl)
  have hScale (n : ℕ) (hn : 1 ≤ n) : K ≤ K * (n : ℝ) ^ α := by
    have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hN hα) hK
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨(K + C) / 2, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with n hnC hn
    have hTriangle := abs_le_abs_add_add_abs (2 * S n) (E n)
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), add_comm (2 * S n)] at hTriangle
    linarith only [hTriangle, h n hn, hnC, hScale n hn]
  · rintro ⟨C, hC⟩
    refine ⟨K + 2 * C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with n hnC hn
    have hTriangle := abs_le_abs_add_add_abs (E n) (2 * S n)
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hTriangle
    linarith only [hTriangle, h n hn, hnC, hScale n hn]


end DirichletSawtoothTransfer

namespace OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1_H2_R1

open Filter PiltzHyperbola
open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x

private theorem divisor_power_bound_iff (m : ℕ) :
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |Dk 2 (N : ℝ) - (N : ℝ) * (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).eval (Real.log (N : ℝ))| ≤
        C * (N : ℝ) ^ (1 / 4 + 1 / ((m : ℝ) + 1))) ↔
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |(∑ a ∈ Finset.Icc 1 N.sqrt, ((N : ℝ) / (a : ℝ) - ((N / a : ℕ) : ℝ) - 1 / 2))| ≤ C * (N : ℝ) ^ (1 / 4 + 1 / ((m : ℝ) + 1)) := by
  exact DirichletSawtoothTransfer.power_bound_iff
    (fun N : ℕ => Dk 2 (N : ℝ) - (N : ℝ) *
      (Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)).eval (Real.log (N : ℝ)))
    (fun N : ℕ => ∑ a ∈ Finset.Icc 1 N.sqrt, ((N : ℝ) / (a : ℝ) - ((N / a : ℕ) : ℝ) - 1 / 2))
    (K := 20) (α := 1 / 4 + 1 / ((m : ℝ) + 1)) (by positivity)
    (fun N hN => D_two_centered_sawtooth_remainder HarmonicSecondOrder.corrected_harmonic_error N hN)

/-- Cancellation in the centered hyperbola sum for the unresolved
precision indices of the classical two-factor divisor problem. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
    |(∑ a ∈ Finset.Icc 1 N.sqrt, ((N : ℝ) / (a : ℝ) - ((N / a : ℕ) : ℝ) - 1 / 2))| ≤ C * (N : ℝ) ^ (1 / 4 + 1 / ((m : ℝ) + 1))

/-- The higher-order divisor estimates, starting at three factors. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    ∀ m : ℕ, ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))| ≤
        C * (N : ℝ) ^ (((k : ℝ) - 1) / (2 * k) + 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1.H2 := by
  intro hSaw hHigher k hk
  by_cases hTwo : k = 2
  · subst k
    refine ⟨(Polynomial.X + Polynomial.C (2 * Real.eulerMascheroniConstant - 1)), by simpa using divisorPolynomial_degree, fun m => ?_⟩
    by_cases hm : m ≤ 3
    · exact ⟨8, 1, fun N hN => D_two_H2_through_three m hm N hN⟩
    · obtain ⟨C, N₀, hN₀⟩ := hSaw m (by omega)
      obtain ⟨CE, hCE⟩ := (divisor_power_bound_iff m).mpr
        ⟨C, eventually_atTop.mpr ⟨N₀, hN₀⟩⟩
      obtain ⟨NE, hNE⟩ := eventually_atTop.mp hCE
      refine ⟨CE, NE, fun N hN => ?_⟩
      have hExp : (((↑(2 : ℕ) : ℝ) - 1) / (2 * (2 : ℕ)) + 1 / ((m : ℝ) + 1)) =
          1 / 4 + 1 / ((m : ℝ) + 1) := by norm_num
      rw [hExp]
      exact hNE N hN
  · exact hHigher k (by omega)

end OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1_H2_R1
