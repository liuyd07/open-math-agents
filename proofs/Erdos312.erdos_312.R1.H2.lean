import OMAReductions.R_Erdos312_erdos_312_R1
import Mathlib

/-! The stable composite-denominator case of Erdős Problem 312. -/

-- Credit: @liuyd07
-- Formalizes Joakim Munkhammar's interval and cofactor argument in note #981576,
-- based on Section 5 of Samuel Korsky, arXiv:2607.04157v2.

section

-- Reduction Erdos312.erdos_312.R1.H2.R1 of step Erdos312.erdos_312.R1.H2
-- Credit: @liuyd07

namespace OMA.R_Erdos312_erdos_312_R1_H2_R1

open Multiset

/-- The interval version of the random reciprocal sum estimate. The only
    structural input is the absence of a subsum in the forbidden gap.
    The sharpening of Korsky (5.7) is due to Joakim Munkhammar, note #981576. -/
def H1 : Prop := by
  classical
  exact ∃ B W : ℝ, 0 < B ∧ 0 < W ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∀ A : Multiset ℕ,
    (∀ n ∈ A, 2 ≤ n ∧ (n : ℝ) < δ⁻¹) →
    (∀ S ≤ A, (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 - δ) →
    ∀ i : ℕ,
      let α := ((2 : ℝ) ^ i)⁻¹
      let x := Real.log δ⁻¹
      let ℓ := max x α⁻¹
      let E := A.toFinset.filter (fun n =>
        α / 2 < (A.count n : ℝ) / n ∧ (A.count n : ℝ) / n ≤ α)
      ∃ a : ℝ, (E.card : ℝ) ≤ B * (ℓ + ((E.filter (fun n =>
        ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ (δ⁻¹) ^ 3 ∧ a ≤ t ∧
          (t : ℝ) ≤ a + W * Real.sqrt (x * ℓ) ∧ n ∣ t)).card : ℝ))

/-- Purely arithmetic summation of the interval estimates for a stable
    composite multiset. The witnesses for different dyadic groups can be
    different intervals. There is no subsum condition in this estimate. -/
def H2 : Prop := by
  classical
  exact ∀ B W : ℝ, 0 < B → 0 < W → ∃ C : ℝ, 0 ≤ C ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n ∧ ¬ Nat.Prime n) →
      (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
      (∀ n ∈ A, (n : ℝ) < δ⁻¹) →
      (∀ i : ℕ,
        let α := ((2 : ℝ) ^ i)⁻¹
        let x := Real.log δ⁻¹
        let ℓ := max x α⁻¹
        let E := A.toFinset.filter (fun n =>
          α / 2 < (A.count n : ℝ) / n ∧ (A.count n : ℝ) / n ≤ α)
        ∃ a : ℝ, (E.card : ℝ) ≤ B * (ℓ + ((E.filter (fun n =>
          ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ (δ⁻¹) ^ 3 ∧ a ≤ t ∧
            (t : ℝ) ≤ a + W * Real.sqrt (x * ℓ) ∧ n ∣ t)).card : ℝ))) →
      (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ C * Real.log δ⁻¹

private theorem exists_maximal_subsum (mass : Multiset ℕ → ℝ) (mass_zero : mass 0 = 0)
    (A : Multiset ℕ) :
    ∃ S ≤ A, mass S ≤ 1 ∧ ∀ T ≤ A, mass T ≤ 1 → mass T ≤ mass S := by
  classical
  let eligible := A.powerset.toFinset.filter (fun S => mass S ≤ 1)
  have zero_mem : (0 : Multiset ℕ) ∈ eligible := by
    simp [eligible, Multiset.mem_powerset, mass_zero]
  let masses := eligible.image mass
  have nonempty : masses.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, zero_mem, mass_zero⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem masses nonempty)
  have hS' : S ≤ A ∧ mass S ≤ 1 := by
    simpa [eligible, Multiset.mem_powerset] using hS
  refine ⟨S, hS'.1, hS'.2, fun T hTA hT ↦ ?_⟩
  rw [hmax]
  apply Finset.le_max'
  apply Finset.mem_image.mpr
  exact ⟨T, by simpa [eligible, Multiset.mem_powerset] using And.intro hTA hT, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1.H2 := by
  classical
  intro fourier arithmetic
  obtain ⟨B, W, hB, hW, groups⟩ := fourier
  obtain ⟨C, hC, summation⟩ := arithmetic B W hB hW
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := C + (Real.log 2)⁻¹
  have DPos : 0 < D := add_pos_of_nonneg_of_pos hC (inv_pos.mpr log2Pos)
  refine ⟨D⁻¹, inv_pos.mpr DPos, fun K hK A hA hstable hmass ↦ ?_⟩
  let mass (U : Multiset ℕ) : ℝ := (U.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
  change K < mass A at hmass
  have zero_mass : mass 0 = 0 := by simp [mass]
  have add_mass (U V : Multiset ℕ) : mass (U + V) = mass U + mass V := by simp [mass]
  obtain ⟨S, hSA, hS, maximal⟩ := exists_maximal_subsum mass zero_mass A
  change ∃ S ≤ A, 1 - Real.exp (-(D⁻¹ * K)) < mass S ∧ mass S ≤ 1
  refine ⟨S, hSA, ?_, hS⟩
  by_cases hexact : mass S = 1
  · rw [hexact]
    linarith [Real.exp_pos (-(D⁻¹ * K))]
  let δ := 1 - mass S
  have δPos : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hS hexact)
  let U := A - S
  have USub : U ≤ A := Multiset.sub_le_self _ _
  have UMass : mass U + mass S = mass A := by rw [← add_mass, Multiset.sub_add_cancel hSA]
  have nonempty : U ≠ 0 := by
    intro hz
    rw [hz, zero_mass, zero_add] at UMass
    linarith
  have small (n : ℕ) (hn : n ∈ U) : (n : ℝ) < δ⁻¹ := by
    have hnS : ({n} : Multiset ℕ) ≤ U := Multiset.singleton_le.mpr hn
    have hadd : ({n} : Multiset ℕ) + S ≤ U + S := Multiset.add_le_add_right hnS
    have hsum : ({n} : Multiset ℕ) + S ≤ A := by
      simpa only [U, Multiset.sub_add_cancel hSA] using hadd
    have hnA := Multiset.mem_of_le USub hn
    have hnPos : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < (2 : ℕ)) (hA n hnA).1)
    have single_mass : mass ({n} : Multiset ℕ) = (n : ℝ)⁻¹ := by simp [mass]
    have hfrac : δ < (n : ℝ)⁻¹ := by
      by_contra! h
      have hle : mass (({n} : Multiset ℕ) + S) ≤ 1 := by
        rw [add_mass, single_mass]
        dsimp [δ] at h
        linarith
      have hcontr := maximal _ hsum hle
      rw [add_mass, single_mass] at hcontr
      linarith [inv_pos.mpr hnPos]
    simpa using (inv_lt_inv₀ (inv_pos.mpr hnPos) δPos).2 hfrac
  obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero nonempty
  have nLarge : (2 : ℝ) ≤ n := by exact_mod_cast (hA n (Multiset.mem_of_le USub hn)).1
  have NLarge := nLarge.trans_lt (small n hn)
  have half : δ < 1 / 2 := by
    simpa [one_div] using (inv_lt_inv₀ (inv_pos.mpr δPos) (by norm_num : (0 : ℝ) < 2)).2 NLarge
  have UComposite : ∀ q ∈ U, 2 ≤ q ∧ ¬ Nat.Prime q := fun q hq ↦
    hA q (Multiset.mem_of_le USub hq)
  have UStable : ∀ q ∈ U, ∀ p : ℕ, Nat.Prime p → p ∣ q → U.count q < p :=
    fun q hq p pp pq ↦ (Multiset.count_le_of_le q USub).trans_lt
      (hstable q (Multiset.mem_of_le USub hq) p pp pq)
  have UGap (T : Multiset ℕ) (hT : T ≤ U) (ht : mass T ≤ 1) : mass T ≤ 1 - δ := by
    simpa [δ] using maximal T (hT.trans USub) ht
  have ub : mass U ≤ C * Real.log δ⁻¹ :=
    summation δ δPos half U UComposite UStable small
      (groups δ δPos half U (fun q hq ↦ ⟨(UComposite q hq).1, small q hq⟩) UGap)
  have logLarge : Real.log 2 ≤ Real.log δ⁻¹ :=
    Real.log_le_log (by norm_num) NLarge.le
  have absorb : 1 ≤ (Real.log 2)⁻¹ * Real.log δ⁻¹ := by
    calc
      1 = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ log2Pos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left logLarge (inv_nonneg.mpr log2Pos.le)
  have head : K < D * Real.log δ⁻¹ := by
    dsimp [D]
    rw [add_mul]
    linarith
  have margin : D⁻¹ * K < Real.log δ⁻¹ := by
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ DPos).2 (by simpa [mul_comm] using head)
  have expMargin := Real.exp_lt_exp.mpr (neg_lt_neg margin)
  rw [Real.log_inv, neg_neg, Real.exp_log δPos] at expMargin
  change 1 - mass S < Real.exp (-(D⁻¹ * K)) at expMargin
  linarith

end OMA.R_Erdos312_erdos_312_R1_H2_R1

end

section

namespace Erdos312Composite

open Finset

theorem large_mass_of_group_estimate (E resonance : Finset ℕ) (w : ℕ → ℝ)
    (large : ℕ → Prop) [DecidablePred large] {α x B : ℝ}
    (αpos : 0 < α) (xpos : 0 < x) (Bnonneg : 0 ≤ B) (subset : resonance ⊆ E)
    (window : (E.card : ℝ) ≤ B * (max x α⁻¹ + resonance.card))
    (bounds : ∀ n ∈ E, α / 2 < w n ∧ w n ≤ α)
    (large_weight : ∀ n ∈ E, large n → w n ≤ x⁻¹) :
    ∑ n ∈ E.filter large, w n ≤ 2 * B +
      2 * B * (∑ n ∈ E.filter (fun n => ¬ large n), w n) +
      B * α * ((resonance.filter large).card : ℝ) := by
  let small := E.filter (fun n => ¬ large n)
  have sw_nonneg : 0 ≤ ∑ n ∈ small, w n := by
    apply Finset.sum_nonneg
    intro n hn
    linarith [(bounds n (Finset.mem_filter.mp hn).1).1]
  by_cases he : (E.filter large).Nonempty
  · obtain ⟨n, hn⟩ := he
    obtain ⟨hnE, hnl⟩ := Finset.mem_filter.mp hn
    have ha_inv : α / 2 < x⁻¹ := (bounds n hnE).1.trans_le (large_weight n hnE hnl)
    have ha_x : α * x ≤ 2 := by
      have h : α / 2 * x < 1 := (lt_div_iff₀ xpos).1 (by simpa [one_div] using ha_inv)
      linarith
    have αmax : α * max x α⁻¹ ≤ 2 := by
      rcases le_total x α⁻¹ with h | h
      · rw [max_eq_right h, mul_inv_cancel₀ αpos.ne']
        norm_num
      · rwa [max_eq_left h]
    have split : (resonance.card : ℝ) = (resonance.filter large).card +
        (resonance.filter (fun n => ¬ large n)).card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not large).symm
    have small_subset : resonance.filter (fun n => ¬ large n) ⊆ small := by
      intro m hm
      obtain ⟨hmR, hml⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨subset hmR, hml⟩
    have term (m : ℕ) (hm : m ∈ small) : α ≤ 2 * w m := by
      linarith [(bounds m (Finset.mem_filter.mp hm).1).1]
    have smallCard : α * ((resonance.filter (fun n => ¬ large n)).card : ℝ) ≤
        2 * ∑ m ∈ small, w m := by
      calc
        _ ≤ α * (small.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card small_subset)) αpos.le
        _ = ∑ _m ∈ small, α := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ small, 2 * w m := Finset.sum_le_sum term
        _ = _ := (Finset.mul_sum ..).symm
    have bigCard : ∑ m ∈ E.filter large, w m ≤ α * (E.card : ℝ) := by
      calc
        _ ≤ ∑ _m ∈ E.filter large, α :=
          Finset.sum_le_sum fun m hm => (bounds m (Finset.mem_filter.mp hm).1).2
        _ = α * ((E.filter large).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) αpos.le
    change ∑ n ∈ E.filter large, w n ≤ 2 * B + 2 * B * (∑ n ∈ small, w n) + _
    calc
      _ ≤ α * (E.card : ℝ) := bigCard
      _ ≤ α * (B * (max x α⁻¹ + resonance.card)) :=
        mul_le_mul_of_nonneg_left window αpos.le
      _ = B * (α * max x α⁻¹ + α * (resonance.filter (fun n => ¬ large n)).card +
          α * (resonance.filter large).card) := by rw [split]; ring
      _ ≤ B * (2 + 2 * (∑ n ∈ small, w n) + α * (resonance.filter large).card) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add αmax smallCard) le_rfl) Bnonneg
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    change 0 ≤ 2 * B + 2 * B * (∑ n ∈ small, w n) + _
    positivity

end Erdos312Composite

end

section

namespace Erdos312SmoothProduct

open Finset
open scoped BigOperators

/-- Mathlib smoothness uses a strict bound on the prime divisors. -/
abbrev SmoothNonunit (N : ℕ) := {q : ℕ // q ∈ Nat.smoothNumbers N ∧ q ≠ 1}

/-- After removing the least prime divisor p, every factor of the cofactor is in [p, N). -/
abbrev Cofactors (p N : ℕ) := Nat.factoredNumbers (Finset.Ico p N)

abbrev CofactorIndex (N : ℕ) := Σ p : ↑N.primesBelow, Cofactors p.val N

private theorem prime_lt_of_smooth {N q p : ℕ} (h : q ∈ Nat.smoothNumbers N)
    (hp : p.Prime) (hd : p ∣ q) : p < N := by
  rw [Nat.smoothNumbers_eq_factoredNumbers] at h
  exact Finset.mem_range.mp (Nat.mem_factoredNumbers'.mp h p hp hd)

private theorem cofactor_prime_bounds {p N r l : ℕ} (hr : r ∈ Cofactors p N)
    (hl : l.Prime) (hd : l ∣ r) : p ≤ l ∧ l < N :=
  Finset.mem_Ico.mp (Nat.mem_factoredNumbers'.mp hr l hl hd)

private theorem cofactor_product_ne_one {p N r : ℕ} (hp : p.Prime) (hr : r ∈ Cofactors p N) :
    p * r ≠ 1 := by
  have h₁ : 1 ≤ r := Nat.pos_of_ne_zero hr.1
  have h₂ : p ≤ p * r := by simpa using Nat.mul_le_mul_left p h₁
  exact (hp.one_lt.trans_le h₂).ne'

private theorem minFac_mul_cofactor {p N r : ℕ} (hp : p.Prime) (hr : r ∈ Cofactors p N) :
    (p * r).minFac = p := by
  have hle : (p * r).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)
  have hPrime := Nat.minFac_prime (cofactor_product_ne_one hp hr)
  apply le_antisymm hle
  rcases hPrime.dvd_mul.mp (Nat.minFac_dvd (p * r)) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hPrime hp).mp h).symm.le
  · exact (cofactor_prime_bounds hr hPrime h).1

private def joinCofactor {N : ℕ} (x : CofactorIndex N) : SmoothNonunit N := by
  obtain ⟨p, r⟩ := x
  have hp := Nat.mem_primesBelow.mp p.property
  refine ⟨p.val * r.val, ?_, cofactor_product_ne_one hp.2 r.property⟩
  rw [Nat.smoothNumbers_eq_factoredNumbers, Nat.mem_factoredNumbers']
  intro l hl hd
  apply Finset.mem_range.mpr
  rcases hl.dvd_mul.mp hd with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hl hp.2).mp h).trans_lt hp.1
  · exact (cofactor_prime_bounds r.property hl h).2

private theorem joinCofactor_injective (N : ℕ) :
    Function.Injective (joinCofactor (N := N)) := by
  rintro ⟨p, r⟩ ⟨p', r'⟩ h
  have hp := (Nat.mem_primesBelow.mp p.property).2
  have hp' := (Nat.mem_primesBelow.mp p'.property).2
  have hprod : p.val * r.val = p'.val * r'.val := congrArg Subtype.val h
  have heq : p = p' := Subtype.ext <| calc
    p.val = (p.val * r.val).minFac := (minFac_mul_cofactor hp r.property).symm
    _ = (p'.val * r'.val).minFac := congrArg Nat.minFac hprod
    _ = p'.val := minFac_mul_cofactor hp' r'.property
  subst p'
  have hr : r = r' := Subtype.ext (Nat.eq_of_mul_eq_mul_left hp.pos hprod)
  subst r'
  rfl

private theorem joinCofactor_surjective (N : ℕ) :
    Function.Surjective (joinCofactor (N := N)) := by
  intro q
  let p := q.val.minFac
  have hp : p.Prime := Nat.minFac_prime q.property.2
  have hd : p ∣ q.val := Nat.minFac_dvd _
  have hpN : p < N := prime_lt_of_smooth q.property.1 hp hd
  let r := q.val / p
  have hqr : p * r = q.val := Nat.mul_div_cancel' hd
  have hr : r ∈ Cofactors p N := by
    rw [Nat.mem_factoredNumbers']
    intro l hl hdvd
    have hq : l ∣ q.val := hqr ▸ dvd_mul_of_dvd_right hdvd p
    exact Finset.mem_Ico.mpr ⟨Nat.minFac_le_of_dvd hl.two_le hq,
      prime_lt_of_smooth q.property.1 hl hq⟩
  exact ⟨⟨⟨p, Nat.mem_primesBelow.mpr ⟨hpN, hp⟩⟩, ⟨r, hr⟩⟩, Subtype.ext hqr⟩

noncomputable def cofactorEquiv (N : ℕ) : CofactorIndex N ≃ SmoothNonunit N :=
  Equiv.ofBijective joinCofactor ⟨joinCofactor_injective N, joinCofactor_surjective N⟩

private theorem cofactor_weight {N : ℕ} (x : CofactorIndex N) :
    ((cofactorEquiv N x).val.minFac : ℝ) / ((cofactorEquiv N x).val : ℝ) =
      (x.2.val : ℝ)⁻¹ := by
  obtain ⟨p, r⟩ := x
  have hp := (Nat.mem_primesBelow.mp p.property).2
  have hp₀ : (p.val : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change ((p.val * r.val).minFac : ℝ) / ((p.val * r.val : ℕ) : ℝ) = _
  rw [minFac_mul_cofactor hp r.property, Nat.cast_mul, div_mul_eq_div_div, div_self hp₀, one_div]

private noncomputable def reciprocal : ℕ →* ℝ where
  toFun q := (q : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, mul_comm]

theorem hasSum_reciprocal_factored (s : Finset ℕ) :
    HasSum (fun q : Nat.factoredNumbers s => (q.val : ℝ)⁻¹)
      (∏ p ∈ s with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹) := by
  have hp {p : ℕ} (h : p.Prime) : ‖reciprocal p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  exact (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hp s).2

theorem summable_cofactor_reciprocal (N : ℕ) :
    Summable (fun x : CofactorIndex N => (x.2.val : ℝ)⁻¹) := by
  apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
  exact ⟨fun p => (hasSum_reciprocal_factored (Ico p.val N)).summable,
    (hasSum_fintype _).summable⟩

theorem summable_smooth_weight (N : ℕ) :
    Summable (fun q : SmoothNonunit N => (q.val.minFac : ℝ) / q.val) := by
  apply (cofactorEquiv N).summable_iff.mp
  change Summable (fun x : CofactorIndex N =>
    ((cofactorEquiv N x).val.minFac : ℝ) / (cofactorEquiv N x).val)
  simp only [cofactor_weight]
  exact summable_cofactor_reciprocal N

noncomputable def smoothMass (N : ℕ) : ℝ :=
  ∑' q : SmoothNonunit N, (q.val.minFac : ℝ) / q.val

theorem smoothMass_eq_prime_products (N : ℕ) :
    smoothMass N =
      ∑ p ∈ N.primesBelow, ∏ l ∈ Ico p N with l.Prime, (1 - (l : ℝ)⁻¹)⁻¹ := by
  calc
    smoothMass N = ∑' x : CofactorIndex N, (x.2.val : ℝ)⁻¹ := by
      rw [smoothMass, ← (cofactorEquiv N).tsum_eq]
      simp only [cofactor_weight]
    _ = ∑' p : ↑N.primesBelow, ∑' q : Cofactors p.val N, (q.val : ℝ)⁻¹ :=
      (summable_cofactor_reciprocal N).tsum_sigma'
        (fun p => (hasSum_reciprocal_factored (Ico p.val N)).summable)
    _ = _ := by
      simp only [(hasSum_reciprocal_factored _).tsum_eq, tsum_fintype]
      exact Finset.sum_coe_sort N.primesBelow
        (fun p => ∏ l ∈ Ico p N with l.Prime, (1 - (l : ℝ)⁻¹)⁻¹)

theorem finite_mass_le_smoothMass {N : ℕ} (T : Finset ℕ)
    (hT : ∀ q ∈ T, q ∈ Nat.smoothNumbers N ∧ q ≠ 1) :
    ∑ q ∈ T, (q.minFac : ℝ) / q ≤ smoothMass N := by
  classical
  let e : ↑T ↪ SmoothNonunit N :=
    ⟨fun q => ⟨q.val, hT q.val q.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun q : SmoothNonunit N => q.val) h)⟩
  have h := (summable_smooth_weight N).sum_le_tsum (T.attach.map e) (fun _ _ => by positivity)
  rw [Finset.sum_map] at h
  change (∑ q ∈ T.attach, (q.val.minFac : ℝ) / q.val) ≤ smoothMass N at h
  exact (Finset.sum_attach T (fun q => (q.minFac : ℝ) / q)) ▸ h

end Erdos312SmoothProduct

end

section

namespace Erdos312SmoothBounds

open Erdos312SmoothProduct Finset
open scoped BigOperators

noncomputable def primeProduct (B N : ℕ) : ℝ :=
  ∏ p ∈ Ico B N with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹

noncomputable def primeReciprocalMass (B N : ℕ) : ℝ :=
  ∑ p ∈ Ico B N with p.Prime, (p : ℝ)⁻¹

private theorem reciprocal_le_half {p : ℕ} (hp : p.Prime) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  simpa using inv_anti₀ (by norm_num : 0 < (2 : ℝ)) hp'

private theorem factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h := reciprocal_le_half hp
  apply (one_le_inv₀ (by linarith : 0 < 1 - (p : ℝ)⁻¹)).mpr
  have : 0 ≤ (p : ℝ)⁻¹ := by positivity
  linarith

theorem primeProduct_nonneg (B N : ℕ) : 0 ≤ primeProduct B N := by
  exact Finset.prod_nonneg fun _ hp => (factor_ge_one (Finset.mem_filter.mp hp).2).trans' zero_le_one

theorem primeProduct_antitone {B B' N : ℕ} (h : B ≤ B') :
    primeProduct B' N ≤ primeProduct B N := by
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    obtain ⟨hm, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hB', hN⟩ := Finset.mem_Ico.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.trans hB', hN⟩, hprime⟩
  · exact fun _ hp => zero_le_one.trans (factor_ge_one (Finset.mem_filter.mp hp).2)
  · exact fun _ hp _ => factor_ge_one (Finset.mem_filter.mp hp).2

private theorem factor_upper {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
  have hu := reciprocal_le_half hp
  have hu₀ : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hu' : 0 ≤ 1 - 2 * (p : ℝ)⁻¹ := by linarith
  rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - (p : ℝ)⁻¹)]
  nlinarith [mul_nonneg hu₀ hu']

theorem primeProduct_le_exp (B N : ℕ) :
    primeProduct B N ≤ Real.exp (2 * primeReciprocalMass B N) := by
  unfold primeProduct primeReciprocalMass
  rw [Finset.mul_sum]
  calc
    _ ≤ ∏ p ∈ (Ico B N).filter Nat.Prime, (1 + 2 * (p : ℝ)⁻¹) :=
      Finset.prod_le_prod
        (fun _ hp => zero_le_one.trans (factor_ge_one (Finset.mem_filter.mp hp).2))
        (fun _ hp => factor_upper (Finset.mem_filter.mp hp).2)
    _ ≤ _ := Real.prod_one_add_le_exp_sum _ fun _ => by positivity

theorem smoothMass_le_primeProducts (B N : ℕ) :
    smoothMass N ≤ (B : ℝ) * primeProduct 0 N + (N.primesBelow.card : ℝ) * primeProduct B N := by
  rw [smoothMass_eq_prime_products]
  change (∑ p ∈ N.primesBelow, primeProduct p N) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not N.primesBelow (· < B) (fun p => primeProduct p N)]
  apply add_le_add
  · have hc : (N.primesBelow.filter (· < B)).card ≤ B := by
      calc
        _ ≤ (Finset.range B).card :=
          Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        _ = B := Finset.card_range B
    calc
      _ ≤ ∑ _p ∈ N.primesBelow.filter (· < B), primeProduct 0 N :=
        Finset.sum_le_sum fun _ _ => primeProduct_antitone (Nat.zero_le _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (primeProduct_nonneg 0 N)
  · have hc := Finset.card_filter_le N.primesBelow (fun p => ¬ p < B)
    calc
      _ ≤ ∑ _p ∈ N.primesBelow.filter (fun p => ¬ p < B), primeProduct B N :=
        Finset.sum_le_sum fun _ hp => primeProduct_antitone (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (primeProduct_nonneg B N)

theorem smoothMass_le_reciprocalBounds (B N : ℕ) :
    smoothMass N ≤ (B : ℝ) * Real.exp (2 * primeReciprocalMass 0 N) +
      (N.primesBelow.card : ℝ) * Real.exp (2 * primeReciprocalMass B N) :=
  (smoothMass_le_primeProducts B N).trans <| add_le_add
    (mul_le_mul_of_nonneg_left (primeProduct_le_exp 0 N) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (primeProduct_le_exp B N) (Nat.cast_nonneg _))

end Erdos312SmoothBounds

end

section

namespace Erdos312SmoothDyadic

open Erdos312SmoothBounds Finset
open scoped BigOperators

theorem primeReciprocalMass_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    primeReciprocalMass a b + primeReciprocalMass b c = primeReciprocalMass a c := by
  have hdis : Disjoint ((Ico a b).filter Nat.Prime) ((Ico b c).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    have hp₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1).2
    have hp₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1).1
    omega
  have hunion : ((Ico a b).filter Nat.Prime) ∪ ((Ico b c).filter Nat.Prime) =
      (Ico a c).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  unfold primeReciprocalMass
  rw [← Finset.sum_union hdis, hunion]

theorem primeReciprocalMass_mono {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    primeReciprocalMass a b ≤ primeReciprocalMass a' b' := by
  unfold primeReciprocalMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hm, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := Finset.mem_Ico.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha.trans hpa, hpb.trans_le hb⟩, hprime⟩
  · exact fun _ _ _ => by positivity

/-- A dyadic block is bounded using Chebyshev's theta function. -/
theorem primeReciprocalMass_dyadic {j : ℕ} (hj : 0 < j) :
    primeReciprocalMass (2 ^ j) (2 ^ (j + 1)) ≤ 4 / (j : ℝ) := by
  let d : ℝ := (2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hd : 0 < d := by dsimp [d]; positivity
  let U : ℕ := 2 ^ (j + 1)
  let T : Finset ℕ := (Ico (2 ^ j) U).filter Nat.Prime
  have hT : T ⊆ U.primesLE := by
    intro p hp
    obtain ⟨hI, hprime⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ico.mp hI).2.le, hprime⟩
  have hterm (p : ℕ) (hp : p ∈ T) : (p : ℝ)⁻¹ ≤ Real.log p / d := by
    have hp₀ : (2 : ℝ) ^ j ≤ p := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hp₁ : (j : ℝ) * Real.log 2 ≤ Real.log p := by
      simpa only [Real.log_pow] using Real.log_le_log (by positivity) hp₀
    apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * d :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hp₀) hd.le
      _ = (j : ℝ) * Real.log 2 := by
        rw [show d = (2 : ℝ) ^ j * ((j : ℝ) * Real.log 2) by rfl, ← mul_assoc,
          inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0), one_mul]
      _ ≤ _ := hp₁
  have h₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  calc
    primeReciprocalMass (2 ^ j) (2 ^ (j + 1)) = ∑ p ∈ T, (p : ℝ)⁻¹ := rfl
    _ ≤ ∑ p ∈ T, Real.log p / d := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ U.primesLE, Real.log p / d :=
      Finset.sum_le_sum_of_subset_of_nonneg hT fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) hd.le
    _ = Chebyshev.theta U / d := by
      rw [← Finset.sum_div, Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ (Real.log 4 * U) / d := by
      exact div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) hd.le
    _ = 4 / (j : ℝ) := by
      unfold U d
      push_cast
      rw [h₄, pow_succ]
      field_simp [h₂.ne', hj'.ne']
      ring

theorem primeReciprocalMass_dyadic_range {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    primeReciprocalMass (2 ^ k) (2 ^ m) ≤ ∑ j ∈ Ico k m, 4 / (j : ℝ) := by
  induction m, hkm using Nat.le_induction with
  | base => simp [primeReciprocalMass]
  | succ m hkm ih =>
    have h₁ : (2 : ℕ) ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
    have h₂ : (2 : ℕ) ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
    rw [← primeReciprocalMass_add h₁ h₂, Finset.sum_Ico_succ_top hkm]
    exact add_le_add ih (primeReciprocalMass_dyadic (hk.trans_le hkm))

theorem primeReciprocalMass_dyadic_tail {m : ℕ} (hm : 2 ≤ m) :
    primeReciprocalMass (2 ^ (m / 2)) (2 ^ m) ≤ 8 := by
  let k := m / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hkm : k ≤ m := Nat.div_le_self _ _
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : m - k ≤ 2 * k := by dsimp [k]; omega
  have hcard' : ((m - k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ ∑ j ∈ Ico k m, 4 / (j : ℝ) := primeReciprocalMass_dyadic_range hk hkm
    _ ≤ ∑ _j ∈ Ico k m, 4 / (k : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact div_le_div_of_nonneg_left (by norm_num) hk' (by exact_mod_cast (Finset.mem_Ico.mp hj).1)
    _ = ((m - k : ℕ) : ℝ) * (4 / (k : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    _ ≤ 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hk']
      linarith

theorem primeReciprocalMass_dyadic_initial {m : ℕ} (hm : 1 ≤ m) :
    primeReciprocalMass 0 (2 ^ m) ≤ 4 * (1 + Real.log (m : ℝ)) := by
  have hempty : (Ico 0 2).filter Nat.Prime = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2.two_le)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
  have hzero : primeReciprocalMass 0 2 = 0 := by rw [primeReciprocalMass, hempty, Finset.sum_empty]
  have hm' : 2 ≤ 2 ^ m := by
    simpa using (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hm)
  have hI : Ico 1 m = Icc 1 (m - 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hi : (↑(harmonic (m - 1)) : ℝ) = ∑ j ∈ Ico 1 m, (j : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, hI]
  have hlog : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) := by
    by_cases hs : m = 1
    · simp [hs]
    · exact Real.log_le_log (by exact_mod_cast (show 0 < m - 1 by omega))
        (by exact_mod_cast Nat.sub_le m 1)
  calc
    _ = primeReciprocalMass 0 2 + primeReciprocalMass 2 (2 ^ m) :=
      (primeReciprocalMass_add (Nat.zero_le 2) hm').symm
    _ ≤ ∑ j ∈ Ico 1 m, 4 / (j : ℝ) := by
      rw [hzero, zero_add]
      exact primeReciprocalMass_dyadic_range Nat.zero_lt_one hm
    _ = 4 * (↑(harmonic (m - 1)) : ℝ) := by
      rw [hi, Finset.mul_sum]
      simp only [div_eq_mul_inv]
    _ ≤ _ := by linarith [harmonic_le_one_add_log (m - 1)]

end Erdos312SmoothDyadic

end

section

namespace Erdos312SmoothAsymptotic

open Erdos312SmoothProduct Erdos312SmoothBounds Erdos312SmoothDyadic Finset
open scoped BigOperators

private theorem primesBelow_upper (N : ℕ) (hN : 2 ≤ N) :
    (N.primesBelow.card : ℝ) ≤ 6 * (N : ℝ) / Real.log N := by
  let x : ℝ := N
  have hx : 1 < x := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hx₀ : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hhalf : 0 < Real.log x / 2 := by linarith
  have hcard : N.primesBelow.card ≤ N.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpN, hp'⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpN.le, hp'⟩
  have hπ := Chebyshev.pi_le_log4_mul_div (x := x) hx
  change (Nat.primeCounting ⌊(N : ℝ)⌋₊ : ℝ) ≤ _ at hπ
  rw [Nat.floor_natCast, Real.log_sqrt hx₀.le] at hπ
  have hSqrt : Real.sqrt x ≤ x / (Real.log x / 2) := by
    rw [le_div_iff₀ hhalf, ← Real.log_sqrt hx₀.le]
    calc
      _ ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx₀)]) (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx₀.le
  have hlog₄ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
  calc
    (N.primesBelow.card : ℝ) ≤ (N.primeCounting : ℝ) := by exact_mod_cast hcard
    _ ≤ Real.log 4 * x / (Real.log x / 2) + Real.sqrt x := hπ
    _ ≤ 2 * x / (Real.log x / 2) + x / (Real.log x / 2) :=
      add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog₄ hx₀.le) hhalf.le) hSqrt
    _ = _ := by
      change _ = 6 * x / Real.log x
      field_simp [hlog.ne']
      norm_num

private theorem log_pow_nine_le (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ 9 ≤ ((2 : ℝ) ^ 9 * (Nat.factorial 9 : ℝ)) * Real.sqrt x := by
  have hx₀ : 0 < x := by linarith
  have hv : 0 ≤ Real.log x / 2 := div_nonneg (Real.log_nonneg hx) (by norm_num)
  have h := Real.pow_div_factorial_le_exp (Real.log x / 2) hv 9
  rw [← Real.log_sqrt hx₀.le, Real.exp_log (Real.sqrt_pos.2 hx₀)] at h
  have h' : (Real.log x / 2) ^ 9 ≤ Real.sqrt x * (Nat.factorial 9 : ℝ) := by
    rw [Real.log_sqrt hx₀.le] at h
    exact (div_le_iff₀ (by positivity)).mp h
  calc
    _ = (2 : ℝ) ^ 9 * (Real.log x / 2) ^ 9 := by ring
    _ ≤ (2 : ℝ) ^ 9 * (Real.sqrt x * (Nat.factorial 9 : ℝ)) :=
      mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = _ := by ring

theorem smoothMass_le_const_mul_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → smoothMass N ≤ C * (N : ℝ) / Real.log N := by
  let K : ℝ := (2 : ℝ) ^ 9 * (Nat.factorial 9 : ℝ)
  let C₀ : ℝ := Real.exp 8 * (4 : ℝ) ^ 8
  let C₁ : ℝ := 2 * C₀ * K
  refine ⟨C₁ + 6 * Real.exp 16, by dsimp [C₁, C₀, K]; positivity, ?_⟩
  intro N hN
  let x : ℝ := N
  let m := Nat.log 2 N + 1
  let B := 2 ^ (m / 2)
  have hx : 1 < x := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hx₀ : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hm : 2 ≤ m := by
    dsimp [m]
    have := Nat.le_log_of_pow_le (b := 2) (x := 1) (by norm_num) (by simpa using hN)
    omega
  have hleft : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hright : N ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
  have hB : (B : ℝ) ≤ 2 * Real.sqrt x := by
    have hBsquare : B ^ 2 ≤ 2 * N := by
      calc
        B ^ 2 = 2 ^ (m / 2 + m / 2) := by rw [show B = 2 ^ (m / 2) by rfl, pow_two, pow_add]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 * N := by
          dsimp [m]
          rw [pow_succ]
          omega
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (B : ℝ) ^ 2 ≤ 2 * x := by
        change (B : ℝ) ^ 2 ≤ 2 * (N : ℝ)
        exact_mod_cast hBsquare
      _ ≤ (2 * Real.sqrt x) ^ 2 := by nlinarith [Real.sq_sqrt hx₀.le]
  have hlog₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num) using 1
    norm_num
  have hmlog : (m : ℝ) ≤ 4 * Real.log x := by
    have h₀ : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
      apply Real.le_log_of_pow_le (by norm_num)
      change (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ)
      exact_mod_cast hleft
    have h₁ : Real.log 2 ≤ Real.log x := by
      apply Real.log_le_log (by norm_num)
      change (2 : ℝ) ≤ (N : ℝ)
      exact_mod_cast hN
    have h₂ : (m : ℝ) * Real.log 2 ≤ 2 * Real.log x := by
      dsimp [m]
      push_cast
      linarith only [h₀, h₁]
    have h₃ := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg (α := ℝ) m)
    linarith only [h₂, h₃]
  have hcoarse₀ := (primeReciprocalMass_mono (Nat.zero_le 0) hright).trans
    (primeReciprocalMass_dyadic_initial (by omega : 1 ≤ m))
  have hcoarse₁ := (primeReciprocalMass_mono (a := B) le_rfl hright).trans
    (primeReciprocalMass_dyadic_tail hm)
  have hexp₀ : Real.exp (2 * primeReciprocalMass 0 N) ≤ C₀ * Real.log x ^ 8 := by
    calc
      _ ≤ Real.exp (8 * (1 + Real.log (m : ℝ))) := by
        apply Real.exp_le_exp.mpr
        linarith only [hcoarse₀]
      _ = Real.exp 8 * (m : ℝ) ^ 8 := by
        rw [show 8 * (1 + Real.log (m : ℝ)) = 8 + (8 : ℕ) * Real.log (m : ℝ) by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < m by omega))]
      _ ≤ Real.exp 8 * (4 * Real.log x) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hmlog _) (Real.exp_pos _).le
      _ = _ := by rw [mul_pow, mul_assoc]
  have hexp₁ : Real.exp (2 * primeReciprocalMass B N) ≤ Real.exp 16 := by
    apply Real.exp_le_exp.mpr
    linarith only [hcoarse₁]
  have hsmall : (B : ℝ) * Real.exp (2 * primeReciprocalMass 0 N) ≤ C₁ * x / Real.log x := by
    apply (le_div_iff₀ hlog).mpr
    calc
      _ ≤ (2 * Real.sqrt x * (C₀ * Real.log x ^ 8)) * Real.log x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hB hexp₀ (Real.exp_pos _).le (by positivity)) hlog.le
      _ = (2 * C₀) * Real.sqrt x * Real.log x ^ 9 := by ring
      _ ≤ (2 * C₀) * Real.sqrt x * (K * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (log_pow_nine_le x hx.le) (by dsimp [C₀]; positivity)
      _ = C₁ * (Real.sqrt x * Real.sqrt x) := by dsimp [C₁]; ring
      _ = _ := by rw [Real.mul_self_sqrt hx₀.le]
  have hlarge : (N.primesBelow.card : ℝ) * Real.exp (2 * primeReciprocalMass B N) ≤
      (6 * Real.exp 16) * x / Real.log x := by
    calc
      _ ≤ (6 * x / Real.log x) * Real.exp 16 :=
        mul_le_mul (primesBelow_upper N hN) hexp₁ (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (B : ℝ) * Real.exp (2 * primeReciprocalMass 0 N) +
        (N.primesBelow.card : ℝ) * Real.exp (2 * primeReciprocalMass B N) :=
      smoothMass_le_reciprocalBounds B N
    _ ≤ C₁ * x / Real.log x + (6 * Real.exp 16) * x / Real.log x := add_le_add hsmall hlarge
    _ = _ := by change _ = (C₁ + 6 * Real.exp 16) * x / Real.log x; ring

theorem finite_mass_le_const_mul_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ T : Finset ℕ,
      (∀ q ∈ T, q ∈ Nat.smoothNumbers N ∧ q ≠ 1) →
      ∑ q ∈ T, (q.minFac : ℝ) / q ≤ C * (N : ℝ) / Real.log N := by
  obtain ⟨C, hC, h⟩ := smoothMass_le_const_mul_div_log
  exact ⟨C, hC, fun N hN T hT => (finite_mass_le_smoothMass T hT).trans (h N hN)⟩

/-- The inclusive cutoff permits every prime divisor to be at most `y`. -/
theorem smoothMass_inclusive_le_const_mul_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y → smoothMass (y + 1) ≤ C * (y : ℝ) / Real.log y := by
  obtain ⟨C, hC, h⟩ := smoothMass_le_const_mul_div_log
  refine ⟨2 * C, by positivity, ?_⟩
  intro y hy
  have hy₁ : 1 < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have hl : 0 < Real.log (y : ℝ) := Real.log_pos hy₁
  have hlu : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
  have hlbound : Real.log (y : ℝ) ≤ Real.log (y + 1 : ℝ) := Real.log_le_log (by linarith) (by linarith)
  calc
    _ ≤ C * ((y : ℝ) + 1) / Real.log ((y : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (h (y + 1) (by omega))
    _ ≤ C * (2 * y) / Real.log ((y : ℝ) + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) hlu.le
    _ ≤ C * (2 * y) / Real.log (y : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hl hlbound
    _ = _ := by ring

end Erdos312SmoothAsymptotic

end

section

namespace Erdos312SmallPrimeMass

open Erdos312SmoothAsymptotic Finset
open scoped BigOperators

theorem mass_le_const_mul_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 ≤ x → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n) →
      (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ x) →
      (∀ n ∈ A, A.count n < n.minFac) →
      (A.map fun n : ℕ => (n : ℝ)⁻¹).sum ≤ C * x := by
  obtain ⟨C, hC, hmass⟩ := finite_mass_le_const_mul_div_log
  refine ⟨4 * C, by positivity, ?_⟩
  intro x hx A hA hsmooth hstable
  by_cases hsmall : x < 2
  · have hzero : A = 0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro n hn
      have hp : n.minFac.Prime := Nat.minFac_prime (by have := hA n hn; omega)
      have hp₂ : (2 : ℝ) ≤ n.minFac := by exact_mod_cast hp.two_le
      have hpx := hsmooth n hn n.minFac hp (Nat.minFac_dvd n)
      linarith
    simpa [hzero] using (mul_nonneg (mul_nonneg (by norm_num) hC.le) hx : 0 ≤ 4 * C * x)
  · have hx₂ : 2 ≤ x := le_of_not_gt hsmall
    let N := ⌊x⌋₊ + 1
    have hf₂ : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx₂
    have hN₂ : 2 ≤ N := by dsimp [N]; omega
    have hN₂' : (2 : ℝ) ≤ N := by exact_mod_cast hN₂
    have hlog₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num) using 1
      norm_num
    have hlog := hlog₂.trans (Real.log_le_log (by norm_num) hN₂')
    have hN : (N : ℝ) ≤ 2 * x := by
      dsimp [N]
      push_cast
      linarith [Nat.floor_le hx]
    have hsupport (n : ℕ) (hn : n ∈ A.toFinset) : n ∈ Nat.smoothNumbers N ∧ n ≠ 1 := by
      have hnA := Multiset.mem_toFinset.mp hn
      refine ⟨Nat.mem_smoothNumbers'.mpr ?_, by have := hA n hnA; omega⟩
      intro p hp hpn
      exact Nat.lt_succ_of_le (Nat.le_floor (hsmooth n hnA p hp hpn))
    calc
      (A.map fun n : ℕ => (n : ℝ)⁻¹).sum = ∑ n ∈ A.toFinset, (A.count n : ℝ) / n := by
        simpa only [nsmul_eq_mul, div_eq_mul_inv] using
          Finset.sum_multiset_map_count A (fun n : ℕ => (n : ℝ)⁻¹)
      _ ≤ ∑ n ∈ A.toFinset, (n.minFac : ℝ) / n := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (hstable n (Multiset.mem_toFinset.mp hn)).le) (Nat.cast_nonneg _)
      _ ≤ C * (N : ℝ) / Real.log N := hmass N hN₂ A.toFinset hsupport
      _ ≤ C * (2 * x) / Real.log N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC.le) (by linarith)
      _ ≤ C * (2 * x) / ((1 : ℝ) / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog
      _ = 4 * C * x := by ring

noncomputable def smallPrimePart (A : Multiset ℕ) (x : ℝ) : Multiset ℕ := by
  classical
  exact A.filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ x

theorem mem_smallPrimePart {A : Multiset ℕ} {x : ℝ} {n : ℕ} :
    n ∈ smallPrimePart A x ↔ n ∈ A ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ x := by
  simp [smallPrimePart]

theorem count_smallPrimePart_of_mem {A : Multiset ℕ} {x : ℝ} {n : ℕ}
    (hn : n ∈ smallPrimePart A x) : (smallPrimePart A x).count n = A.count n := by
  classical
  unfold smallPrimePart
  exact Multiset.count_filter_of_pos (mem_smallPrimePart.mp hn).2

theorem smallPrimePart_mass_eq_supported_sum (A : Multiset ℕ) (x : ℝ) :
    ((smallPrimePart A x).map fun n : ℕ => (n : ℝ)⁻¹).sum =
      ∑ n ∈ (smallPrimePart A x).toFinset, (A.count n : ℝ) / n := by
  calc
    _ = ∑ n ∈ (smallPrimePart A x).toFinset, ((smallPrimePart A x).count n : ℝ) / n := by
      simpa only [nsmul_eq_mul, div_eq_mul_inv] using
        Finset.sum_multiset_map_count (smallPrimePart A x) (fun n : ℕ => (n : ℝ)⁻¹)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [count_smallPrimePart_of_mem (Multiset.mem_toFinset.mp hn)]

theorem smallPrimePart_mass_le_const_mul_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 ≤ x → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n) →
      (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
      ((smallPrimePart A x).map fun n : ℕ => (n : ℝ)⁻¹).sum ≤ C * x := by
  classical
  obtain ⟨C, hC, h⟩ := mass_le_const_mul_cutoff
  refine ⟨C, hC, ?_⟩
  intro x hx A hA hstable
  apply h x hx (smallPrimePart A x)
  · exact fun n hn => hA n (mem_smallPrimePart.mp hn).1
  · exact fun _ hn => (mem_smallPrimePart.mp hn).2
  · intro n hn
    have hnA := (mem_smallPrimePart.mp hn).1
    have hp : n.minFac.Prime := Nat.minFac_prime (by have := hA n hnA; omega)
    have hle : smallPrimePart A x ≤ A := by
      unfold smallPrimePart
      exact Multiset.filter_le _ _
    exact (Multiset.count_le_of_le n hle).trans_lt (hstable n hnA n.minFac hp (Nat.minFac_dvd n))

end Erdos312SmallPrimeMass

end

section

namespace Erdos312Composite

noncomputable def dyadicCeilingIndex (w : ℝ) : ℕ := ⌊-Real.log w / Real.log 2⌋₊

theorem dyadicCeilingIndex_eq_iff {w : ℝ} (hw : 0 < w) (h_one : w ≤ 1) (i : ℕ) :
    dyadicCeilingIndex w = i ↔ ((2 : ℝ) ^ i)⁻¹ / 2 < w ∧ w ≤ ((2 : ℝ) ^ i)⁻¹ := by
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log w ≤ 0 := Real.log_nonpos hw.le h_one
  have αpos : 0 < ((2 : ℝ) ^ i)⁻¹ := by positivity
  have lowerLog : Real.log (((2 : ℝ) ^ i)⁻¹ / 2) = -((i : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_div (ne_of_gt αpos) (by norm_num), Real.log_inv, Real.log_pow]
    ring
  have upperLog : Real.log (((2 : ℝ) ^ i)⁻¹) = -(i : ℝ) * Real.log 2 := by
    rw [Real.log_inv, Real.log_pow, neg_mul]
  rw [dyadicCeilingIndex, Nat.floor_eq_iff (div_nonneg (neg_nonneg.mpr hlog) log2Pos.le),
    le_div_iff₀ log2Pos, div_lt_iff₀ log2Pos, ← Real.log_lt_log_iff (by positivity) hw,
    ← Real.log_le_log_iff hw αpos, lowerLog, upperLog]
  constructor <;> intro ⟨hl, hu⟩ <;> constructor <;> linarith

theorem dyadicCeilingIndex_lt {w δ : ℝ} (hδ : 0 < δ) (hδw : δ < w)
    (hOne : w ≤ 1) : (dyadicCeilingIndex w : ℝ) < Real.log δ⁻¹ / Real.log 2 := by
  have hw := hδ.trans hδw
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log w ≤ 0 := Real.log_nonpos hw.le hOne
  have floorBound : (dyadicCeilingIndex w : ℝ) ≤ -Real.log w / Real.log 2 :=
    Nat.floor_le (div_nonneg (neg_nonneg.mpr hlog) log2Pos.le)
  refine floorBound.trans_lt ?_
  rw [Real.log_inv, div_lt_div_iff_of_pos_right log2Pos]
  exact neg_lt_neg (Real.log_lt_log hδ hδw)

noncomputable def groupedSupport (A : Multiset ℕ) (i : ℕ) : Finset ℕ := by
  classical
  exact A.toFinset.filter (fun n => ((2 : ℝ) ^ i)⁻¹ / 2 < (A.count n : ℝ) / n ∧
    (A.count n : ℝ) / n ≤ ((2 : ℝ) ^ i)⁻¹)

theorem stable_weight_range {A : Multiset ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ n ∈ A, 2 ≤ n ∧ (n : ℝ) < δ⁻¹)
    (stable : ∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p)
    (n : ℕ) (hn : n ∈ A) : δ < (A.count n : ℝ) / n ∧ (A.count n : ℝ) / n ≤ 1 := by
  have nposNat : 0 < n := by have := (hA n hn).1; omega
  have npos : (0 : ℝ) < n := by exact_mod_cast nposNat
  have countPos : 1 ≤ A.count n := Multiset.count_pos.mpr hn
  have countSmall : A.count n ≤ n :=
    (stable n hn n.minFac (Nat.minFac_prime (by have := (hA n hn).1; omega))
      (Nat.minFac_dvd n)).le.trans (Nat.minFac_le nposNat)
  have δsmall : δ < (n : ℝ)⁻¹ := by
    simpa using (inv_lt_inv₀ (inv_pos.mpr hδ) npos).2 (hA n hn).2
  refine ⟨δsmall.trans_le ?_, (div_le_iff₀ npos).2 ?_⟩
  · rw [← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast countPos) npos.le
  · simpa using (Nat.cast_le.mpr countSmall : (A.count n : ℝ) ≤ n)

theorem mass_as_grouped_sum (A : Multiset ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ n ∈ A, 2 ≤ n ∧ (n : ℝ) < δ⁻¹)
    (stable : ∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) :
    (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
      ∑ i ∈ Finset.range ⌈Real.log δ⁻¹ / Real.log 2⌉₊,
        ∑ n ∈ groupedSupport A i, (A.count n : ℝ) / n := by
  classical
  let index (n : ℕ) := dyadicCeilingIndex ((A.count n : ℝ) / n)
  have mapsTo (n : ℕ) (hn : n ∈ A.toFinset) :
      index n ∈ Finset.range ⌈Real.log δ⁻¹ / Real.log 2⌉₊ := by
    obtain ⟨low, high⟩ := stable_weight_range hδ hA stable n (Multiset.mem_toFinset.mp hn)
    have hi := (dyadicCeilingIndex_lt hδ low high).trans_le
      (Nat.le_ceil (Real.log δ⁻¹ / Real.log 2))
    exact Finset.mem_range.mpr (by exact_mod_cast hi)
  have byIndex (i : ℕ) : groupedSupport A i = A.toFinset.filter (fun n => index n = i) := by
    ext n
    simp only [groupedSupport, Finset.mem_filter]
    by_cases hn : n ∈ A.toFinset
    · obtain ⟨low, high⟩ := stable_weight_range hδ hA stable n (Multiset.mem_toFinset.mp hn)
      simp only [hn, true_and, index, dyadicCeilingIndex_eq_iff (hδ.trans low) high]
    · simp [hn]
  simp_rw [byIndex]
  rw [Finset.sum_fiberwise_of_maps_to mapsTo]
  simpa only [nsmul_eq_mul, div_eq_mul_inv] using
    Finset.sum_multiset_map_count A (fun n : ℕ => (n : ℝ)⁻¹)

end Erdos312Composite

end

section

namespace Erdos312CofactorWindow

open scoped BigOperators

def multiples (window : Finset ℕ) (q : ℕ) : Finset ℕ := window.filter (q ∣ ·)

def largePrimeFactors (n Y : ℕ) : Finset ℕ := n.primeFactors.filter (Y ≤ ·)

def eligiblePrimes (window : Finset ℕ) (q Y : ℕ) : Finset ℕ :=
  (multiples window q).biUnion fun t => largePrimeFactors (t / q) Y

theorem mem_eligiblePrimes {window : Finset ℕ} {q Y p : ℕ} (hq : 0 < q)
    (hwindow : ∀ t ∈ window, 0 < t) :
    p ∈ eligiblePrimes window q Y ↔ p.Prime ∧ Y ≤ p ∧ ∃ t ∈ window, p * q ∣ t := by
  constructor
  · intro hp
    obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨htwindow, hqt⟩ := Finset.mem_filter.mp ht
    obtain ⟨hpt, hYp⟩ := Finset.mem_filter.mp hpt
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hpt
    exact ⟨hprime, hYp, t, htwindow, by
      simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hqt).1 hdiv⟩
  · rintro ⟨hprime, hYp, t, ht, hpt⟩
    have hqt : q ∣ t := (dvd_mul_left q p).trans hpt
    have htq : 0 < t / q := Nat.div_pos (Nat.le_of_dvd (hwindow t ht) hqt) hq
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hqt⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ?_, htq.ne'⟩, hYp⟩
    exact (Nat.dvd_div_iff_mul_dvd hqt).2 (by simpa [Nat.mul_comm] using hpt)

theorem large_prime_count (n Y : ℕ) (hn : 0 < n) (hY : 1 < Y) :
    ((largePrimeFactors n Y).card : ℝ) ≤ Real.log n / Real.log Y := by
  let primes := largePrimeFactors n Y
  have hprod : (∏ p ∈ primes, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hpow : Y ^ primes.card ≤ ∏ p ∈ primes, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
  have hbound : Y ^ primes.card ≤ n := hpow.trans (Nat.le_of_dvd hn hprod)
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (zero_lt_one.trans hY)
  have hpowReal : (Y : ℝ) ^ primes.card ≤ (n : ℝ) := by exact_mod_cast hbound
  have hlog := Real.log_le_log (pow_pos hYpos _) hpowReal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by exact_mod_cast hY))).2 hlog

theorem cofactor_window_count (window : Finset ℕ) (q Y : ℕ) (M : ℝ)
    (hq : 0 < q) (hY : 1 < Y)
    (hwindow : ∀ t ∈ window, 0 < t ∧ (t : ℝ) ≤ M) :
    ((eligiblePrimes window q Y).card : ℝ) ≤
      ((multiples window q).card : ℝ) * (Real.log M / Real.log Y) := by
  have hYlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hY)
  calc
    _ ≤ ∑ t ∈ multiples window q, ((largePrimeFactors (t / q) Y).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ multiples window q, Real.log M / Real.log Y := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨htwindow, hqt⟩ := Finset.mem_filter.mp ht
      obtain ⟨htpos, htbound⟩ := hwindow t htwindow
      have htq : 0 < t / q := Nat.div_pos (Nat.le_of_dvd htpos hqt) hq
      have hdivBound : ((t / q : ℕ) : ℝ) ≤ M :=
        (by exact_mod_cast Nat.div_le_self t q : ((t / q : ℕ) : ℝ) ≤ (t : ℝ)).trans htbound
      refine (large_prime_count (t / q) Y htq hY).trans ?_
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast htq) hdivBound) hYlog.le
    _ = _ := by simp [nsmul_eq_mul]

theorem cofactor_window_count_cube (window : Finset ℕ) (q Y : ℕ) (N : ℝ)
    (hq : 0 < q) (hY : 1 < Y)
    (hwindow : ∀ t ∈ window, 0 < t ∧ (t : ℝ) ≤ N ^ 3) :
    ((eligiblePrimes window q Y).card : ℝ) ≤
      ((multiples window q).card : ℝ) * (3 * Real.log N / Real.log Y) := by
  simpa only [Real.log_pow, Nat.cast_ofNat] using
    cofactor_window_count window q Y (N ^ 3) hq hY hwindow

theorem multiple_card_le_one_plus_length (window : Finset ℕ) (q : ℕ)
    (lower upper : ℝ) (hq : 0 < q) (hinterval : lower ≤ upper)
    (hwindow : ∀ t ∈ window, lower ≤ (t : ℝ) ∧ (t : ℝ) ≤ upper) :
    ((multiples window q).card : ℝ) ≤ 1 + (upper - lower) / q := by
  let indices := (multiples window q).image (· / q)
  have hinj : Set.InjOn (fun t : ℕ => t / q) ↑(multiples window q) := by
    intro t ht u hu heq
    have hqt : q ∣ t := (Finset.mem_filter.mp ht).2
    have hqu : q ∣ u := (Finset.mem_filter.mp hu).2
    change t / q = u / q at heq
    rw [← Nat.div_mul_cancel hqt, ← Nat.div_mul_cancel hqu, heq]
  have hcard : indices.card = (multiples window q).card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hne : indices.Nonempty
  · let smallest := indices.min' hne
    let largest := indices.max' hne
    have horder : smallest ≤ largest := indices.min'_le_max' hne
    have hsub : indices ⊆ Finset.Icc smallest largest := by
      intro index hi
      exact Finset.mem_Icc.mpr ⟨indices.min'_le index hi, indices.le_max' index hi⟩
    have hcardNat : indices.card ≤ largest - smallest + 1 := by
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    have hcardReal : (indices.card : ℝ) ≤ (largest : ℝ) - smallest + 1 := by
      have hcast : (indices.card : ℝ) ≤ ((largest - smallest + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcardNat
      simpa only [Nat.cast_add, Nat.cast_sub horder, Nat.cast_one] using hcast
    have hindexed (k : ℕ) (hk : k ∈ indices) :
        lower ≤ (k : ℝ) * (q : ℝ) ∧ (k : ℝ) * (q : ℝ) ≤ upper := by
      obtain ⟨t, ht, htk⟩ := Finset.mem_image.mp hk
      obtain ⟨htwindow, hqt⟩ := Finset.mem_filter.mp ht
      have hcast : (k : ℝ) * (q : ℝ) = t := by
        exact_mod_cast (show k * q = t by rw [← htk, Nat.div_mul_cancel hqt])
      rw [hcast]
      exact hwindow t htwindow
    have hdiff : (largest : ℝ) - smallest ≤ (upper - lower) / q := by
      apply (le_div_iff₀ hqReal).2
      rw [sub_mul]
      exact sub_le_sub (hindexed largest (indices.max'_mem hne)).2
        (hindexed smallest (indices.min'_mem hne)).1
    exact hcardReal.trans (by simpa only [add_comm] using add_le_add_right hdiff 1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hinterval) hqReal.le)

theorem cofactor_interval_count_cube (window : Finset ℕ) (q Y : ℕ) (N lower upper : ℝ)
    (hq : 0 < q) (hY : 1 < Y) (hN : 1 ≤ N) (hinterval : lower ≤ upper)
    (hbounded : ∀ t ∈ window, 0 < t ∧ (t : ℝ) ≤ N ^ 3)
    (hwindow : ∀ t ∈ window, lower ≤ (t : ℝ) ∧ (t : ℝ) ≤ upper) :
    ((eligiblePrimes window q Y).card : ℝ) ≤
      (1 + (upper - lower) / q) * (3 * Real.log N / Real.log Y) := by
  have hYlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hY)
  have hfactor : 0 ≤ 3 * Real.log N / Real.log Y :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hN)) hYlog.le
  exact (cofactor_window_count_cube window q Y N hq hY hbounded).trans <|
    mul_le_mul_of_nonneg_right
      (multiple_card_le_one_plus_length window q lower upper hq hinterval hwindow) hfactor


end Erdos312CofactorWindow

end

section

namespace Erdos312Composite

theorem exists_largest_prime_cofactor {n : ℕ} (hn : 2 ≤ n) (hcomposite : ¬ Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ 2 ≤ q ∧ n = p * q ∧
      (∀ r ∈ n.primeFactors, r ≤ p) ∧ q ∈ Nat.smoothNumbers (p + 1) ∧
      n.minFac = q.minFac := by
  have hn0 : n ≠ 0 := by omega
  have hnonempty : n.primeFactors.Nonempty := by
    obtain ⟨a, ha, han⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨a, Nat.mem_primeFactors.mpr ⟨ha, han, hn0⟩⟩
  let p := n.primeFactors.max' hnonempty
  have hp : p ∈ n.primeFactors := n.primeFactors.max'_mem hnonempty
  obtain ⟨hpPrime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨q, hq⟩ := hpd
  have hq0 : q ≠ 0 := by
    intro zero
    apply hn0
    simp [hq, zero]
  have hq1 : q ≠ 1 := by
    intro one
    apply hcomposite
    simpa [hq, one] using hpPrime
  have qDiv : q ∣ n := hq ▸ dvd_mul_left q p
  have hmax (r : ℕ) (hr : r ∈ n.primeFactors) : r ≤ p := n.primeFactors.le_max' r hr
  have qSmooth : q ∈ Nat.smoothNumbers (p + 1) := by
    apply Nat.mem_smoothNumbers'.mpr
    intro r hr hrd
    exact Nat.lt_succ_of_le (hmax r (Nat.mem_primeFactors.mpr ⟨hr, hrd.trans qDiv, hn0⟩))
  have qMinPrime := Nat.minFac_prime hq1
  have nMinPrime := Nat.minFac_prime (by omega : n ≠ 1)
  have qMinLeP : q.minFac ≤ p := hmax _ (Nat.mem_primeFactors.mpr
    ⟨qMinPrime, (Nat.minFac_dvd q).trans qDiv, hn0⟩)
  refine ⟨p, q, hpPrime, by omega, hq, hmax, qSmooth, le_antisymm ?_ ?_⟩
  · exact Nat.minFac_le_of_dvd qMinPrime.two_le ((Nat.minFac_dvd q).trans qDiv)
  · have hdiv : n.minFac ∣ p * q := by rw [← hq]; exact Nat.minFac_dvd n
    have divEither := nMinPrime.dvd_mul.mp hdiv
    -- Keep the least factor of n fixed while factoring the denominator.
    rcases divEither with hnp | hnq
    · have primeEq := (Nat.dvd_prime hpPrime).mp hnp
      rcases primeEq with one | equal
      · exact False.elim (nMinPrime.ne_one one)
      · simpa only [equal] using qMinLeP
    · exact Nat.minFac_le_of_dvd nMinPrime.two_le hnq

theorem dyadic_cap_of_cofactor {A : Multiset ℕ} {n p q Y : ℕ} {α : ℝ}
    (hn : n ∈ A) (hq : 2 ≤ q) (hY : 0 < Y) (hYP : Y ≤ p)
    (hfactor : n = p * q) (hmin : n.minFac = q.minFac)
    (stable : ∀ u ∈ A, ∀ r : ℕ, Nat.Prime r → r ∣ u → A.count u < r)
    (hgroup : α / 2 < (A.count n : ℝ) / n) : α ≤ 2 * (q.minFac : ℝ) / (Y * q) := by
  have qPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have YPos : (0 : ℝ) < Y := by exact_mod_cast hY
  have denomPos : (0 : ℝ) < (Y : ℝ) * q := mul_pos YPos qPos
  have prodLe : (Y : ℝ) * q ≤ n := by
    rw [hfactor, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hYP) qPos.le
  have nPos : (0 : ℝ) < n := denomPos.trans_le prodLe
  have nTwo : 2 ≤ n := by
    rw [hfactor]
    exact hq.trans (by simpa using Nat.mul_le_mul_right q (show 1 ≤ p by omega))
  have nqBound : A.count n < q.minFac := by
    rw [← hmin]
    exact stable n hn n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  have countBound : (A.count n : ℝ) ≤ q.minFac := by exact_mod_cast nqBound.le
  have nonneg : (0 : ℝ) ≤ q.minFac := Nat.cast_nonneg _
  have divBound : (A.count n : ℝ) / n ≤ (q.minFac : ℝ) / (Y * q) :=
    (div_le_div_of_nonneg_right countBound nPos.le).trans
      (div_le_div_of_nonneg_left nonneg denomPos prodLe)
  have hlt := hgroup.trans_le divBound
  rw [mul_div_assoc]
  linarith

end Erdos312Composite

end

section

namespace Erdos312ResonanceBuckets

open scoped BigOperators

def largestPrime (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

def cofactor (n : ℕ) : ℕ := n / largestPrime n

def band (n : ℕ) : ℕ := Nat.log 2 (largestPrime n)

theorem largest_cofactor_properties {n : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime) :
    (largestPrime n).Prime ∧ 2 ≤ cofactor n ∧ n = largestPrime n * cofactor n ∧
      cofactor n ∈ Nat.smoothNumbers (largestPrime n + 1) ∧ n.minFac = (cofactor n).minFac := by
  obtain ⟨p, q, hp, hq, hfactor, hmax, hsmooth, hmin⟩ :=
    Erdos312Composite.exists_largest_prime_cofactor hn hc
  have hpMem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, ⟨q, hfactor⟩, by omega⟩
  have hne : n.primeFactors.Nonempty := ⟨p, hpMem⟩
  have hlargest : largestPrime n = p := by
    rw [largestPrime, dif_pos hne]
    exact le_antisymm (hmax _ (n.primeFactors.max'_mem hne)) (n.primeFactors.le_max' _ hpMem)
  have hcofactor : cofactor n = q := by
    rw [cofactor, hlargest, hfactor, Nat.mul_div_cancel_left _ hp.pos]
  simpa only [hlargest, hcofactor] using And.intro hp ⟨hq, hfactor, hsmooth, hmin⟩

theorem band_bounds {n : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime) :
    0 < band n ∧ 2 ^ band n ≤ largestPrime n ∧ largestPrime n < 2 * 2 ^ band n := by
  have hp := (largest_cofactor_properties hn hc).1
  have upper : largestPrime n < 2 * 2 ^ band n := by
    simpa only [band, Nat.succ_eq_add_one, pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (largestPrime n)
  refine ⟨?_, Nat.pow_log_le_self 2 hp.ne_zero, upper⟩
  by_contra! h
  have zero : band n = 0 := by omega
  rw [zero, pow_zero, mul_one] at upper
  exact (not_lt_of_ge hp.two_le) upper

theorem cofactor_smooth_in_band {n : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime) :
    cofactor n ∈ Nat.smoothNumbers (2 * 2 ^ band n) := by
  have hsmooth := (largest_cofactor_properties hn hc).2.2.2.1
  exact Nat.smoothNumbers_mono (Nat.succ_le_of_lt (band_bounds hn hc).2.2) hsmooth

theorem lower_dyadic_bound_of_large {n : ℕ} {x : ℝ} (hn : 2 ≤ n) (hc : ¬n.Prime)
    (hlarge : x < largestPrime n) : x / 2 < ((2 ^ band n : ℕ) : ℝ) := by
  have hupper : (largestPrime n : ℝ) < 2 * ((2 ^ band n : ℕ) : ℝ) := by
    exact_mod_cast (band_bounds hn hc).2.2
  linarith

theorem cap_in_band {A : Multiset ℕ} {n : ℕ} {α : ℝ} (hn : n ∈ A)
    (hnTwo : 2 ≤ n) (hnComp : ¬n.Prime)
    (stable : ∀ u ∈ A, ∀ p : ℕ, p.Prime → p ∣ u → A.count u < p)
    (hgroup : α / 2 < (A.count n : ℝ) / n) :
    α ≤ 2 * ((cofactor n).minFac : ℝ) / (((2 ^ band n : ℕ) : ℝ) * cofactor n) := by
  obtain ⟨_, hq, hfactor, _, hmin⟩ := largest_cofactor_properties hnTwo hnComp
  exact Erdos312Composite.dyadic_cap_of_cofactor hn hq (by positivity)
    (band_bounds hnTwo hnComp).2.1 hfactor hmin stable hgroup

def fibre (resonance : Finset ℕ) (j q : ℕ) : Finset ℕ :=
  resonance.filter fun n => band n = j ∧ cofactor n = q

theorem card_eq_sum_fibres (resonance bands : Finset ℕ) (cofactors : ℕ → Finset ℕ)
    (hb : ∀ n ∈ resonance, band n ∈ bands)
    (hq : ∀ n ∈ resonance, cofactor n ∈ cofactors (band n)) :
    resonance.card = ∑ j ∈ bands, ∑ q ∈ cofactors j, (fibre resonance j q).card := by
  calc
    _ = ∑ j ∈ bands, (resonance.filter fun n => band n = j).card :=
      Finset.card_eq_sum_card_fiberwise hb
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hmaps : ∀ n ∈ resonance.filter (fun n => band n = j),
          cofactor n ∈ cofactors j := by
        intro n hn
        obtain ⟨hn, hband⟩ := Finset.mem_filter.mp hn
        simpa only [hband] using hq n hn
      simpa only [fibre, Finset.filter_filter, and_comm] using
        Finset.card_eq_sum_card_fiberwise hmaps

theorem fibre_card_le_eligible (resonance window : Finset ℕ) (j q : ℕ)
    (hq : 0 < q) (hpositive : ∀ t ∈ window, 0 < t)
    (hcomp : ∀ n ∈ resonance, 2 ≤ n ∧ ¬n.Prime)
    (hres : ∀ n ∈ resonance, ∃ t ∈ window, n ∣ t) :
    (fibre resonance j q).card ≤ (Erdos312CofactorWindow.eligiblePrimes window q (2 ^ j)).card := by
  apply Finset.card_le_card_of_injOn largestPrime
  · intro n hn
    obtain ⟨hn, hj, hqeq⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnTwo, hnComp⟩ := hcomp n hn
    obtain ⟨hp, _, hfactor, _, _⟩ := largest_cofactor_properties hnTwo hnComp
    obtain ⟨t, ht, hnt⟩ := hres n hn
    refine (Erdos312CofactorWindow.mem_eligiblePrimes hq hpositive).2
      ⟨hp, ?_, t, ht, ?_⟩
    · simpa only [hj] using (band_bounds hnTwo hnComp).2.1
    · simpa only [← hqeq, ← hfactor] using hnt
  · intro a ha b hb heq
    obtain ⟨ha, _, haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, _, hbq⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, _, haf, _, _⟩ := largest_cofactor_properties (hcomp a ha).1 (hcomp a ha).2
    obtain ⟨_, _, hbf, _, _⟩ := largest_cofactor_properties (hcomp b hb).1 (hcomp b hb).2
    calc
      a = largestPrime a * cofactor a := haf
      _ = largestPrime b * cofactor b := by rw [heq, haq, hbq]
      _ = b := hbf.symm

theorem resonance_card_le_sum (resonance window bands : Finset ℕ)
    (cofactors : ℕ → Finset ℕ) (N lower upper : ℝ) (hN : 1 ≤ N) (hint : lower ≤ upper)
    (hpositive : ∀ t ∈ window, 0 < t ∧ (t : ℝ) ≤ N ^ 3)
    (hwindow : ∀ t ∈ window, lower ≤ (t : ℝ) ∧ (t : ℝ) ≤ upper)
    (hcomp : ∀ n ∈ resonance, 2 ≤ n ∧ ¬n.Prime)
    (hres : ∀ n ∈ resonance, ∃ t ∈ window, n ∣ t)
    (hb : ∀ n ∈ resonance, band n ∈ bands)
    (hq : ∀ n ∈ resonance, cofactor n ∈ cofactors (band n))
    (hbpos : ∀ j ∈ bands, 0 < j) (hqpos : ∀ j ∈ bands, ∀ q ∈ cofactors j, 0 < q) :
    (resonance.card : ℝ) ≤ ∑ j ∈ bands, ∑ q ∈ cofactors j,
      (1 + (upper - lower) / q) * (3 * Real.log N / Real.log (2 ^ j : ℕ)) := by
  rw [card_eq_sum_fibres resonance bands cofactors hb hq, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro q hqmem
  have hqpos := hqpos j hj q hqmem
  have hcount := fibre_card_le_eligible resonance window j q hqpos
    (fun t ht => (hpositive t ht).1) hcomp hres
  exact (Nat.cast_le.mpr hcount).trans <|
    Erdos312CofactorWindow.cofactor_interval_count_cube window q (2 ^ j) N lower upper
      hqpos (Nat.one_lt_two_pow (hbpos j hj).ne') hN hint hpositive hwindow


end Erdos312ResonanceBuckets

end

section

namespace Erdos312Composite

open Finset Erdos312ResonanceBuckets

noncomputable def intervalIntegers (N a b : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊N ^ 3⌋₊ + 1)).filter fun t =>
    0 < t ∧ (t : ℝ) ≤ N ^ 3 ∧ a ≤ t ∧ (t : ℝ) ≤ b

theorem mem_intervalIntegers {N a b : ℝ} {t : ℕ} :
    t ∈ intervalIntegers N a b ↔ 0 < t ∧ (t : ℝ) ≤ N ^ 3 ∧ a ≤ t ∧ (t : ℝ) ≤ b := by
  classical
  simp only [intervalIntegers, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (le_trans (Nat.cast_nonneg t) h.2.1)).2 h.2.1)

noncomputable def groupRatio (i : ℕ) : ℝ := ((2 : ℝ) ^ i)⁻¹

noncomputable def groupLength (W x : ℝ) (i : ℕ) : ℝ :=
  W * Real.sqrt (x * max x (groupRatio i)⁻¹)

noncomputable def resonantNumbers (A : Multiset ℕ) (N W a : ℝ) (i : ℕ) : Finset ℕ := by
  classical
  exact (groupedSupport A i).filter fun n =>
    ∃ t : ℕ, t ∈ intervalIntegers N a (a + groupLength W (Real.log N) i) ∧ n ∣ t

theorem mem_resonantNumbers {A : Multiset ℕ} {N W a : ℝ} {i n : ℕ} :
    n ∈ resonantNumbers A N W a i ↔ n ∈ groupedSupport A i ∧ ∃ t : ℕ,
      0 < t ∧ (t : ℝ) ≤ N ^ 3 ∧ a ≤ t ∧ (t : ℝ) ≤ a + groupLength W (Real.log N) i ∧ n ∣ t := by
  classical
  simp [resonantNumbers, mem_intervalIntegers, and_assoc]

theorem groupRatio_lower {A : Multiset ℕ} {i n : ℕ} (hn : n ∈ groupedSupport A i) :
    groupRatio i / 2 < (A.count n : ℝ) / n := by
  exact (Finset.mem_filter.mp hn).2.1

theorem composite_weight_le_inv_largest_prime {A : Multiset ℕ} {n : ℕ}
    (hn : n ∈ A) (hnTwo : 2 ≤ n) (hnComp : ¬ n.Prime)
    (stable : ∀ m ∈ A, ∀ p : ℕ, p.Prime → p ∣ m → A.count m < p) :
    (A.count n : ℝ) / n ≤ ((largestPrime n : ℕ) : ℝ)⁻¹ := by
  obtain ⟨hp, hqTwo, hnFactor, _, hmin⟩ := largest_cofactor_properties hnTwo hnComp
  have qPos : 0 < cofactor n := by omega
  have nPos : 0 < n := by omega
  have pReal : (0 : ℝ) < largestPrime n := by exact_mod_cast hp.pos
  have qReal : (0 : ℝ) < cofactor n := by exact_mod_cast qPos
  have count_bound : A.count n ≤ cofactor n := by
    have hnmin := stable n hn n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
    rw [hmin] at hnmin
    exact hnmin.le.trans (Nat.minFac_le qPos)
  have factorReal : (n : ℝ) = (largestPrime n : ℝ) * (cofactor n : ℝ) := by exact_mod_cast hnFactor
  calc
    _ ≤ (cofactor n : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr count_bound) (Nat.cast_nonneg _)
    _ = _ := by rw [factorReal]; field_simp

end Erdos312Composite

end

section

namespace Erdos312Composite

open Finset Erdos312SmallPrimeMass Erdos312ResonanceBuckets

theorem small_iff_largest_prime_le {A : Multiset ℕ} {n : ℕ} {x : ℝ}
    (hn : n ∈ A) (hnTwo : 2 ≤ n) (hnComp : ¬ n.Prime) :
    n ∈ smallPrimePart A x ↔ (largestPrime n : ℝ) ≤ x := by
  obtain ⟨hP, _, hfactor, hsmooth, _⟩ := largest_cofactor_properties hnTwo hnComp
  constructor
  · intro h
    exact (mem_smallPrimePart.mp h).2 _ hP ⟨cofactor n, hfactor⟩
  · intro h
    refine mem_smallPrimePart.mpr ⟨hn, fun p hp hdvd => ?_⟩
    rw [hfactor] at hdvd
    rcases hp.dvd_mul.mp hdvd with hmain | hq
    · rcases (Nat.dvd_prime hP).mp hmain with one | eq
      · exact False.elim (hp.ne_one one)
      · simpa only [eq] using h
    · have hh := Nat.mem_smoothNumbers'.mp hsmooth p hp hq
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hh)).trans h

theorem grouped_small_support (A : Multiset ℕ) (x : ℝ) (i : ℕ)
    (composite : ∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime) :
    groupedSupport (smallPrimePart A x) i =
      (groupedSupport A i).filter (fun n => (largestPrime n : ℝ) ≤ x) := by
  classical
  ext n
  simp only [groupedSupport, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · intro ⟨hn, lo, hi⟩
    have hnA := (mem_smallPrimePart.mp hn).1
    have limit := (small_iff_largest_prime_le hnA (composite n hnA).1 (composite n hnA).2).mp hn
    rw [count_smallPrimePart_of_mem hn] at lo hi
    exact ⟨⟨hnA, lo, hi⟩, limit⟩
  · intro ⟨⟨hnA, lo, hi⟩, limit⟩
    have hn := (small_iff_largest_prime_le hnA (composite n hnA).1 (composite n hnA).2).mpr limit
    rw [← count_smallPrimePart_of_mem hn] at lo hi
    exact ⟨hn, lo, hi⟩

theorem small_mass_grouped (A : Multiset ℕ) {δ : ℝ} (δPos : 0 < δ) (x : ℝ)
    (composite : ∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime)
    (hlimit : ∀ n ∈ A, (n : ℝ) < δ⁻¹)
    (stable : ∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) :
    ((smallPrimePart A x).map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
      ∑ i ∈ Finset.range ⌈Real.log δ⁻¹ / Real.log 2⌉₊,
        ∑ n ∈ (groupedSupport A i).filter (fun n => (largestPrime n : ℝ) ≤ x),
          (A.count n : ℝ) / n := by
  classical
  let S := smallPrimePart A x
  have sub (n : ℕ) (hn : n ∈ S) : n ∈ A := (mem_smallPrimePart.mp hn).1
  have grouped := mass_as_grouped_sum S δPos
    (fun n hn => ⟨(composite n (sub n hn)).1, hlimit n (sub n hn)⟩)
    (fun n hn p hp hpn => by
      rw [count_smallPrimePart_of_mem hn]
      exact stable n (sub n hn) p hp hpn)
  rw [grouped]
  apply Finset.sum_congr rfl
  intro i _
  rw [← grouped_small_support A x i composite]
  apply Finset.sum_congr rfl
  intro n hn
  have hnS : n ∈ S := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hn).1
  rw [count_smallPrimePart_of_mem hnS]

end Erdos312Composite

end

section

open scoped BigOperators

namespace Erdos312Composite

theorem sum_geometric_below (s : Finset ℕ) {r b : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, r ^ i ≤ b) :
    ∑ i ∈ s, r ^ i ≤ b * (1 - r)⁻¹ := by
  classical
  by_cases hs : s.Nonempty
  · let k := s.min' hs
    have hk : k ∈ s := Finset.min'_mem s hs
    have hmin (i : ℕ) (hi : i ∈ s) : k ≤ i := Finset.min'_le s i hi
    have injective : Set.InjOn (fun i : ℕ => i - k) (↑s : Set ℕ) := by
      intro i hi j hj hij
      have h_i := hmin i hi
      have h_j := hmin j hj
      simp only at hij
      omega
    have tail : (∑ j ∈ s.image (fun i => i - k), r ^ j) ≤ (1 - r)⁻¹ := by
      have abs_lt : |r| < 1 := by simpa [abs_of_nonneg hr] using hr'
      rw [← tsum_geometric_of_abs_lt_one abs_lt]
      exact (summable_geometric_of_abs_lt_one abs_lt).sum_le_tsum _ (fun j _ ↦ pow_nonneg hr j)
    calc
      ∑ i ∈ s, r ^ i = r ^ k * ∑ j ∈ s.image (fun i => i - k), r ^ j := by
        rw [Finset.sum_image injective, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← pow_add, Nat.add_sub_of_le (hmin i hi)]
      _ ≤ r ^ k * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left tail (pow_nonneg hr k)
      _ ≤ b * (1 - r)⁻¹ := mul_le_mul_of_nonneg_right (h k hk) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

theorem sum_dyadic_below (s : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ((2 : ℝ) ^ i)⁻¹ ≤ b) :
    ∑ i ∈ s, ((2 : ℝ) ^ i)⁻¹ ≤ 2 * b := by
  have main := sum_geometric_below s (r := 1 / 2) (by norm_num) (by norm_num) hb
  simp only [one_div, inv_pow] at main
  rw [show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num] at main
  simpa [mul_comm] using main h

theorem sum_sqrt_dyadic_below (s : Finset ℕ) {b : ℝ}
    (h : ∀ i ∈ s, ((2 : ℝ) ^ i)⁻¹ ≤ b) :
    ∑ i ∈ s, Real.sqrt (((2 : ℝ) ^ i)⁻¹) ≤ 4 * Real.sqrt b := by
  let r := Real.sqrt (1 / 2 : ℝ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 3 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have sqrt_pow (i : ℕ) : Real.sqrt (((2 : ℝ) ^ i)⁻¹) = r ^ i := by
    rw [← inv_pow]
    induction i with
    | zero => simp
    | succ i hi =>
        rw [pow_succ, Real.sqrt_mul (pow_nonneg (by norm_num) _), hi, pow_succ]
        norm_num [r]
  have capped (i : ℕ) (hi : i ∈ s) : r ^ i ≤ Real.sqrt b := by
    rw [← sqrt_pow]
    exact Real.sqrt_le_sqrt (h i hi)
  simp_rw [sqrt_pow]
  refine (sum_geometric_below s hr (by linarith) (Real.sqrt_nonneg _) capped).trans ?_
  rw [mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have range : (1 : ℝ) / 4 ≤ 1 - r := by linarith
  simpa [one_div] using
    (one_div_le (by linarith : 0 < 1 - r) (by norm_num : (0 : ℝ) < 4)).2 range

theorem sum_inv_log_dyadic_sq (s : Finset ℕ) :
    ∑ i ∈ s, (Real.log ((2 : ℝ) ^ i) ^ 2)⁻¹ ≤
      (Real.pi ^ 2 / 6) * (Real.log 2 ^ 2)⁻¹ := by
  have invSq (i : ℕ) : (Real.log ((2 : ℝ) ^ i) ^ 2)⁻¹ =
      ((i : ℝ) ^ 2)⁻¹ * (Real.log 2 ^ 2)⁻¹ := by
    rw [Real.log_pow, mul_pow, mul_inv_rev, mul_comm]
  have invSq_sum : ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    simpa only [one_div] using hasSum_zeta_two.summable.sum_le_tsum s
      (fun j _ ↦ by positivity : ∀ j ∉ s, 0 ≤ (1 : ℝ) / (j : ℝ) ^ 2)
      |>.trans_eq hasSum_zeta_two.tsum_eq
  simp_rw [invSq, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right invSq_sum (by positivity)

theorem sum_sqrt_large_scales (s : Finset ℕ) {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ s, x / 2 ≤ (2 : ℝ) ^ i) :
    ∑ i ∈ s, Real.sqrt (x / (2 : ℝ) ^ i) ≤ 4 * Real.sqrt 2 := by
  have cap (i : ℕ) (hi : i ∈ s) : ((2 : ℝ) ^ i)⁻¹ ≤ (2 : ℝ) / x := by
    have hscale := (inv_le_inv₀ (by positivity : 0 < (2 : ℝ) ^ i)
      (by positivity : 0 < x / 2)).2 (h i hi)
    simpa [div_eq_mul_inv, mul_inv_rev] using hscale
  have term (i : ℕ) : Real.sqrt (x / (2 : ℝ) ^ i) =
      Real.sqrt x * Real.sqrt (((2 : ℝ) ^ i)⁻¹) := by
    rw [div_eq_mul_inv, Real.sqrt_mul hx.le]
  simp_rw [term, ← Finset.mul_sum]
  calc
    _ ≤ Real.sqrt x * (4 * Real.sqrt (2 / x)) :=
      mul_le_mul_of_nonneg_left (sum_sqrt_dyadic_below s cap) (Real.sqrt_nonneg _)
    _ = 4 * Real.sqrt 2 := by
      rw [mul_left_comm, ← Real.sqrt_mul hx.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hx.ne']

end Erdos312Composite

end

section

namespace Erdos312CofactorWeights

open scoped BigOperators

noncomputable def weight (q : ℕ) : ℝ :=
  Real.sqrt q.minFac / (q : ℝ) ^ (3 / 2 : ℝ)

theorem prime_weight {q : ℕ} (hq : q.Prime) : weight q = (q : ℝ)⁻¹ := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq.pos
  rw [weight, hq.minFac_eq, Real.sqrt_eq_rpow, ← Real.rpow_sub hqReal]
  rw [show (1 / 2 : ℝ) - 3 / 2 = -1 by norm_num, Real.rpow_neg_one]

theorem composite_weight {q : ℕ} (hq : 0 < q) (hprime : ¬q.Prime) :
    weight q ≤ (q : ℝ) ^ (-5 / 4 : ℝ) := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hsquare : ((q.minFac : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) := by
    exact_mod_cast Nat.minFac_sq_le_self hq hprime
  have hmin : ((q.minFac : ℕ) : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_sq (show 0 ≤ ((q.minFac : ℕ) : ℝ) by positivity)]
    exact Real.sqrt_le_sqrt hsquare
  calc
    weight q ≤ Real.sqrt (Real.sqrt q) / (q : ℝ) ^ (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hmin) (Real.rpow_nonneg hqReal.le _)
    _ = (q : ℝ) ^ (-5 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hqReal.le,
        ← Real.rpow_sub hqReal]
      congr 1
      norm_num

noncomputable def compositeBound : ℝ := ∑' q : ℕ, (q : ℝ) ^ (-5 / 4 : ℝ)

theorem compositeBound_nonneg : 0 ≤ compositeBound :=
  tsum_nonneg fun q => Real.rpow_nonneg (Nat.cast_nonneg q) _

theorem finite_composite_sum (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q ∧ ¬q.Prime) :
    (∑ q ∈ s, weight q) ≤ compositeBound := by
  have hsum : Summable (fun q : ℕ => (q : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact (Finset.sum_le_sum fun q hq => composite_weight (hs q hq).1 (hs q hq).2).trans
    (hsum.sum_le_tsum s (fun q _ => Real.rpow_nonneg (Nat.cast_nonneg q) _))

theorem finite_smooth_prime_sum (N : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ∈ Nat.smoothNumbers N) :
    (∑ q ∈ s, weight q) ≤ 1 + Real.log N := by
  have hsubset : s ⊆ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hprime, hsmooth⟩ := hs q hq
    have hmem : q ∈ q.primeFactorsList :=
      (Nat.mem_primeFactorsList_iff_dvd hprime.ne_zero hprime).mpr dvd_rfl
    exact Finset.mem_Icc.mpr
      ⟨hprime.one_lt.le, ((Nat.mem_smoothNumbers.mp hsmooth).2 q hmem).le⟩
  calc
    (∑ q ∈ s, weight q) = ∑ q ∈ s, (q : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun q hq => prime_weight (hs q hq).1
    _ ≤ ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q)
    _ ≤ 1 + Real.log N := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log N

theorem finite_smooth_sum (N : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 2 ≤ q ∧ q ∈ Nat.smoothNumbers N) :
    (∑ q ∈ s, weight q) ≤ (1 + compositeBound) * (1 + Real.log N) := by
  let primes := s.filter Nat.Prime
  let composites := s.filter (fun q => ¬q.Prime)
  have hprimes := finite_smooth_prime_sum N primes (fun q hq => by
    obtain ⟨hqs, hqp⟩ := Finset.mem_filter.mp hq
    exact ⟨hqp, (hs q hqs).2⟩)
  have hcomposites := finite_composite_sum composites (fun q hq => by
    obtain ⟨hqs, hqp⟩ := Finset.mem_filter.mp hq
    exact ⟨zero_lt_two.trans_le (hs q hqs).1, hqp⟩)
  have hlog : 0 ≤ Real.log N := by
    by_cases hn : N = 0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))
  calc
    (∑ q ∈ s, weight q) = (∑ q ∈ primes, weight q) + ∑ q ∈ composites, weight q :=
      (Finset.sum_filter_add_sum_filter_not s Nat.Prime weight).symm
    _ ≤ 1 + Real.log N + compositeBound := add_le_add hprimes hcomposites
    _ ≤ (1 + compositeBound) * (1 + Real.log N) := by
      nlinarith [mul_nonneg compositeBound_nonneg hlog]

theorem finite_smooth_sum_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s : Finset ℕ),
      (∀ q ∈ s, 2 ≤ q ∧ q ∈ Nat.smoothNumbers N) →
      (∑ q ∈ s, weight q) ≤ C * (1 + Real.log N) :=
  ⟨1 + compositeBound, add_pos_of_pos_of_nonneg zero_lt_one compositeBound_nonneg,
    finite_smooth_sum⟩


end Erdos312CofactorWeights

end

section

namespace Erdos312Composite

open Finset

theorem sum_weighted_groups (s : Finset ℕ) (counts : ℕ → ℝ)
    {cap factor width q : ℝ} (capNonneg : 0 ≤ cap) (factorNonneg : 0 ≤ factor)
    (widthNonneg : 0 ≤ width) (qPos : 0 < q)
    (hCap : ∀ i ∈ s, ((2 : ℝ) ^ i)⁻¹ ≤ cap)
    (hLocal : ∀ i ∈ s, counts i ≤ factor *
      (1 + width / (q * Real.sqrt (((2 : ℝ) ^ i)⁻¹)))) :
    ∑ i ∈ s, ((2 : ℝ) ^ i)⁻¹ * counts i ≤
      factor * (2 * cap + (width / q) * (4 * Real.sqrt cap)) := by
  let α (i : ℕ) : ℝ := ((2 : ℝ) ^ i)⁻¹
  have α_pos (i : ℕ) : 0 < α i := by dsimp [α]; positivity
  have per_group (i : ℕ) (hi : i ∈ s) : α i * counts i ≤
      factor * (α i + (width / q) * Real.sqrt (α i)) := by
    have hRoot := Real.sqrt_pos.mpr (α_pos i)
    have simplification : α i * (1 + width / (q * Real.sqrt (α i))) =
        α i + (width / q) * Real.sqrt (α i) := by
      field_simp [qPos.ne', hRoot.ne']
      nlinarith [Real.sq_sqrt (α_pos i).le]
    calc
      _ ≤ α i * (factor * (1 + width / (q * Real.sqrt (α i)))) :=
        mul_le_mul_of_nonneg_left (hLocal i hi) (α_pos i).le
      _ = _ := by rw [mul_left_comm, simplification]
  change ∑ i ∈ s, α i * counts i ≤ _
  calc
    _ ≤ ∑ i ∈ s, factor * (α i + (width / q) * Real.sqrt (α i)) := Finset.sum_le_sum per_group
    _ = factor * ((∑ i ∈ s, α i) + (width / q) * ∑ i ∈ s, Real.sqrt (α i)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (sum_dyadic_below s capNonneg hCap)
        (mul_le_mul_of_nonneg_left (sum_sqrt_dyadic_below s hCap)
          (div_nonneg widthNonneg qPos.le))) factorNonneg

theorem window_width_le {α x W : ℝ} (α_pos : 0 < α) (x_pos : 0 < x) (W_nonneg : 0 ≤ W)
    (xα : α / 2 < x⁻¹) :
    W * Real.sqrt (x * max x α⁻¹) ≤ W * Real.sqrt (2 * x) / Real.sqrt α := by
  have twox : x ≤ 2 / α := by
    have hc : α / 2 * x < 1 := (lt_div_iff₀ x_pos).1 (by simpa [one_div] using xα)
    apply (le_div_iff₀ α_pos).2
    nlinarith
  have a_inv : α⁻¹ ≤ 2 / α := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) α_pos.le
  have max_le : max x α⁻¹ ≤ 2 / α := max_le twox a_inv
  calc
    _ ≤ W * Real.sqrt (x * (2 / α)) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left max_le x_pos.le)) W_nonneg
    _ = _ := by
      rw [← mul_div_assoc, mul_comm x 2, Real.sqrt_div (by positivity), mul_div_assoc]

theorem weighted_cofactor_groups (indices : Finset ℕ) (counts : ℕ → ℝ)
    {x Y W : ℝ} {q : ℕ} (xPos : 0 < x) (YLarge : 1 < Y) (WNonneg : 0 ≤ W) (qPos : 0 < q)
    (hCap : ∀ i ∈ indices, ((2 : ℝ) ^ i)⁻¹ ≤ 2 * (q.minFac : ℝ) / (Y * q))
    (hLocal : ∀ i ∈ indices, counts i ≤ (3 * x / Real.log Y) *
      (1 + (W * Real.sqrt (2 * x)) / ((q : ℝ) * Real.sqrt (((2 : ℝ) ^ i)⁻¹)))) :
    ∑ i ∈ indices, ((2 : ℝ) ^ i)⁻¹ * counts i ≤
      (3 * x / Real.log Y) * (4 / Y * ((q.minFac : ℝ) / q) +
        8 * W * Real.sqrt (x / Y) * Erdos312CofactorWeights.weight q) := by
  have YPos : 0 < Y := zero_lt_one.trans YLarge
  have qRPos : (0 : ℝ) < q := by exact_mod_cast qPos
  have logs : 0 < Real.log Y := Real.log_pos YLarge
  refine (sum_weighted_groups indices counts (by positivity) (by positivity)
    (by positivity) qRPos hCap hLocal).trans_eq ?_
  have scale : Real.sqrt (2 * x) * Real.sqrt (2 * (q.minFac : ℝ) / (Y * q)) =
      2 * Real.sqrt (x / Y) * (Real.sqrt q.minFac / Real.sqrt q) := by
    have rewrite_arg : 2 * x * (2 * (q.minFac : ℝ) / (Y * q)) =
        2 ^ 2 * ((x / Y) * ((q.minFac : ℝ) / q)) := by field_simp
    rw [← Real.sqrt_mul (by positivity), rewrite_arg, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity),
      Real.sqrt_div (Nat.cast_nonneg _)]
    ring
  have weight_eq : Erdos312CofactorWeights.weight q = Real.sqrt q.minFac / (Real.sqrt q * q) := by
    rw [Erdos312CofactorWeights.weight, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add qRPos, Real.rpow_one]
    rw [Real.sqrt_eq_rpow (q : ℝ)]
  congr 1
  rw [weight_eq]
  calc
    _ = 4 / Y * ((q.minFac : ℝ) / q) +
        4 * W / q * (Real.sqrt (2 * x) * Real.sqrt (2 * (q.minFac : ℝ) / (Y * q))) := by ring
    _ = _ := by rw [scale]; ring

end Erdos312Composite

end

section

open scoped BigOperators

namespace Erdos312Composite

/-- Sum the two cofactor contributions over a finite set of admissible dyadic bands. -/
theorem band_sum_le_const_mul (W : ℝ) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 < x → ∀ (bands : Finset ℕ) (T : ℕ → Finset ℕ),
      (∀ j ∈ bands, 1 ≤ j ∧ x / 2 ≤ (2 : ℝ) ^ j) →
      (∀ j ∈ bands, ∀ q ∈ T j, 2 ≤ q ∧ q ∈ Nat.smoothNumbers (2 * 2 ^ j)) →
      (∑ j ∈ bands, (3 * x / Real.log ((2 : ℝ) ^ j)) *
        ((4 / (2 : ℝ) ^ j) * (∑ q ∈ T j, (q.minFac : ℝ) / q) +
          8 * W * Real.sqrt (x / (2 : ℝ) ^ j) * (∑ q ∈ T j, Erdos312CofactorWeights.weight q)))
      ≤ C * x := by
  obtain ⟨Cs, hCs, hS⟩ := Erdos312SmoothAsymptotic.finite_mass_le_const_mul_div_log
  obtain ⟨Cr, hCr, hR⟩ := Erdos312CofactorWeights.finite_smooth_sum_uniform
  let a : ℝ := 24 * Cs
  let b : ℝ := 24 * W * Cr * (2 + (Real.log 2)⁻¹)
  let D : ℝ := a * ((Real.pi ^ 2 / 6) * (Real.log 2 ^ 2)⁻¹) + b * (4 * Real.sqrt 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨1 + D, by dsimp [D]; positivity, ?_⟩
  intro x hx bands T hbands hT
  have hband (j : ℕ) (hj : j ∈ bands) :
      (3 * x / Real.log ((2 : ℝ) ^ j)) *
        ((4 / (2 : ℝ) ^ j) * (∑ q ∈ T j, (q.minFac : ℝ) / q) +
          8 * W * Real.sqrt (x / (2 : ℝ) ^ j) * (∑ q ∈ T j, Erdos312CofactorWeights.weight q))
      ≤ x * (a * (Real.log ((2 : ℝ) ^ j) ^ 2)⁻¹ + b * Real.sqrt (x / (2 : ℝ) ^ j)) := by
    let Y : ℝ := (2 : ℝ) ^ j
    let L : ℝ := Real.log Y
    let N : ℕ := 2 * 2 ^ j
    let R : ℝ := Real.sqrt (x / Y)
    change (3 * x / L) * ((4 / Y) * (∑ q ∈ T j, (q.minFac : ℝ) / q) +
      8 * W * R * (∑ q ∈ T j, Erdos312CofactorWeights.weight q)) ≤ x * (a * (L ^ 2)⁻¹ + b * R)
    have hY : 0 < Y := by dsimp [Y]; positivity
    have hY₂ : (2 : ℝ) ≤ Y := by
      simpa [Y] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hbands j hj).1
    have hlow : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hY₂
    have hL : 0 < L := hlog2.trans_le hlow
    have hN : 2 ≤ N := by
      have hpow : 0 < (2 : ℕ) ^ j := by positivity
      dsimp [N]
      omega
    have hNreal : (N : ℝ) = 2 * Y := by simp [N, Y]
    have hlogN : Real.log N = Real.log 2 + L := by
      rw [hNreal, Real.log_mul (by norm_num) hY.ne']
    have hfixedS : (∑ q ∈ T j, (q.minFac : ℝ) / q) ≤ Cs * (2 * Y) / L := by
      refine (hS N hN (T j) (fun q hq => ⟨(hT j hj q hq).2, by have := (hT j hj q hq).1; omega⟩)).trans ?_
      have hlogY : L ≤ Real.log N := by linarith only [hlogN, hlog2]
      rw [hNreal] at hlogY ⊢
      apply div_le_div_of_nonneg_left (by positivity) hL
      exact hlogY
    have hfixedR : (∑ q ∈ T j, Erdos312CofactorWeights.weight q) ≤ Cr * ((2 + (Real.log 2)⁻¹) * L) := by
      refine (hR N (T j) (hT j hj)).trans (mul_le_mul_of_nonneg_left ?_ hCr.le)
      have hinv : 1 ≤ (Real.log 2)⁻¹ * L := by
        rw [← div_eq_inv_mul, one_le_div hlog2]
        exact hlow
      rw [hlogN, add_mul]
      linarith only [hinv, hlow]
    have hSterm : (4 / Y) * (∑ q ∈ T j, (q.minFac : ℝ) / q) ≤ 8 * Cs / L := by
      calc
        _ ≤ (4 / Y) * (Cs * (2 * Y) / L) := mul_le_mul_of_nonneg_left hfixedS (by positivity)
        _ = _ := by field_simp [hY.ne', hL.ne']; ring
    have hRterm : 8 * W * R * (∑ q ∈ T j, Erdos312CofactorWeights.weight q) ≤
        8 * W * R * (Cr * ((2 + (Real.log 2)⁻¹) * L)) :=
      mul_le_mul_of_nonneg_left hfixedR (by dsimp [R]; positivity)
    calc
      _ ≤ (3 * x / L) * (8 * Cs / L + 8 * W * R * (Cr * ((2 + (Real.log 2)⁻¹) * L))) :=
        mul_le_mul_of_nonneg_left (add_le_add hSterm hRterm) (by positivity)
      _ = _ := by dsimp [a, b]; field_simp [hL.ne']; ring
  calc
    _ ≤ ∑ j ∈ bands, x * (a * (Real.log ((2 : ℝ) ^ j) ^ 2)⁻¹ + b * Real.sqrt (x / (2 : ℝ) ^ j)) :=
      Finset.sum_le_sum hband
    _ = x * (a * (∑ j ∈ bands, (Real.log ((2 : ℝ) ^ j) ^ 2)⁻¹) +
        b * (∑ j ∈ bands, Real.sqrt (x / (2 : ℝ) ^ j))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ x * D := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (sum_inv_log_dyadic_sq bands) ha)
      (mul_le_mul_of_nonneg_left (sum_sqrt_large_scales bands hx fun j hj => (hbands j hj).2) hb)) hx.le
    _ ≤ (1 + D) * x := by linarith only [hx]

end Erdos312Composite

end

section

namespace Erdos312FibreSum

open Erdos312ResonanceBuckets
open scoped BigOperators

def unionResonances (indices : Finset ℕ) (res : ℕ → Finset ℕ) : Finset ℕ :=
  indices.biUnion res

def bands (indices : Finset ℕ) (res : ℕ → Finset ℕ) : Finset ℕ :=
  (unionResonances indices res).image band

def cofactors (indices : Finset ℕ) (res : ℕ → Finset ℕ) (j : ℕ) : Finset ℕ :=
  ((unionResonances indices res).filter fun n => band n = j).image cofactor

def activeIndices (indices : Finset ℕ) (res : ℕ → Finset ℕ) (j q : ℕ) : Finset ℕ :=
  indices.filter fun i => (fibre (res i) j q).Nonempty

theorem mem_unionResonances {indices : Finset ℕ} {res : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ unionResonances indices res ↔ ∃ i ∈ indices, n ∈ res i :=
  Finset.mem_biUnion

theorem mem_bands {indices : Finset ℕ} {res : ℕ → Finset ℕ} {j : ℕ} :
    j ∈ bands indices res ↔ ∃ i ∈ indices, ∃ n ∈ res i, band n = j := by
  constructor
  · intro hj
    obtain ⟨n, hn, hband⟩ := Finset.mem_image.mp hj
    obtain ⟨i, hi, hn⟩ := mem_unionResonances.mp hn
    exact ⟨i, hi, n, hn, hband⟩
  · rintro ⟨i, hi, n, hn, hband⟩
    exact Finset.mem_image.mpr ⟨n, mem_unionResonances.mpr ⟨i, hi, hn⟩, hband⟩

theorem mem_cofactors {indices : Finset ℕ} {res : ℕ → Finset ℕ} {j q : ℕ} :
    q ∈ cofactors indices res j ↔
      ∃ i ∈ indices, ∃ n ∈ res i, band n = j ∧ cofactor n = q := by
  constructor
  · intro hq
    obtain ⟨n, hn, hcofactor⟩ := Finset.mem_image.mp hq
    obtain ⟨hn, hband⟩ := Finset.mem_filter.mp hn
    obtain ⟨i, hi, hn⟩ := mem_unionResonances.mp hn
    exact ⟨i, hi, n, hn, hband, hcofactor⟩
  · rintro ⟨i, hi, n, hn, hband, hcofactor⟩
    exact Finset.mem_image.mpr
      ⟨n, Finset.mem_filter.mpr ⟨mem_unionResonances.mpr ⟨i, hi, hn⟩, hband⟩, hcofactor⟩

theorem mem_activeIndices {indices : Finset ℕ} {res : ℕ → Finset ℕ} {j q i : ℕ} :
    i ∈ activeIndices indices res j q ↔
      i ∈ indices ∧ ∃ n ∈ res i, band n = j ∧ cofactor n = q := by
  simp only [activeIndices, Finset.mem_filter, Finset.Nonempty, fibre]

theorem cofactor_domain {indices : Finset ℕ} {res : ℕ → Finset ℕ} {j q : ℕ}
    (hq : q ∈ cofactors indices res j)
    (hres : ∀ i ∈ indices, ∀ n ∈ res i, 2 ≤ n ∧ ¬n.Prime) :
    0 < j ∧ 2 ≤ q ∧ q ∈ Nat.smoothNumbers (2 * 2 ^ j) := by
  obtain ⟨i, hi, n, hn, hband, hcofactor⟩ := mem_cofactors.mp hq
  obtain ⟨hnTwo, hnComp⟩ := hres i hi n hn
  rw [← hband, ← hcofactor]
  exact ⟨(band_bounds hnTwo hnComp).1, (largest_cofactor_properties hnTwo hnComp).2.1,
    cofactor_smooth_in_band hnTwo hnComp⟩

theorem band_domain_of_large {indices : Finset ℕ} {res : ℕ → Finset ℕ} {j : ℕ} {x : ℝ}
    (hj : j ∈ bands indices res)
    (hres : ∀ i ∈ indices, ∀ n ∈ res i, 2 ≤ n ∧ ¬n.Prime ∧ x < largestPrime n) :
    0 < j ∧ x / 2 < ((2 ^ j : ℕ) : ℝ) := by
  obtain ⟨i, hi, n, hn, hband⟩ := mem_bands.mp hj
  obtain ⟨hnTwo, hnComp, hlarge⟩ := hres i hi n hn
  rw [← hband]
  exact ⟨(band_bounds hnTwo hnComp).1, lower_dyadic_bound_of_large hnTwo hnComp hlarge⟩

theorem card_eq_global_sum_fibres (indices : Finset ℕ) (res : ℕ → Finset ℕ)
    {i : ℕ} (hi : i ∈ indices) :
    (res i).card = ∑ j ∈ bands indices res, ∑ q ∈ cofactors indices res j,
      (fibre (res i) j q).card := by
  apply card_eq_sum_fibres
  · intro n hn
    exact mem_bands.mpr ⟨i, hi, n, hn, rfl⟩
  · intro n hn
    exact mem_cofactors.mpr ⟨i, hi, n, hn, rfl, rfl⟩

theorem weighted_sum_eq_regrouped (indices : Finset ℕ) (res : ℕ → Finset ℕ)
    (α : ℕ → ℝ) :
    ∑ i ∈ indices, α i * ((res i).card : ℝ) =
      ∑ j ∈ bands indices res, ∑ q ∈ cofactors indices res j,
        ∑ i ∈ activeIndices indices res j q, α i * ((fibre (res i) j q).card : ℝ) := by
  let term (i j q : ℕ) := α i * ((fibre (res i) j q).card : ℝ)
  change ∑ i ∈ indices, α i * ((res i).card : ℝ) =
    ∑ j ∈ bands indices res, ∑ q ∈ cofactors indices res j,
      ∑ i ∈ activeIndices indices res j q, term i j q
  calc
    _ = ∑ i ∈ indices, ∑ j ∈ bands indices res, ∑ q ∈ cofactors indices res j, term i j q := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [card_eq_global_sum_fibres indices res hi]
      simp only [Nat.cast_sum, Finset.mul_sum, term]
    _ = ∑ j ∈ bands indices res, ∑ i ∈ indices, ∑ q ∈ cofactors indices res j, term i j q :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [activeIndices, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (fibre (res i) j q).Nonempty
      · simp only [h, if_true]
      · rw [if_neg h]
        simp only [term, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty,
          Nat.cast_zero, mul_zero]


end Erdos312FibreSum

end

section

namespace Erdos312Composite

open Finset Erdos312ResonanceBuckets Erdos312FibreSum

noncomputable def largeResonantNumbers (A : Multiset ℕ) (N W a : ℝ) (i : ℕ) : Finset ℕ := by
  classical
  exact (resonantNumbers A N W a i).filter fun n => Real.log N < (largestPrime n : ℝ)

theorem finite_large_resonance_bound (W : ℝ) (WNonneg : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 < N → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime) →
      (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
      ∀ indices : Finset ℕ, ∀ a : ℕ → ℝ,
        (∑ i ∈ indices, groupRatio i *
          ((largeResonantNumbers A N W (a i) i).card : ℝ)) ≤ C * Real.log N := by
  classical
  obtain ⟨C, CPos, majorant⟩ := band_sum_le_const_mul W WNonneg
  refine ⟨C, CPos, fun N NBig A composite stable indices a => ?_⟩
  let x := Real.log N
  have xPos : 0 < x := Real.log_pos NBig
  let res (i : ℕ) := largeResonantNumbers A N W (a i) i
  let ws (i : ℕ) := intervalIntegers N (a i) (a i + groupLength W x i)
  have resInfo (i n : ℕ) (h : n ∈ res i) :
      n ∈ A ∧ n ∈ groupedSupport A i ∧ x < (largestPrime n : ℝ) ∧ ∃ t ∈ ws i, n ∣ t := by
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp h
    have hmain : n ∈ groupedSupport A i ∧ ∃ t ∈ ws i, n ∣ t := Finset.mem_filter.mp hn
    have hA : n ∈ A := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hmain.1).1
    exact ⟨hA, hmain.1, hp, hmain.2⟩
  have resComp (i : ℕ) (_ : i ∈ indices) (n : ℕ) (hn : n ∈ res i) :
      2 ≤ n ∧ ¬ n.Prime := composite n (resInfo i n hn).1
  let bs := bands indices res
  let qs := cofactors indices res
  have bBounds (j : ℕ) (hj : j ∈ bs) : 1 ≤ j ∧ x / 2 ≤ (2 : ℝ) ^ j := by
    obtain ⟨hjPos, hY⟩ := band_domain_of_large hj
      (fun i hi n hn => ⟨(resComp i hi n hn).1, (resComp i hi n hn).2, (resInfo i n hn).2.2.1⟩)
    exact ⟨hjPos, by exact_mod_cast hY.le⟩
  have qBounds (j : ℕ) (_ : j ∈ bs) (q : ℕ) (hq : q ∈ qs j) :
      2 ≤ q ∧ q ∈ Nat.smoothNumbers (2 * 2 ^ j) := (cofactor_domain hq resComp).2
  have per_fibre (j : ℕ) (hj : j ∈ bs) (q : ℕ) (hq : q ∈ qs j) :
      (∑ i ∈ activeIndices indices res j q, groupRatio i * ((fibre (res i) j q).card : ℝ)) ≤
        (3 * x / Real.log ((2 : ℝ) ^ j)) * (4 / (2 : ℝ) ^ j * ((q.minFac : ℝ) / q) +
          8 * W * Real.sqrt (x / (2 : ℝ) ^ j) * Erdos312CofactorWeights.weight q) := by
    let Y₀ : ℕ := 2 ^ j
    have Y₀big : 1 < Y₀ := Nat.one_lt_two_pow (by have := (bBounds j hj).1; omega)
    have YBig : (1 : ℝ) < Y₀ := by exact_mod_cast Y₀big
    have qPos : 0 < q := lt_of_lt_of_le (by norm_num) (qBounds j hj q hq).1
    have evidence (i : ℕ) (hi : i ∈ activeIndices indices res j q) :
        i ∈ indices ∧ ∃ n ∈ res i, band n = j ∧ cofactor n = q := mem_activeIndices.mp hi
    have cap (i : ℕ) (hi : i ∈ activeIndices indices res j q) :
        groupRatio i ≤ 2 * (q.minFac : ℝ) / ((Y₀ : ℝ) * q) := by
      obtain ⟨hi, n, hn, hband, hcofactor⟩ := evidence i hi
      obtain ⟨hnA, hgroup, _, _⟩ := resInfo i n hn
      obtain ⟨hnTwo, hnComp⟩ := resComp i hi n hn
      simpa only [Y₀, hband, hcofactor] using cap_in_band hnA hnTwo hnComp stable
        (groupRatio_lower hgroup)
    have countBound (i : ℕ) (hi : i ∈ activeIndices indices res j q) :
        ((fibre (res i) j q).card : ℝ) ≤ (3 * x / Real.log (Y₀ : ℝ)) *
          (1 + W * Real.sqrt (2 * x) / ((q : ℝ) * Real.sqrt (groupRatio i))) := by
      obtain ⟨hi, n, hn, _, _⟩ := evidence i hi
      obtain ⟨hnA, hgroup, hp, _⟩ := resInfo i n hn
      obtain ⟨hnTwo, hnComp⟩ := resComp i hi n hn
      have lower := groupRatio_lower hgroup
      have pPos : (0 : ℝ) < largestPrime n := xPos.trans hp
      have inverse := (inv_lt_inv₀ pPos xPos).2 hp
      have wlt := (composite_weight_le_inv_largest_prime hnA hnTwo hnComp stable).trans_lt inverse
      have αPos : 0 < groupRatio i := by dsimp [groupRatio]; positivity
      have width := window_width_le αPos xPos WNonneg (lower.trans wlt)
      have wsBound (t : ℕ) (ht : t ∈ ws i) :
          0 < t ∧ (t : ℝ) ≤ N ^ 3 ∧ a i ≤ t ∧ (t : ℝ) ≤ a i + groupLength W x i :=
        mem_intervalIntegers.mp ht
      have count := fibre_card_le_eligible (res i) (ws i) j q qPos
        (fun t ht => (wsBound t ht).1) (resComp i hi) (fun m hm => (resInfo i m hm).2.2.2)
      have interval : a i ≤ a i + groupLength W x i := by
        have h : 0 ≤ groupLength W x i := by dsimp [groupLength]; positivity
        linarith
      have less := Erdos312CofactorWindow.cofactor_interval_count_cube (ws i) q Y₀ N
        (a i) (a i + groupLength W x i) qPos Y₀big NBig.le interval
        (fun t ht => ⟨(wsBound t ht).1, (wsBound t ht).2.1⟩) (fun t ht => (wsBound t ht).2.2)
      have qReal : (0 : ℝ) < q := by exact_mod_cast qPos
      have posY : 0 < Real.log (Y₀ : ℝ) := Real.log_pos YBig
      refine (Nat.cast_le.mpr count).trans (less.trans ?_)
      have w := div_le_div_of_nonneg_right width qReal.le
      rw [div_div, mul_comm (Real.sqrt (groupRatio i)) (q : ℝ)] at w
      rw [add_sub_cancel_left, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl w)
        (div_nonneg (mul_nonneg (by norm_num) xPos.le) posY.le)
    simpa only [groupRatio, Y₀, Nat.cast_pow, Nat.cast_ofNat] using
      weighted_cofactor_groups (activeIndices indices res j q)
        (fun i => ((fibre (res i) j q).card : ℝ)) xPos YBig WNonneg qPos cap countBound
  change ∑ i ∈ indices, groupRatio i * ((res i).card : ℝ) ≤ C * x
  rw [weighted_sum_eq_regrouped indices res groupRatio]
  calc
    _ ≤ ∑ j ∈ bs, ∑ q ∈ qs j,
        (3 * x / Real.log ((2 : ℝ) ^ j)) * (4 / (2 : ℝ) ^ j * ((q.minFac : ℝ) / q) +
          8 * W * Real.sqrt (x / (2 : ℝ) ^ j) * Erdos312CofactorWeights.weight q) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum (per_fibre j hj)
    _ ≤ _ := by
      simpa only [Finset.mul_sum, mul_add, Finset.sum_add_distrib] using
        majorant x xPos bs qs bBounds qBounds

end Erdos312Composite

end

section

namespace Erdos312Composite

open Finset Erdos312SmallPrimeMass Erdos312ResonanceBuckets

def hasGroupWindows (A : Multiset ℕ) (N B W : ℝ) : Prop :=
  ∀ i : ℕ, ∃ a : ℝ, ((groupedSupport A i).card : ℝ) ≤
    B * (max (Real.log N) (groupRatio i)⁻¹ + (resonantNumbers A N W a i).card)

theorem arithmetic_bound (B W : ℝ) (BPos : 0 < B) (WNonneg : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime) →
      (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
      (∀ n ∈ A, (n : ℝ) < δ⁻¹) → hasGroupWindows A δ⁻¹ B W →
      (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ C * Real.log δ⁻¹ := by
  classical
  obtain ⟨Cs, CsPos, smallMass⟩ := smallPrimePart_mass_le_const_mul_cutoff
  obtain ⟨Cr, CrPos, largeResonance⟩ := finite_large_resonance_bound W WNonneg
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + 2 * B) * Cs + 4 * B / Real.log 2 + B * Cr, by positivity, ?_⟩
  intro δ δPos δHalf A composite stable hlimit windows
  let N := δ⁻¹
  have NBig : 2 < N := by
    simpa [N] using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) δPos).2 δHalf
  let x := Real.log N
  have xBig : Real.log 2 ≤ x := Real.log_le_log (by norm_num) NBig.le
  have xPos := log2Pos.trans_le xBig
  let I := Finset.range ⌈x / Real.log 2⌉₊
  let w (n : ℕ) := (A.count n : ℝ) / n
  let large (n : ℕ) := x < (largestPrime n : ℝ)
  choose a interval using windows
  let S := ∑ i ∈ I, ∑ n ∈ (groupedSupport A i).filter (fun n => ¬ large n), w n
  let L := ∑ i ∈ I, ∑ n ∈ (groupedSupport A i).filter large, w n
  let T := ∑ i ∈ I, groupRatio i * ((largeResonantNumbers A N W (a i) i).card : ℝ)
  have small : S ≤ Cs * x := by
    have split := small_mass_grouped A δPos x composite hlimit stable
    have bound := smallMass x xPos.le A (fun n hn => (composite n hn).1) stable
    rw [split] at bound
    simpa only [S, large, not_lt, w, I] using bound
  have residual : T ≤ Cr * x := largeResonance N (by linarith) A composite stable I a
  have indices : (I.card : ℝ) ≤ 2 * (x / Real.log 2) := by
    have one_le : 1 ≤ x / Real.log 2 := (le_div_iff₀ log2Pos).2 (by simpa using xBig)
    have ceil_le := (Nat.ceil_lt_add_one (div_nonneg xPos.le log2Pos.le)).le
    simp only [I, Finset.card_range]
    linarith
  have bigGroup (i : ℕ) : ∑ n ∈ (groupedSupport A i).filter large, w n ≤
      2 * B + 2 * B * (∑ n ∈ (groupedSupport A i).filter (fun n => ¬ large n), w n) +
        B * groupRatio i * ((largeResonantNumbers A N W (a i) i).card : ℝ) := by
    have hα : 0 < groupRatio i := by dsimp [groupRatio]; positivity
    have sub : resonantNumbers A N W (a i) i ⊆ groupedSupport A i := Finset.filter_subset _ _
    have hinterval := interval i
    have weights (n : ℕ) (hn : n ∈ groupedSupport A i) :
        groupRatio i / 2 < w n ∧ w n ≤ groupRatio i := (Finset.mem_filter.mp hn).2
    have wlarge (n : ℕ) (hn : n ∈ groupedSupport A i) (h : large n) : w n ≤ x⁻¹ := by
      have hnA := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hn).1
      obtain ⟨hnTwo, hnComp⟩ := composite n hnA
      have hpPos : (0 : ℝ) < largestPrime n := xPos.trans h
      exact (composite_weight_le_inv_largest_prime hnA hnTwo hnComp stable).trans
        ((inv_lt_inv₀ hpPos xPos).2 h).le
    exact large_mass_of_group_estimate _ _ w large hα xPos BPos.le sub hinterval weights wlarge
  have big : L ≤ 2 * B * (I.card : ℝ) + 2 * B * S + B * T := by
    calc
      L ≤ ∑ i ∈ I, (2 * B + 2 * B * (∑ n ∈ (groupedSupport A i).filter (fun n => ¬ large n), w n) +
          B * groupRatio i * ((largeResonantNumbers A N W (a i) i).card : ℝ)) :=
        Finset.sum_le_sum fun i _ => bigGroup i
      _ = _ := by
        simp only [S, T, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
        ring
  have split : (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum = S + L := by
    rw [mass_as_grouped_sum A δPos (fun n hn => ⟨(composite n hn).1, hlimit n hn⟩) stable]
    change ∑ i ∈ I, ∑ n ∈ groupedSupport A i, w n = S + L
    dsimp [S, L]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [split]
  calc
    _ ≤ S + (2 * B * (I.card : ℝ) + 2 * B * S + B * T) := add_le_add le_rfl big
    _ = (1 + 2 * B) * S + 2 * B * (I.card : ℝ) + B * T := by ring
    _ ≤ (1 + 2 * B) * (Cs * x) + 2 * B * (2 * (x / Real.log 2)) + B * (Cr * x) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left small (by positivity))
        (mul_le_mul_of_nonneg_left indices (by positivity))) (mul_le_mul_of_nonneg_left residual BPos.le)
    _ = _ := by change _ = _ * x; ring

end Erdos312Composite

end

section

namespace Erdos312FourierGroupSetup

open Finset

/-- Truncating below `2ℓ` removes at most three times `ℓ` distinct denominators. -/
theorem truncate_card {E : Finset ℕ} {ℓ : ℝ} (ℓBig : 1 ≤ ℓ) :
    (E.card : ℝ) ≤ ((E.filter (fun n : ℕ => 2 * ℓ ≤ (n : ℝ))).card : ℝ) + 3 * ℓ := by
  classical
  have removed_subset : E.filter (fun n : ℕ => ¬ 2 * ℓ ≤ (n : ℝ)) ⊆ Finset.range ⌈2 * ℓ⌉₊ := by
    intro n hn
    have lt := lt_of_not_ge (Finset.mem_filter.mp hn).2
    have cast_lt := lt.trans_le (Nat.le_ceil (2 * ℓ))
    exact Finset.mem_range.mpr (by exact_mod_cast cast_lt)
  have removed_bound : ((E.filter (fun n : ℕ => ¬ 2 * ℓ ≤ (n : ℝ))).card : ℝ) ≤ 3 * ℓ := by
    have count_bound : (E.filter (fun n : ℕ => ¬ 2 * ℓ ≤ (n : ℝ))).card ≤ ⌈2 * ℓ⌉₊ := by
      simpa using Finset.card_le_card removed_subset
    have cast_bound : ((E.filter (fun n : ℕ => ¬ 2 * ℓ ≤ (n : ℝ))).card : ℝ) ≤ ⌈2 * ℓ⌉₊ := by
      exact_mod_cast count_bound
    have ceil_bound := (Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ by linarith)).le
    linarith
  have split : (((E.filter (fun n : ℕ => 2 * ℓ ≤ (n : ℝ))).card : ℝ) +
      ((E.filter (fun n : ℕ => ¬ 2 * ℓ ≤ (n : ℝ))).card : ℝ)) = E.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := E) (fun n : ℕ => 2 * ℓ ≤ (n : ℝ))
  linarith

theorem retained_size_and_resonance_bound (E : Finset ℕ) (H : ℝ → ℕ)
    (B L : ℝ) (BPos : 1 ≤ B) (scaleBig : 1 ≤ B * L)
    (failure : ∀ a : ℝ, 12 * B * (L + H a) < (E.card : ℝ)) :
    8 * (B * L) ≤ ((E.filter (fun n : ℕ => 2 * (B * L) ≤ (n : ℝ))).card : ℝ) ∧
      ∀ a : ℝ, (H a : ℝ) ≤ ((E.filter (fun n : ℕ => 2 * (B * L) ≤ (n : ℝ))).card : ℝ) / 2 := by
  classical
  have truncate := truncate_card (E := E) scaleBig
  have hzero : 0 ≤ 12 * B * (H 0 : ℝ) := by positivity
  constructor
  · have work := failure 0
    nlinarith
  · intro a
    have work := failure a
    have hweight : 2 * (H a : ℝ) ≤ 12 * B * (H a : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    nlinarith

end Erdos312FourierGroupSetup

end

section

namespace Erdos312GaussianError

open MeasureTheory Set

private theorem rpow_three (t : ℝ) : t ^ (3 : ℝ) = t ^ (3 : ℕ) := Real.rpow_natCast t 3

theorem cubic_gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => |t| ^ 3 * Real.exp (-b * t ^ 2)) := by
  have h0 : Integrable (fun t : ℝ => t ^ (3 : ℕ) * Real.exp (-b * t ^ 2)) := by
    simpa only [rpow_three] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := 3) (by norm_num))
  convert h0.norm using 1
  ext t
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

theorem integral_cubic_gaussian {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, |t| ^ 3 * Real.exp (-b * t ^ 2)) = (b ^ 2)⁻¹ := by
  let g (t : ℝ) := |t| ^ 3 * Real.exp (-b * t ^ 2)
  have half : (∫ t : ℝ in Ioi 0, g t) = (b ^ 2)⁻¹ / 2 := by
    have formula := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3)
      (by norm_num) (by norm_num) hb
    have gamma : Real.Gamma 2 = 1 := by simp
    have formula' : (∫ t : ℝ in Ioi 0, t ^ (3 : ℕ) * Real.exp (-b * t ^ (2 : ℕ))) =
        (b ^ 2)⁻¹ / 2 := by
      rw [show -(3 + 1 : ℝ) / 2 = -2 by norm_num,
        show (3 + 1 : ℝ) / 2 = 2 by norm_num, Real.rpow_neg hb.le, Real.rpow_two, gamma] at formula
      simpa only [rpow_three, Real.rpow_two, div_eq_mul_inv, mul_one, one_mul] using formula
    rw [← formula']
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [g, abs_of_pos (show 0 < t from ht)]
  have even : (∫ t : ℝ in Iic 0, g t) = ∫ t : ℝ in Ioi 0, g t := by
    calc
      _ = ∫ t : ℝ in Ioi 0, g (-t) := by rw [integral_comp_neg_Ioi, neg_zero]
      _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun t _ => by simp [g])
  change (∫ t : ℝ, g t) = _
  rw [← integral_add_compl (s := Ioi 0) (by simp) (cubic_gaussian_integrable hb), compl_Ioi, even, half]
  ring

theorem integral_low_frequency_envelope {ℓ v : ℝ} (ℓPos : 0 < ℓ)
    (varianceLower : (16 * ℓ)⁻¹ ≤ v) :
    (∫ t : ℝ, (2 * Real.exp 1 * v / ℓ) * (|t| ^ 3 * Real.exp (-(v / 4) * t ^ 2))) ≤
      512 * Real.exp 1 := by
  have ℓ16Pos : 0 < 16 * ℓ := by positivity
  have vPos : 0 < v := (inv_pos.mpr ℓ16Pos).trans_le varianceLower
  have inverse : v⁻¹ ≤ 16 * ℓ := by
    simpa using (inv_le_inv₀ vPos (inv_pos.mpr ℓ16Pos)).2 varianceLower
  have adjusted : v⁻¹ / ℓ ≤ 16 :=
    (div_le_iff₀ ℓPos).2 inverse
  rw [integral_const_mul, integral_cubic_gaussian (by positivity : 0 < v / 4)]
  calc
    _ = (32 * Real.exp 1) * (v⁻¹ / ℓ) := by field_simp [vPos.ne']; ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left adjusted (by positivity : 0 ≤ 32 * Real.exp 1)
      nlinarith

end Erdos312GaussianError

end

section

namespace Erdos312FourierTails

open MeasureTheory Set

noncomputable def inverseSquareTail (a : ℝ) (t : ℝ) : ℝ :=
  if a < |t| then (t ^ 2)⁻¹ else 0

theorem has_integral_inverseSquareTail {a : ℝ} (ha : 0 < a) :
    Integrable (inverseSquareTail a) ∧ (∫ t : ℝ, inverseSquareTail a t) = 2 / a := by
  let p := (Ioi a).indicator (fun t : ℝ => (t ^ 2)⁻¹)
  have split (t : ℝ) : inverseSquareTail a t = p t + p (-t) := by
    rcases le_total 0 t with h | h
    · have notNeg : ¬ a < -t := by linarith
      by_cases ht : a < t <;> simp [inverseSquareTail, p, abs_of_nonneg h, ht, notNeg]
    · have notPos : ¬ a < t := by linarith
      by_cases ht : a < -t <;> simp [inverseSquareTail, p, abs_of_nonpos h, ht, notPos]
  have posInt : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi a) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun _ measurableSet_Ioi
    intro t ht
    have htPos : 0 < t := ha.trans ht
    change t ^ (-2 : ℝ) = (t ^ 2)⁻¹
    rw [Real.rpow_neg htPos.le, Real.rpow_two]
  have intPos : Integrable p := posInt.integrable_indicator measurableSet_Ioi
  have negMeasure := Measure.measurePreserving_neg (volume : Measure ℝ)
  have intNeg : Integrable (fun t => p (-t)) := negMeasure.integrable_comp_of_integrable intPos
  have intValue : (∫ t, p t) = a⁻¹ := by
    change (∫ t : ℝ, (Ioi a).indicator (fun u : ℝ => (u ^ 2)⁻¹) t) = a⁻¹
    rw [integral_indicator measurableSet_Ioi]
    calc
      _ = ∫ t in Ioi a, t ^ (-2 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change (t ^ 2)⁻¹ = t ^ (-2 : ℝ)
        rw [Real.rpow_neg (ha.trans ht).le, Real.rpow_two]
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        ring
  have same : (∫ t : ℝ, p (-t)) = ∫ t : ℝ, p t :=
    negMeasure.integral_comp (Homeomorph.neg ℝ).measurableEmbedding p
  have funSplit : inverseSquareTail a = p + (fun t => p (-t)) := funext split
  rw [funSplit]
  refine ⟨intPos.add intNeg, ?_⟩
  change (∫ t : ℝ, p t + p (-t)) = 2 / a
  rw [integral_add intPos intNeg, same, intValue]
  ring

end Erdos312FourierTails

end

section

/- An integrable majorant for the three ranges in the Fourier comparison. -/

namespace Erdos312FourierError

open MeasureTheory Erdos312GaussianError Erdos312FourierTails

noncomputable def gaussian (v t : ℝ) : ℂ := (Real.exp (-(v * t ^ 2 / 2)) : ℝ)

noncomputable def envelope (ℓ v t : ℝ) : ℝ :=
  (2 * Real.exp 1 * v / ℓ) * (|t| ^ 3 * Real.exp (-(v / 4) * t ^ 2))

theorem frequency_error_bound (F ψ : ℝ → ℂ) {N ℓ v η : ℝ}
    (NBig : 1 ≤ N) (ℓBig : 1 ≤ ℓ) (ηPos : 0 < η) (vBound : (16 * ℓ)⁻¹ ≤ v)
    (FBound : ∀ u : ℝ, ‖F u‖ ≤ 16 / (1 + u ^ 2))
    (ψBound : ∀ t : ℝ, ‖ψ t‖ ≤ 1)
    (low : ∀ t : ℝ, |t| ≤ η * ℓ → ‖ψ t - gaussian v t‖ ≤ envelope ℓ v t)
    (middle : ∀ t : ℝ, η * ℓ < |t| → |t| ≤ N ^ 3 → ‖ψ t‖ ≤ (N ^ 2)⁻¹)
    (t : ℝ) : ‖F (t / N) * (ψ t - gaussian v t)‖ ≤
      16 * envelope ℓ v t + (16 + 512 * ℓ) * inverseSquareTail (η * ℓ) t +
        (16 * N ^ 2) * inverseSquareTail (N ^ 3) t := by
  have ℓPos : 0 < ℓ := zero_lt_one.trans_le ℓBig
  have NPos : 0 < N := zero_lt_one.trans_le NBig
  have vPos : 0 < v := (inv_pos.mpr (by positivity : 0 < 16 * ℓ)).trans_le vBound
  have vInverse : v⁻¹ ≤ 16 * ℓ := by
    simpa using (inv_le_inv₀ vPos (by positivity : 0 < (16 * ℓ)⁻¹)).2 vBound
  have b0 : ‖F (t / N)‖ ≤ 16 :=
    (FBound (t / N)).trans (div_le_self (by norm_num) (by nlinarith [sq_nonneg (t / N)]))
  have tailNonneg (a : ℝ) : 0 ≤ inverseSquareTail a t := by
    unfold inverseSquareTail
    split <;> positivity
  have envNonneg : 0 ≤ envelope ℓ v t := by dsimp [envelope]; positivity
  rw [Complex.norm_mul]
  by_cases ht : |t| ≤ η * ℓ
  · have lt := low t ht
    exact (mul_le_mul b0 lt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)).trans
      (by nlinarith [mul_nonneg (by positivity : 0 ≤ 16 + 512 * ℓ) (tailNonneg (η * ℓ)),
        mul_nonneg (by positivity : 0 ≤ 16 * N ^ 2) (tailNonneg (N ^ 3))])
  · have outside : η * ℓ < |t| := lt_of_not_ge ht
    have tNe : t ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at outside
      exact (not_lt_of_ge (by positivity : 0 ≤ η * ℓ)) outside
    have tSqPos : 0 < t ^ 2 := sq_pos_of_ne_zero tNe
    have tailIdent : inverseSquareTail (η * ℓ) t = (t ^ 2)⁻¹ := if_pos outside
    have boundB : ‖F (t / N)‖ ≤ 16 * N ^ 2 * (t ^ 2)⁻¹ := by
      calc
        _ ≤ 16 / (1 + (t / N) ^ 2) := FBound _
        _ ≤ 16 / (t / N) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num)
            (sq_pos_of_ne_zero (div_ne_zero tNe NPos.ne')) (by linarith)
        _ = _ := by field_simp
    have gaussianBound : ‖gaussian v t‖ ≤ 32 * ℓ * (t ^ 2)⁻¹ := by
      have nonzero : 0 < v * t ^ 2 / 2 := by positivity
      have hExp : v * t ^ 2 / 2 ≤ Real.exp (v * t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (v * t ^ 2 / 2)]
      rw [gaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg]
      calc
        _ ≤ (v * t ^ 2 / 2)⁻¹ := inv_anti₀ nonzero hExp
        _ = 2 * v⁻¹ * (t ^ 2)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith : 2 * v⁻¹ ≤ 32 * ℓ) (by positivity)
    have gaussianPart : ‖F (t / N)‖ * ‖gaussian v t‖ ≤ 512 * ℓ * (t ^ 2)⁻¹ := by
      calc
        _ ≤ 16 * (32 * ℓ * (t ^ 2)⁻¹) := mul_le_mul b0 gaussianBound (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    have start : ‖F (t / N)‖ * ‖ψ t - gaussian v t‖ ≤
        ‖F (t / N)‖ * ‖ψ t‖ + 512 * ℓ * (t ^ 2)⁻¹ := by
      exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans
        (by rw [mul_add]; exact add_le_add le_rfl gaussianPart)
    refine start.trans ?_
    rw [tailIdent]
    by_cases htN : |t| ≤ N ^ 3
    · have ψPart : ‖F (t / N)‖ * ‖ψ t‖ ≤ 16 * (t ^ 2)⁻¹ := by
        calc
          _ ≤ (16 * N ^ 2 * (t ^ 2)⁻¹) * (N ^ 2)⁻¹ :=
            mul_le_mul boundB (middle t outside htN) (norm_nonneg _) (by positivity)
          _ = _ := by field_simp
      rw [inverseSquareTail, if_neg (not_lt_of_ge htN), mul_zero, add_zero]
      calc
        _ ≤ 16 * (t ^ 2)⁻¹ + 512 * ℓ * (t ^ 2)⁻¹ := add_le_add ψPart le_rfl
        _ = (16 + 512 * ℓ) * (t ^ 2)⁻¹ := by ring
        _ ≤ _ := by linarith
    · have outsideN : N ^ 3 < |t| := lt_of_not_ge htN
      have ψPart : ‖F (t / N)‖ * ‖ψ t‖ ≤ 16 * N ^ 2 * (t ^ 2)⁻¹ := by
        simpa using mul_le_mul boundB (ψBound t) (norm_nonneg _) (by positivity : 0 ≤ 16 * N ^ 2 * (t ^ 2)⁻¹)
      rw [inverseSquareTail, if_pos outsideN]
      calc
        _ ≤ 16 * N ^ 2 * (t ^ 2)⁻¹ + 512 * ℓ * (t ^ 2)⁻¹ := add_le_add ψPart le_rfl
        _ ≤ _ := by nlinarith [inv_nonneg.mpr tSqPos.le]

theorem integral_frequency_error_bound (F ψ : ℝ → ℂ) {N ℓ v η : ℝ}
    (NBig : 1 ≤ N) (ℓBig : 1 ≤ ℓ) (ηPos : 0 < η) (vBound : (16 * ℓ)⁻¹ ≤ v)
    (FBound : ∀ u : ℝ, ‖F u‖ ≤ 16 / (1 + u ^ 2))
    (ψBound : ∀ t : ℝ, ‖ψ t‖ ≤ 1)
    (low : ∀ t : ℝ, |t| ≤ η * ℓ → ‖ψ t - gaussian v t‖ ≤ envelope ℓ v t)
    (middle : ∀ t : ℝ, η * ℓ < |t| → |t| ≤ N ^ 3 → ‖ψ t‖ ≤ (N ^ 2)⁻¹)
    (int : Integrable (fun t : ℝ => F (t / N) * (ψ t - gaussian v t))) :
    ‖∫ t : ℝ, F (t / N) * (ψ t - gaussian v t)‖ ≤
      8192 * Real.exp 1 + 1056 / η + 32 := by
  have ℓPos : 0 < ℓ := zero_lt_one.trans_le ℓBig
  have NPos : 0 < N := zero_lt_one.trans_le NBig
  have vPos : 0 < v := (inv_pos.mpr (by positivity : 0 < 16 * ℓ)).trans_le vBound
  have envInt : Integrable (envelope ℓ v) :=
    (cubic_gaussian_integrable (by positivity : 0 < v / 4)).const_mul _
  obtain ⟨midInt, midExact⟩ := has_integral_inverseSquareTail (mul_pos ηPos ℓPos)
  obtain ⟨farInt, farExact⟩ := has_integral_inverseSquareTail (pow_pos NPos 3)
  let M (t : ℝ) := 16 * envelope ℓ v t + (16 + 512 * ℓ) * inverseSquareTail (η * ℓ) t +
    (16 * N ^ 2) * inverseSquareTail (N ^ 3) t
  have Mint : Integrable M := (envInt.const_mul 16 |>.add (midInt.const_mul _)).add (farInt.const_mul _)
  have mid : (16 + 512 * ℓ) * (2 / (η * ℓ)) ≤ 1056 / η := by
    calc
      _ ≤ (528 * ℓ) * (2 / (η * ℓ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp; norm_num
  have far : (16 * N ^ 2) * (2 / N ^ 3) ≤ 32 := by
    calc
      _ = 32 / N := by field_simp; ring
      _ ≤ _ := div_le_self (by norm_num) NBig
  calc
    _ ≤ ∫ t : ℝ, ‖F (t / N) * (ψ t - gaussian v t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, M t := integral_mono int.norm Mint
      (frequency_error_bound F ψ NBig ℓBig ηPos vBound FBound ψBound low middle)
    _ = 16 * (∫ t, envelope ℓ v t) + (16 + 512 * ℓ) * (2 / (η * ℓ)) +
        (16 * N ^ 2) * (2 / N ^ 3) := by
      let lo (t : ℝ) := 16 * envelope ℓ v t
      let md (t : ℝ) := (16 + 512 * ℓ) * inverseSquareTail (η * ℓ) t
      let hi (t : ℝ) := (16 * N ^ 2) * inverseSquareTail (N ^ 3) t
      have ilo : Integrable lo := envInt.const_mul 16
      have imd : Integrable md := midInt.const_mul _
      have ihi : Integrable hi := farInt.const_mul _
      change (∫ t, (lo + md) t + hi t) = _
      rw [integral_add (ilo.add imd) ihi]
      change (∫ t, lo t + md t) + (∫ t, hi t) = _
      rw [integral_add ilo imd]
      simp only [lo, md, hi, integral_const_mul, midExact, farExact]
    _ ≤ _ := by
      have lowIntegral := integral_low_frequency_envelope ℓPos vBound
      have m := mul_le_mul_of_nonneg_left lowIntegral (by norm_num : (0 : ℝ) ≤ 16)
      dsimp [envelope]
      nlinarith

end Erdos312FourierError

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos312FourierBump

/-- The triangular test function in Korsky's Fourier argument. -/
noncomputable def bump (y : ℝ) : ℝ := max 0 (1 - |2 * y + 1|)

theorem continuous_bump : Continuous bump := by
  unfold bump
  fun_prop

theorem bump_nonneg (y : ℝ) : 0 ≤ bump y := le_max_left _ _

theorem bump_le_one (y : ℝ) : bump y ≤ 1 := by
  apply max_le (by norm_num)
  linarith only [abs_nonneg (2 * y + 1)]

theorem bump_pos_iff {y : ℝ} : 0 < bump y ↔ -1 < y ∧ y < 0 := by
  unfold bump
  rw [lt_max_iff]
  simp only [lt_self_iff_false, false_or, sub_pos, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

theorem bump_eq_zero_iff {y : ℝ} : bump y = 0 ↔ y ≤ -1 ∨ 0 ≤ y := by
  have h := not_congr (bump_pos_iff (y := y))
  simp only [not_and_or, not_lt] at h
  exact ⟨fun hz => h.mp hz.le, fun hz => le_antisymm (h.mpr hz) (bump_nonneg y)⟩

theorem bump_half_le {y : ℝ} (hlo : -(3 / 4 : ℝ) ≤ y) (hhi : y ≤ -(1 / 4 : ℝ)) :
    1 / 2 ≤ bump y := by
  have habs : |2 * y + 1| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  exact (by linarith only [habs] : 1 / 2 ≤ 1 - |2 * y + 1|).trans (le_max_right _ _)

theorem scaled_bump_pos_iff {N z : ℝ} (hN : 0 < N) :
    0 < bump (N * (z - 1)) ↔ 1 - N⁻¹ < z ∧ z < 1 := by
  rw [bump_pos_iff]
  constructor
  · intro h
    have hl := (div_lt_iff₀ hN).2 (show -1 < (z - 1) * N by simpa only [mul_comm] using h.1)
    have hu : z - 1 < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hN.le hn)) h.2
    rw [neg_div, one_div] at hl
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  · intro h
    have hl : -(1 : ℝ) / N < z - 1 := by rw [neg_div, one_div]; linarith only [h.1]
    exact ⟨by simpa only [mul_comm] using (div_lt_iff₀ hN).1 hl,
      mul_neg_of_pos_of_neg hN (sub_neg.mpr h.2)⟩

/-- Quantitative Gaussian mass on the middle half of the support of the bump. -/
theorem gaussian_bump_lower {N : ℝ} (hN : 0 < N) {v : ℝ≥0} (hv : v ≠ 0) :
    ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(1 / N) ^ 2 / (2 * (v : ℝ)))) / (4 * N) ≤
      ∫ z, bump (N * (z - 1)) ∂(gaussianReal 1 v) := by
  let lo : ℝ := 1 - (3 / 4 : ℝ) / N
  let hi : ℝ := 1 - (1 / 4 : ℝ) / N
  let d : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(1 / N) ^ 2 / (2 * (v : ℝ)))
  let f : ℝ → ℝ := fun z => gaussianPDFReal 1 v z * bump (N * (z - 1))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hf : Integrable f := by
    dsimp [f]
    refine (integrable_gaussianPDFReal 1 v).mul_bdd (c := 1) ?_ (ae_of_all _ ?_)
    · exact (continuous_bump.comp (by fun_prop)).aestronglyMeasurable
    · intro z
      rw [Real.norm_of_nonneg (bump_nonneg _)]
      exact bump_le_one _
  have hf₀ : 0 ≤ᵐ[volume] f := ae_of_all _ fun z =>
    mul_nonneg (gaussianPDFReal_nonneg 1 v z) (bump_nonneg _)
  have hwidth : hi - lo = 1 / (2 * N) := by dsimp [lo, hi]; field_simp [hN.ne']; ring
  have hends : lo ≤ hi := sub_nonneg.mp (hwidth.symm ▸ (by positivity : 0 ≤ 1 / (2 * N)))
  have hpoint (z : ℝ) (hz : z ∈ Set.Icc lo hi) : d / 2 ≤ f z := by
    have hzlo := hz.1
    have hzhi := hz.2
    dsimp [lo] at hzlo
    dsimp [hi] at hzhi
    have hz₀ : -(3 / 4 : ℝ) ≤ N * (z - 1) := by
      have h : -(3 / 4 : ℝ) / N ≤ z - 1 := by rw [neg_div]; linarith only [hzlo]
      simpa only [mul_comm] using (div_le_iff₀ hN).1 h
    have hz₁ : N * (z - 1) ≤ -(1 / 4 : ℝ) := by
      have h : z - 1 ≤ -(1 / 4 : ℝ) / N := by rw [neg_div]; linarith only [hzhi]
      simpa only [mul_comm] using (le_div_iff₀ hN).1 h
    have hsq : (z - 1) ^ 2 ≤ (1 / N) ^ 2 := by
      apply sq_le_sq'
      · have h := div_le_div_of_nonneg_right (by norm_num : (3 / 4 : ℝ) ≤ 1) hN.le
        linarith only [hzlo, h]
      · have h : 0 ≤ (1 / 4 : ℝ) / N := by positivity
        have h' : 0 ≤ (1 : ℝ) / N := by positivity
        linarith only [hzhi, h, h']
    have hpdf : d ≤ gaussianPDFReal 1 v z := by
      dsimp [d]
      rw [gaussianPDFReal]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
    calc
      d / 2 = d * (1 / 2) := by ring
      _ ≤ f z := mul_le_mul hpdf (bump_half_le hz₀ hz₁) (by norm_num) (gaussianPDFReal_nonneg 1 v z)
  rw [integral_gaussianReal_eq_integral_smul hv]
  change d / (4 * N) ≤ ∫ z, f z
  calc
    _ = ∫ _z in Set.Icc lo hi, d / 2 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hends, smul_eq_mul, hwidth]
      field_simp [hN.ne']
      ring
    _ ≤ ∫ z in Set.Icc lo hi, f z :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hf.integrableOn measurableSet_Icc hpoint
    _ ≤ _ := setIntegral_le_integral hf hf₀

theorem gaussian_bump_lower_of_variance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ell N : ℝ) (v : ℝ≥0), 1 ≤ ell → 2 * ell < N →
      a / ell ≤ (v : ℝ) → (v : ℝ) ≤ b / ell →
      c * Real.sqrt ell / N ≤ ∫ z, bump (N * (z - 1)) ∂(gaussianReal 1 v) := by
  let c : ℝ := ((Real.sqrt (2 * Real.pi * b))⁻¹ * Real.exp (-1 / (2 * a))) / 4
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro ell N v hell hcut hvar₁ hvar₂
  have hell₀ : 0 < ell := by linarith only [hell]
  have hN : 0 < N := by linarith only [hell, hcut]
  have hv₀ : (0 : ℝ) < v := (div_pos ha hell₀).trans_le hvar₁
  have hv : v ≠ 0 := by
    intro heq
    simp [heq] at hv₀
  have hEllN : ell ≤ N ^ 2 := by
    have hz : 0 ≤ N - 1 := by linarith only [hell, hcut]
    nlinarith only [mul_nonneg hN.le hz, hell, hcut]
  have hsq : (1 / N) ^ 2 ≤ 1 / ell := by
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_left (by norm_num) hell₀ hEllN
  have hratio : (1 / N) ^ 2 / (2 * (v : ℝ)) ≤ 1 / (2 * a) := by
    calc
      _ ≤ (1 / ell) / (2 * (v : ℝ)) := div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ (1 / ell) / (2 * (a / ell)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hvar₁])
      _ = _ := by field_simp [ha.ne', hell₀.ne']
  have hexp : Real.exp (-1 / (2 * a)) ≤ Real.exp (-(1 / N) ^ 2 / (2 * (v : ℝ))) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg hratio
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ Real.sqrt ((2 * Real.pi * b) / ell) := by
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hvar₂ (by positivity)
  have hn : Real.sqrt ell / Real.sqrt (2 * Real.pi * b) ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    simpa only [Real.sqrt_div (show 0 ≤ 2 * Real.pi * b by positivity), inv_div] using
      inv_anti₀ (show 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) by positivity) hsqrt
  calc
    _ = (Real.sqrt ell / Real.sqrt (2 * Real.pi * b) * Real.exp (-1 / (2 * a))) / (4 * N) := by
      dsimp [c]
      ring
    _ ≤ ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(1 / N) ^ 2 / (2 * (v : ℝ)))) / (4 * N) :=
      div_le_div_of_nonneg_right (mul_le_mul hn hexp (Real.exp_nonneg _) (by positivity)) (by positivity)
    _ ≤ _ := gaussian_bump_lower hN hv

theorem bump_left {y : ℝ} (h₁ : -1 ≤ y) (h₂ : y ≤ -(1 / 2 : ℝ)) :
    bump y = 2 * y + 2 := by
  unfold bump
  rw [abs_of_nonpos (by linarith only [h₂] : 2 * y + 1 ≤ 0), max_eq_right (by linarith only [h₁])]
  ring

theorem bump_right {y : ℝ} (h₁ : -(1 / 2 : ℝ) ≤ y) (h₂ : y ≤ 0) :
    bump y = -2 * y := by
  unfold bump
  rw [abs_of_nonneg (by linarith only [h₁] : 0 ≤ 2 * y + 1), max_eq_right (by linarith only [h₂])]
  ring

private theorem integral_affine_cexp (l r : ℝ) (c A B : ℂ) (hc : c ≠ 0) :
    (∫ y in l..r, (A * (y : ℂ) + B) * Complex.exp (c * y)) =
    ((A * r + B) / c - A / c ^ 2) * Complex.exp (c * r) -
      ((A * l + B) / c - A / c ^ 2) * Complex.exp (c * l) := by
  have hderiv (x : ℝ) : HasDerivAt
      (fun y : ℝ => ((A * (y : ℂ) + B) / c - A / c ^ 2) * Complex.exp (c * y))
      ((A * (x : ℂ) + B) * Complex.exp (c * x)) x := by
    have hlin (k d : ℂ) : HasDerivAt (fun y : ℝ => k * (y : ℂ) + d) k x := by
      simpa only [mul_one, id_eq] using! (((hasDerivAt_id (x : ℂ)).const_mul k).add_const d).comp_ofReal
    have harg : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
      simpa only [add_zero] using hlin c 0
    have he : HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (Complex.exp (c * x) * c) x :=
      (Complex.hasDerivAt_exp (c * x)).comp x harg
    have hf := ((hlin A B).div_const c).sub_const (A / c ^ 2)
    convert hf.mul he using 1
    all_goals first | rfl | (field_simp [hc]; ring)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
  exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem bump_integral_eq_interval (c : ℂ) :
    (∫ y : ℝ, (bump y : ℂ) * Complex.exp (c * y)) =
      ∫ y in (-1 : ℝ)..0, (bump y : ℂ) * Complex.exp (c * y) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro y hy
  have hb : 0 < bump y := by
    refine lt_of_le_of_ne (bump_nonneg y) fun heq => ?_
    exact hy (by simp [← heq])
  exact ⟨(bump_pos_iff.mp hb).1, (bump_pos_iff.mp hb).2.le⟩

/-- Exact transform in exponential form, with the Fourier frequency as an imaginary parameter. -/
theorem bump_integral_eq_exponential {c : ℂ} (hc : c ≠ 0) :
    (∫ y : ℝ, (bump y : ℂ) * Complex.exp (c * y)) =
      (2 / c ^ 2) * (1 + Complex.exp (-c) - 2 * Complex.exp (-c / 2)) := by
  let f := fun y : ℝ => (bump y : ℂ) * Complex.exp (c * y)
  have hcont : Continuous f := by
    dsimp [f]
    exact (Complex.continuous_ofReal.comp continuous_bump).mul (by fun_prop)
  have hL : (∫ y in (-1 : ℝ)..-(1 / 2 : ℝ), f y) =
      ∫ y in (-1 : ℝ)..-(1 / 2 : ℝ), (2 * (y : ℂ) + 2) * Complex.exp (c * y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    simp only [f, bump_left hy.1 hy.2, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hR : (∫ y in -(1 / 2 : ℝ)..0, f y) =
      ∫ y in -(1 / 2 : ℝ)..0, (-2 * (y : ℂ) + 0) * Complex.exp (c * y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    simp only [f, bump_right hy.1 hy.2, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, add_zero]
  rw [bump_integral_eq_interval]
  change (∫ y in (-1 : ℝ)..0, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) (-(1 / 2))) (hcont.intervalIntegrable (-(1 / 2)) 0), hL, hR]
  rw [integral_affine_cexp _ _ c 2 2 hc, integral_affine_cexp _ _ c (-2) 0 hc]
  have hmid : c * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = -c / 2 := by push_cast; ring
  rw [hmid]
  norm_num
  field_simp [hc]
  ring

noncomputable def bumpFourier (u : ℝ) : ℂ :=
  ∫ y : ℝ, (bump y : ℂ) * Complex.exp (-(u : ℂ) * Complex.I * y)

private theorem norm_exp_frequency (u y : ℝ) : ‖Complex.exp (-(u : ℂ) * Complex.I * y)‖ = 1 := by
  rw [show -(u : ℂ) * Complex.I * y = ((-u * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_bumpFourier_le_one (u : ℝ) : ‖bumpFourier u‖ ≤ 1 := by
  rw [bumpFourier, bump_integral_eq_interval]
  have h : ‖∫ y in (-1 : ℝ)..0, (bump y : ℂ) * Complex.exp (-(u : ℂ) * Complex.I * y)‖ ≤
      1 * |(0 : ℝ) - (-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y _
    rw [norm_mul, norm_exp_frequency, mul_one, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg y)]
    exact bump_le_one y
  simpa only [sub_neg_eq_add, zero_add, abs_one, mul_one] using h

theorem norm_bumpFourier_le_inv_sq {u : ℝ} (hu : u ≠ 0) : ‖bumpFourier u‖ ≤ 8 / u ^ 2 := by
  let c : ℂ := -(u : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu)) Complex.I_ne_zero
  have hn (y : ℝ) : ‖Complex.exp (c * y)‖ = 1 := norm_exp_frequency u y
  have h₁ : ‖Complex.exp (-c)‖ = 1 := by simpa using hn (-1)
  have h₂ : ‖Complex.exp (-c / 2)‖ = 1 := by
    rw [show -c / 2 = c * ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact hn (-(1 / 2))
  have hnum : ‖1 + Complex.exp (-c) - 2 * Complex.exp (-c / 2)‖ ≤ 4 := by
    calc
      _ ≤ ‖1 + Complex.exp (-c)‖ + ‖2 * Complex.exp (-c / 2)‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖Complex.exp (-c)‖) + ‖2 * Complex.exp (-c / 2)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [h₁, norm_mul, h₂]; norm_num
  have hnorm : ‖c‖ = |u| := by simp [c, Real.norm_eq_abs]
  change ‖∫ y : ℝ, (bump y : ℂ) * Complex.exp (c * y)‖ ≤ _
  rw [bump_integral_eq_exponential hc, norm_mul, norm_div, norm_pow, hnorm, sq_abs]
  calc
    _ ≤ (‖(2 : ℂ)‖ / u ^ 2) * 4 := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by norm_num; ring

theorem norm_bumpFourier_le (u : ℝ) : ‖bumpFourier u‖ ≤ 16 / (1 + u ^ 2) := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  by_cases hsq : u ^ 2 ≤ 1
  · apply (norm_bumpFourier_le_one u).trans
    rw [le_div_iff₀ hpos]
    linarith only [hsq]
  · have hsq' : 1 < u ^ 2 := lt_of_not_ge hsq
    have hu : u ≠ 0 := by intro heq; norm_num [heq] at hsq'
    apply (norm_bumpFourier_le_inv_sq hu).trans
    apply (div_le_div_iff₀ (by positivity : 0 < u ^ 2) hpos).mpr
    linarith only [hsq']

theorem integrable_bumpFourier : Integrable bumpFourier := by
  have hm : AEStronglyMeasurable bumpFourier volume := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        (bump p.2 : ℂ) * Complex.exp (-(p.1 : ℂ) * Complex.I * p.2)) :=
      (Complex.continuous_ofReal.comp (continuous_bump.comp continuous_snd)).mul (by fun_prop)
    exact hcont.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply (integrable_inv_one_add_sq.const_mul 16).mono hm
  exact ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [div_eq_mul_inv] using norm_bumpFourier_le u

end Erdos312FourierBump

end

section

open MeasureTheory ProbabilityTheory
open scoped FourierTransform NNReal

namespace Erdos312FourierBump

private theorem integrable_complex_bump : Integrable (fun y : ℝ => (bump y : ℂ)) := by
  have hc : Continuous (fun y : ℝ => (bump y : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_bump
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 0))
  intro y hy
  have hp : 0 < bump y := lt_of_le_of_ne (bump_nonneg y) fun h => hy (by simp [← h])
  exact ⟨(bump_pos_iff.mp hp).1.le, (bump_pos_iff.mp hp).2.le⟩

private theorem fourier_normalized_eq (w : ℝ) :
    𝓕 (fun y : ℝ => (bump y : ℂ)) w = bumpFourier (2 * Real.pi * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, bumpFourier]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have he : (↑(-2 * Real.pi * y * w) : ℂ) * Complex.I =
      -(↑(2 * Real.pi * w) : ℂ) * Complex.I * y := by push_cast; ring
  dsimp only
  rw [smul_eq_mul, he, mul_comm (Complex.exp _) (bump y : ℂ)]

theorem bumpFourier_inversion (z : ℝ) :
    (bump z : ℂ) = (2 * Real.pi)⁻¹ • ∫ u : ℝ, bumpFourier u * Complex.exp ((u : ℂ) * Complex.I * z) := by
  let k : ℝ := 2 * Real.pi
  let g : ℝ → ℂ := fun u => bumpFourier u * Complex.exp ((u : ℂ) * Complex.I * z)
  have hk : 0 < k := by dsimp [k]; positivity
  have hcont : Continuous (fun y : ℝ => (bump y : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_bump
  have hInt : Integrable (𝓕 (fun y : ℝ => (bump y : ℂ))) := by
    rw [show 𝓕 (fun y : ℝ => (bump y : ℂ)) = fun t => bumpFourier (2 * Real.pi * t) from
      funext fourier_normalized_eq]
    exact integrable_bumpFourier.comp_mul_left' hk.ne'
  have hinv : 𝓕⁻ (𝓕 (fun y : ℝ => (bump y : ℂ))) z = (bump z : ℂ) :=
    congrFun (hcont.fourierInv_fourier_eq integrable_complex_bump hInt) z
  rw [← hinv, Real.fourierInv_eq']
  change _ = k⁻¹ • ∫ u : ℝ, g u
  rw [← abs_of_pos (inv_pos.mpr hk), ← Measure.integral_comp_mul_left g k]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [fourier_normalized_eq, Real.inner_apply, smul_eq_mul]
  dsimp [g, k]
  have he : (↑(2 * Real.pi * (t * z)) : ℂ) * Complex.I =
      (↑(2 * Real.pi * t) : ℂ) * Complex.I * z := by push_cast; ring
  rw [he, mul_comm (Complex.exp _) (bumpFourier _)]

noncomputable def centeredPhase (t z : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I * ((z - 1 : ℝ) : ℂ))

theorem continuous_centeredPhase : Continuous (fun p : ℝ × ℝ => centeredPhase p.1 p.2) := by
  unfold centeredPhase
  fun_prop

theorem norm_centeredPhase (t z : ℝ) : ‖centeredPhase t z‖ = 1 := by
  unfold centeredPhase
  rw [show (t : ℂ) * Complex.I * ((z - 1 : ℝ) : ℂ) = (↑(t * (z - 1)) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def centeredChar (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ z, centeredPhase t z ∂μ

theorem norm_centeredChar_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖centeredChar μ t‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm (μ := μ) _).trans ?_
  simp [norm_centeredPhase]

theorem centeredChar_eq_charFun (μ : Measure ℝ) (t : ℝ) :
    centeredChar μ t = Complex.exp (-(t : ℂ) * Complex.I) * charFun μ t := by
  rw [centeredChar, charFun_apply_real, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [centeredPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem centeredChar_gaussianReal_one (v : ℝ≥0) (t : ℝ) :
    centeredChar (gaussianReal 1 v) t = (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) := by
  rw [centeredChar_eq_charFun, charFun_gaussianReal, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem scaled_bumpFourier_inversion {N : ℝ} (hN : 0 < N) (z : ℝ) :
    (bump (N * (z - 1)) : ℂ) =
      (2 * Real.pi * N)⁻¹ • ∫ t : ℝ, bumpFourier (t / N) * centeredPhase t z := by
  let k : ℝ := 2 * Real.pi
  let g : ℝ → ℂ := fun u => bumpFourier u * Complex.exp ((u : ℂ) * Complex.I * ↑(N * (z - 1)))
  have hk : 0 < k := by dsimp [k]; positivity
  calc
    _ = k⁻¹ • ∫ u : ℝ, g u := bumpFourier_inversion _
    _ = (k * N)⁻¹ • (|N| • ∫ u : ℝ, g u) := by
      rw [abs_of_pos hN, smul_smul]
      congr 1
      field_simp [hN.ne', hk.ne']
    _ = (k * N)⁻¹ • ∫ t : ℝ, g (N⁻¹ * t) := by rw [Measure.integral_comp_inv_mul_left]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      have ht : N⁻¹ * t = t / N := by rw [div_eq_mul_inv, mul_comm]
      dsimp [g, centeredPhase]
      rw [ht]
      have he : (↑(t / N) : ℂ) * Complex.I * (↑(N * (z - 1)) : ℂ) =
          (t : ℂ) * Complex.I * ((z - 1 : ℝ) : ℂ) := by
        push_cast
        have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
        field_simp [hNc]
      rw [he]

private theorem integrable_centered_kernel {N : ℝ} (hN : 0 < N) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ => bumpFourier (p.1 / N) * centeredPhase p.1 p.2) (volume.prod μ) := by
  have hscaled : Integrable (fun t : ℝ => bumpFourier (t / N)) := by
    simpa only [div_eq_mul_inv, mul_comm] using integrable_bumpFourier.comp_mul_left' (inv_ne_zero hN.ne')
  exact (hscaled.comp_fst μ).mul_bdd (c := 1) continuous_centeredPhase.aestronglyMeasurable
    (ae_of_all _ fun p => (norm_centeredPhase p.1 p.2).le)

theorem integrable_fourier_expectation_integrand {N : ℝ} (hN : 0 < N) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t : ℝ => bumpFourier (t / N) * centeredChar μ t) := by
  refine (integrable_centered_kernel hN μ).integral_prod_left.congr ?_
  exact ae_of_all _ fun t => integral_const_mul (bumpFourier (t / N)) (centeredPhase t)

theorem bumpFourier_expectation {N : ℝ} (hN : 0 < N) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ z : ℝ, (bump (N * (z - 1)) : ℂ) ∂μ) =
      (2 * Real.pi * N)⁻¹ • ∫ t : ℝ, bumpFourier (t / N) * centeredChar μ t := by
  let f : ℝ → ℝ → ℂ := fun t z => bumpFourier (t / N) * centeredPhase t z
  have hf : Integrable (Function.uncurry f) (volume.prod μ) := integrable_centered_kernel hN μ
  calc
    _ = ∫ z, (2 * Real.pi * N)⁻¹ • (∫ t, f t z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => scaled_bumpFourier_inversion hN z)
    _ = (2 * Real.pi * N)⁻¹ • ∫ z, (∫ t, f t z) ∂μ := integral_smul _ _
    _ = (2 * Real.pi * N)⁻¹ • ∫ t, ∫ z, f t z ∂μ := by rw [integral_integral_swap hf]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun t => integral_const_mul (bumpFourier (t / N)) (centeredPhase t)

theorem ofReal_bumpFourier_expectation {N : ℝ} (hN : 0 < N) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Complex.ofReal (∫ z : ℝ, bump (N * (z - 1)) ∂μ) =
      (2 * Real.pi * N)⁻¹ • ∫ t : ℝ, bumpFourier (t / N) * centeredChar μ t := by
  rw [← integral_complex_ofReal]
  exact bumpFourier_expectation hN μ

theorem bump_expectation_zero_of_no_window {N : ℝ} (hN : 0 < N) (μ : Measure ℝ)
    (h : ∀ᵐ z ∂μ, ¬ (1 - N⁻¹ < z ∧ z < 1)) : ∫ z, bump (N * (z - 1)) ∂μ = 0 := by
  calc
    _ = ∫ _z : ℝ, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with z hz
      have hz' := not_lt.mp (fun hp => hz ((scaled_bump_pos_iff hN).mp hp))
      exact le_antisymm hz' (bump_nonneg _)
    _ = _ := by simp

end Erdos312FourierBump

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos312FourierBump

/-- An unnormalized frequency error becomes an expectation error after inversion. -/
theorem abs_bump_expectation_sub_gaussian_le {N E : ℝ} (hN : 0 < N)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (v : ℝ≥0)
    (herror : ‖∫ t : ℝ, bumpFourier (t / N) *
      (centeredChar μ t - (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ))‖ ≤ E) :
    |(∫ z : ℝ, bump (N * (z - 1)) ∂μ) - (∫ z : ℝ, bump (N * (z - 1)) ∂(gaussianReal 1 v))| ≤
      E / (2 * Real.pi * N) := by
  let γ := gaussianReal 1 v
  let f : Measure ℝ → ℝ → ℂ := fun ν t => bumpFourier (t / N) * centeredChar ν t
  let A : ℝ := ∫ z : ℝ, bump (N * (z - 1)) ∂μ
  let B : ℝ := ∫ z : ℝ, bump (N * (z - 1)) ∂γ
  let H : ℂ := ∫ t : ℝ, bumpFourier (t / N) *
    (centeredChar μ t - (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ))
  let k : ℝ := 2 * Real.pi * N
  have hk : 0 < k := by dsimp [k]; positivity
  change ‖H‖ ≤ E at herror
  change |A - B| ≤ E / k
  have hfreq : (∫ t, f μ t) - (∫ t, f γ t) = H := by
    rw [← integral_sub (integrable_fourier_expectation_integrand hN μ)
      (integrable_fourier_expectation_integrand hN γ)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [γ, centeredChar_gaussianReal_one, mul_sub]
  have hA : Complex.ofReal A = k⁻¹ • ∫ t, f μ t := ofReal_bumpFourier_expectation hN μ
  have hB : Complex.ofReal B = k⁻¹ • ∫ t, f γ t := ofReal_bumpFourier_expectation hN γ
  have hdiff : Complex.ofReal (A - B) = k⁻¹ • H := by
    rw [Complex.ofReal_sub, hA, hB, ← smul_sub, hfreq]
  calc
    |A - B| = ‖Complex.ofReal (A - B)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = k⁻¹ * ‖H‖ := by rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    _ ≤ E / k := by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left herror (inv_nonneg.mpr hk.le)

/-- Uniform Gaussian variance and bounded frequency error imply positive bump mass for large scales. -/
theorem positive_bump_expectation_of_gaussian_error {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (E : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (ell N : ℝ), L₀ ≤ ell → 2 * ell < N →
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (v : ℝ≥0), a / ell ≤ (v : ℝ) → (v : ℝ) ≤ b / ell →
      ‖∫ t : ℝ, bumpFourier (t / N) *
        (centeredChar μ t - (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ))‖ ≤ E →
      0 < ∫ z : ℝ, bump (N * (z - 1)) ∂μ := by
  obtain ⟨c, hc, hgaussian⟩ := gaussian_bump_lower_of_variance ha hb
  let k : ℝ := 2 * Real.pi
  let T : ℝ := (|E| + 1) / (k * c)
  have hk : 0 < k := by dsimp [k]; positivity
  have hT : 1 ≤ T ^ 2 + 1 := by linarith only [sq_nonneg T]
  refine ⟨T ^ 2 + 1, hT, ?_⟩
  intro ell N hell hcut μ _ v hvar₁ hvar₂ herror
  have hell₁ : 1 ≤ ell := hT.trans hell
  have hN : 0 < N := by linarith only [hell₁, hcut]
  have hroot : T < Real.sqrt ell := Real.lt_sqrt_of_sq_lt (by linarith only [hell])
  have hlarge : |E| + 1 < Real.sqrt ell * (k * c) := (div_lt_iff₀ (by positivity)).mp hroot
  have hmain : E / (k * N) < c * Real.sqrt ell / N := by
    rw [← div_div]
    apply (div_lt_div_iff_of_pos_right hN).mpr
    apply (div_lt_iff₀ hk).mpr
    have hnormal : Real.sqrt ell * (k * c) = c * Real.sqrt ell * k := by ring
    rw [← hnormal]
    linarith only [le_abs_self E, hlarge]
  have hGauss := hgaussian ell N v hell₁ hcut hvar₁ hvar₂
  have hErr := abs_bump_expectation_sub_gaussian_le hN μ v herror
  change |(∫ z : ℝ, bump (N * (z - 1)) ∂μ) - (∫ z : ℝ, bump (N * (z - 1)) ∂(gaussianReal 1 v))| ≤
    E / (k * N) at hErr
  linarith only [hmain, hGauss, (abs_le.mp hErr).1]

end Erdos312FourierBump

end

section

/- Single-factor Fourier bounds for Korsky's inequality (5.6). -/

namespace Erdos312FourierFactor

open scoped BigOperators

theorem bernoulli_norm_sq_le (z : ℂ) (θ : ℝ) (hz : ‖z‖ ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    ‖1 - (θ : ℂ) + (θ : ℂ) * z‖ ^ 2 ≤ 1 - θ * (1 - z.re) := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hdiff : 0 ≤ 1 - z.re := by linarith [Complex.re_le_norm z]
  have hprod : 0 ≤ θ * (1 - 2 * θ) * (1 - z.re) :=
    mul_nonneg (mul_nonneg hθ₀ (by linarith)) hdiff
  calc
    ‖1 - (θ : ℂ) + (θ : ℂ) * z‖ ^ 2 =
        (1 - θ) ^ 2 + θ ^ 2 * ‖z‖ ^ 2 + 2 * θ * (1 - θ) * z.re := by
      rw [Complex.sq_norm (1 - (θ : ℂ) + (θ : ℂ) * z), Complex.sq_norm z,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.one_im,
        Complex.mul_im, zero_mul, sub_zero, add_zero]
      ring
    _ ≤ (1 - θ) ^ 2 + θ ^ 2 * 1 + 2 * θ * (1 - θ) * z.re := by
      gcongr
    _ ≤ 1 - θ * (1 - z.re) := by nlinarith only [hprod]

theorem bernoulli_norm_le_exp (z : ℂ) (θ : ℝ) (hz : ‖z‖ ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    ‖1 - (θ : ℂ) + (θ : ℂ) * z‖ ≤ Real.exp (-θ * (1 - z.re) / 2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  calc
    ‖1 - (θ : ℂ) + (θ : ℂ) * z‖ ^ 2 ≤ 1 - θ * (1 - z.re) :=
      bernoulli_norm_sq_le z θ hz hθ₀ hθ₁
    _ ≤ Real.exp (-θ * (1 - z.re)) := by
      simpa only [neg_mul, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-θ * (1 - z.re))
    _ = Real.exp (-θ * (1 - z.re) / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- The average of the phases at indices zero through `r`. -/
noncomputable def phaseAverage (r : ℕ) (d : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (r + 1), unitPhase ((j : ℝ) * d)) / (((r + 1 : ℕ) : ℝ) : ℂ)

theorem phaseAverage_norm_le_one (r : ℕ) (d : ℝ) : ‖phaseAverage r d‖ ≤ 1 := by
  have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [phaseAverage, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  calc
    ‖∑ j ∈ Finset.range (r + 1), unitPhase ((j : ℝ) * d)‖ ≤
        ∑ j ∈ Finset.range (r + 1), ‖unitPhase ((j : ℝ) * d)‖ := norm_sum_le _ _
    _ = 1 * ((r + 1 : ℕ) : ℝ) := by
      simp only [unitPhase, Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, one_mul]

theorem phaseAverage_re (r : ℕ) (d : ℝ) :
    (phaseAverage r d).re = (∑ j ∈ Finset.range (r + 1), Real.cos ((j : ℝ) * d)) /
      ((r + 1 : ℕ) : ℝ) := by
  simp only [phaseAverage, Complex.div_ofReal_re, Complex.re_sum, unitPhase,
    Complex.exp_ofReal_mul_I_re]

theorem one_sub_phaseAverage_re (r : ℕ) (d : ℝ) :
    1 - (phaseAverage r d).re = (∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * d))) /
      ((r + 1 : ℕ) : ℝ) := by
  have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [phaseAverage_re, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [sub_div, div_self hne]

theorem bernoulli_phaseAverage_norm_le_exp (r : ℕ) (d θ : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    ‖1 - (θ : ℂ) + (θ : ℂ) * phaseAverage r d‖ ≤
      Real.exp (-θ * ((∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * d))) /
        ((r + 1 : ℕ) : ℝ)) / 2) := by
  simpa only [one_sub_phaseAverage_re] using
    bernoulli_norm_le_exp (phaseAverage r d) θ (phaseAverage_norm_le_one r d) hθ₀ hθ₁

theorem phaseAverage_re_of_abs_sub_int_mul_two_pi (r : ℕ) (s : ℝ) (k : ℤ) :
    (phaseAverage r s).re = (phaseAverage r |s - (k : ℝ) * (2 * Real.pi)|).re := by
  rw [phaseAverage_re, phaseAverage_re]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have habs : (j : ℝ) * |s - (k : ℝ) * (2 * Real.pi)| =
      |(j : ℝ) * (s - (k : ℝ) * (2 * Real.pi))| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ))]
  rw [habs, Real.cos_abs]
  have hshift : (j : ℝ) * (s - (k : ℝ) * (2 * Real.pi)) =
      (j : ℝ) * s - (((j : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hshift, Real.cos_sub_int_mul_two_pi]

theorem cos_gap_lower (d : ℝ) (hd₀ : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    2 * d ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos d := by
  have hsin := Real.mul_le_sin (x := d / 2) (by linarith) (by linarith)
  have hnonneg : 0 ≤ 2 / Real.pi * (d / 2) := by positivity
  have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans hsin)).mpr hsin
  have hcos := Real.cos_two_mul_eq_one_sub (x := d / 2)
  rw [show 2 * (d / 2) = d by ring] at hcos
  calc
    2 * d ^ 2 / Real.pi ^ 2 = 2 * (2 / Real.pi * (d / 2)) ^ 2 := by ring
    _ ≤ 2 * Real.sin (d / 2) ^ 2 := by linarith only [hsq]
    _ = 1 - Real.cos d := by linarith only [hcos]

private theorem sum_squares_lower (q : ℕ) :
    ((q : ℝ) ^ 3) / 3 ≤ ∑ j ∈ Finset.range (q + 1), (j : ℝ) ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      nlinarith only [ih, show (0 : ℝ) ≤ q by positivity]

theorem phaseAverage_gap_small (r : ℕ) (d : ℝ) (hr : 1 ≤ r) (hd₀ : 0 ≤ d) (hdπ : d ≤ Real.pi)
    (hrd : (r : ℝ) * d ≤ 2 * Real.pi) :
    (r : ℝ) ^ 2 * d ^ 2 / (81 * Real.pi ^ 2) ≤ 1 - (phaseAverage r d).re := by
  rw [one_sub_phaseAverage_re]
  by_cases hrone : r = 1
  · subst r
    norm_num [Finset.sum_range_succ]
    have hbase := cos_gap_lower d hd₀ hdπ
    have hnonneg : 0 ≤ d ^ 2 / Real.pi ^ 2 := by positivity
    calc
      d ^ 2 / (81 * Real.pi ^ 2) = (d ^ 2 / Real.pi ^ 2) / 81 := by ring
      _ ≤ d ^ 2 / Real.pi ^ 2 := by linarith only [hnonneg]
      _ ≤ (1 - Real.cos d) / 2 := by
        rw [mul_div_assoc] at hbase
        linarith only [hbase]
      _ = (2 - (1 + Real.cos d)) / 2 := by ring
  let q := r / 2
  have hqUpper : 2 * q ≤ r := by dsimp [q]; omega
  have hqLower : r ≤ 3 * q := by dsimp [q]; omega
  have hqUpperReal : 2 * (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqUpper
  have hqLowerReal : (r : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hqLower
  have hqPow : ((r : ℝ) / 3) ^ 3 ≤ (q : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hrPos : 0 < ((r + 1 : ℕ) : ℝ) := by positivity
  have hrTwo : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (show r + 1 ≤ 2 * r by omega)
  have hsum : (2 * d ^ 2 / Real.pi ^ 2) * ((q : ℝ) ^ 3 / 3) ≤
      ∑ j ∈ Finset.range (r + 1), (1 - Real.cos ((j : ℝ) * d)) := by
    calc
      _ ≤ (2 * d ^ 2 / Real.pi ^ 2) * (∑ j ∈ Finset.range (q + 1), (j : ℝ) ^ 2) := by
        gcongr
        exact sum_squares_lower q
      _ = ∑ j ∈ Finset.range (q + 1), (2 * d ^ 2 / Real.pi ^ 2) * (j : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (q + 1), (1 - Real.cos ((j : ℝ) * d)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjq : (j : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (show j ≤ q by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)
        have hjAngle : (j : ℝ) * d ≤ Real.pi := calc
          _ ≤ ((r : ℝ) / 2) * d := mul_le_mul_of_nonneg_right (by linarith) hd₀
          _ ≤ Real.pi := by nlinarith only [hrd]
        calc
          _ = 2 * ((j : ℝ) * d) ^ 2 / Real.pi ^ 2 := by ring
          _ ≤ _ := cos_gap_lower _ (by positivity) hjAngle
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => sub_nonneg.mpr (Real.cos_le_one ((j : ℝ) * d)))
  apply (le_div_iff₀ hrPos).mpr
  calc
    (r : ℝ) ^ 2 * d ^ 2 / (81 * Real.pi ^ 2) * ((r + 1 : ℕ) : ℝ) ≤
        (r : ℝ) ^ 2 * d ^ 2 / (81 * Real.pi ^ 2) * (2 * (r : ℝ)) := by gcongr
    _ = (2 * d ^ 2 / Real.pi ^ 2) * (((r : ℝ) / 3) ^ 3 / 3) := by ring
    _ ≤ (2 * d ^ 2 / Real.pi ^ 2) * ((q : ℝ) ^ 3 / 3) := by gcongr
    _ ≤ _ := hsum

theorem unitPhase_norm (d : ℝ) : ‖unitPhase d‖ = 1 := Complex.norm_exp_ofReal_mul_I d

theorem unitPhase_nat_mul (d : ℝ) (n : ℕ) : unitPhase ((n : ℝ) * d) = unitPhase d ^ n := by
  unfold unitPhase
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

theorem unitPhase_sub_norm_lower (d : ℝ) (hd₀ : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    2 * d / Real.pi ≤ ‖1 - unitPhase d‖ := by
  have hcoords : (unitPhase d).re * (unitPhase d).re + (unitPhase d).im * (unitPhase d).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, unitPhase_norm, one_pow]
  have hsq : ‖1 - unitPhase d‖ ^ 2 = 2 * (1 - (unitPhase d).re) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith only [hcoords]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [hsq, unitPhase, Complex.exp_ofReal_mul_I_re]
  calc
    (2 * d / Real.pi) ^ 2 = 2 * (2 * d ^ 2 / Real.pi ^ 2) := by ring
    _ ≤ _ := by linarith only [cos_gap_lower d hd₀ hdπ]

theorem phaseAverage_norm_le_half_of_large (r : ℕ) (d : ℝ) (hd₀ : 0 ≤ d) (hdπ : d ≤ Real.pi)
    (hlarge : 2 * Real.pi < (r : ℝ) * d) : ‖phaseAverage r d‖ ≤ 1 / 2 := by
  have hpos : 0 < ((r + 1 : ℕ) : ℝ) := by positivity
  have hsum : ‖∑ j ∈ Finset.range (r + 1), unitPhase d ^ j‖ * ‖1 - unitPhase d‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul_neg]
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖unitPhase d ^ (r + 1)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, unitPhase_norm]; norm_num
  have havg : ‖phaseAverage r d‖ * ((r + 1 : ℕ) : ℝ) =
      ‖∑ j ∈ Finset.range (r + 1), unitPhase d ^ j‖ := by
    rw [phaseAverage, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      div_mul_cancel₀ _ hpos.ne']
    simp only [unitPhase_nat_mul]
  have hprod : ‖phaseAverage r d‖ * ((r + 1 : ℕ) : ℝ) * ‖1 - unitPhase d‖ ≤ 2 := by
    rw [havg]
    exact hsum
  have hlarge' : 2 * Real.pi < ((r + 1 : ℕ) : ℝ) * d := by
    push_cast
    nlinarith only [hlarge, hd₀]
  have hfour : 4 ≤ ((r + 1 : ℕ) : ℝ) * ‖1 - unitPhase d‖ := calc
    _ ≤ ((r + 1 : ℕ) : ℝ) * (2 * d) / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by nlinarith only [hlarge'])
    _ = ((r + 1 : ℕ) : ℝ) * (2 * d / Real.pi) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (unitPhase_sub_norm_lower d hd₀ hdπ) hpos.le
  have hcompare := mul_le_mul_of_nonneg_left hfour (norm_nonneg (phaseAverage r d))
  rw [← mul_assoc] at hcompare
  linarith only [hcompare.trans hprod]

theorem phaseAverage_re_gap (r : ℕ) (d : ℝ) (hr : 1 ≤ r) (hd₀ : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    min 1 ((r : ℝ) ^ 2 * d ^ 2) / (81 * Real.pi ^ 2) ≤ 1 - (phaseAverage r d).re := by
  by_cases hrd : (r : ℝ) * d ≤ 2 * Real.pi
  · calc
      _ ≤ (r : ℝ) ^ 2 * d ^ 2 / (81 * Real.pi ^ 2) := by gcongr; exact min_le_right _ _
      _ ≤ _ := phaseAverage_gap_small r d hr hd₀ hdπ hrd
  have hnorm := phaseAverage_norm_le_half_of_large r d hd₀ hdπ (lt_of_not_ge hrd)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsq : 9 ≤ Real.pi ^ 2 := by
    simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hpi.le 2
  calc
    _ ≤ 1 / (81 * Real.pi ^ 2) := by gcongr; exact min_le_left _ _
    _ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hsq])
    _ ≤ _ := by linarith only [hnorm, Complex.re_le_norm (phaseAverage r d)]

theorem bernoulli_phaseAverage_decay (r : ℕ) (s θ : ℝ) (k : ℤ) (hr : 1 ≤ r)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) (hdπ : |s - (k : ℝ) * (2 * Real.pi)| ≤ Real.pi) :
    ‖1 - (θ : ℂ) + (θ : ℂ) * phaseAverage r s‖ ≤
      Real.exp (-θ * min 1 ((r : ℝ) ^ 2 * |s - (k : ℝ) * (2 * Real.pi)| ^ 2) /
        (162 * Real.pi ^ 2)) := by
  let d := |s - (k : ℝ) * (2 * Real.pi)|
  have hgap := phaseAverage_re_gap r d hr (abs_nonneg _) hdπ
  have hre : (phaseAverage r s).re = (phaseAverage r d).re :=
    phaseAverage_re_of_abs_sub_int_mul_two_pi r s k
  calc
    _ ≤ Real.exp (-θ * (1 - (phaseAverage r s).re) / 2) :=
      bernoulli_norm_le_exp _ θ (phaseAverage_norm_le_one r s) hθ₀ hθ₁
    _ ≤ Real.exp (-θ * (min 1 ((r : ℝ) ^ 2 * d ^ 2) / (81 * Real.pi ^ 2)) / 2) := by
      rw [hre]
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hgap (neg_nonpos.mpr hθ₀))
        (by norm_num)
    _ = _ := by congr 1; unfold d; ring

/-- Distance to the nearest integral multiple of `2π`. -/
noncomputable def phaseDistance (s : ℝ) : ℝ :=
  |s - (round (s / (2 * Real.pi)) : ℝ) * (2 * Real.pi)|

private theorem abs_period_shift_eq_scale (s : ℝ) (k : ℤ) :
    |s - (k : ℝ) * (2 * Real.pi)| = (2 * Real.pi) * |s / (2 * Real.pi) - (k : ℝ)| := by
  have hpos : 0 < 2 * Real.pi := by positivity
  have hcancel : (2 * Real.pi) * (s / (2 * Real.pi)) = s := by
    rw [← mul_div_assoc, mul_comm (2 * Real.pi) s, mul_div_cancel_right₀ _ hpos.ne']
  calc
    |s - (k : ℝ) * (2 * Real.pi)| = |(2 * Real.pi) * (s / (2 * Real.pi) - (k : ℝ))| := by
      congr 1
      rw [mul_sub, hcancel, mul_comm (2 * Real.pi) (k : ℝ)]
    _ = _ := by rw [abs_mul, abs_of_pos hpos]

theorem phaseDistance_le_pi (s : ℝ) : phaseDistance s ≤ Real.pi := by
  rw [phaseDistance, abs_period_shift_eq_scale]
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (s / (2 * Real.pi)))
    (show 0 ≤ 2 * Real.pi by positivity)
  nlinarith only [h]

theorem phaseDistance_le_abs (s : ℝ) (k : ℤ) :
    phaseDistance s ≤ |s - (k : ℝ) * (2 * Real.pi)| := by
  rw [phaseDistance, abs_period_shift_eq_scale, abs_period_shift_eq_scale]
  exact mul_le_mul_of_nonneg_left (round_le (s / (2 * Real.pi)) k) (by positivity)

theorem phaseDistance_eq_infDist (s : ℝ) :
    phaseDistance s = Metric.infDist s (Set.range fun k : ℤ => (k : ℝ) * (2 * Real.pi)) := by
  apply le_antisymm
  · apply (Metric.le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq]
    exact phaseDistance_le_abs s k
  · simpa only [phaseDistance, Real.dist_eq] using
      (Metric.infDist_le_dist_of_mem (x := s) (Set.mem_range_self (round (s / (2 * Real.pi)))) :
        Metric.infDist s (Set.range fun k : ℤ => (k : ℝ) * (2 * Real.pi)) ≤
          dist s ((round (s / (2 * Real.pi)) : ℝ) * (2 * Real.pi)))

/-- Korsky's inequality (5.6), with an explicit constant `1 / (162 * π²)`. -/
theorem bernoulli_phaseAverage_decay_distance (r : ℕ) (s θ : ℝ) (hr : 1 ≤ r)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    ‖1 - (θ : ℂ) + (θ : ℂ) * phaseAverage r s‖ ≤
      Real.exp (-θ * min 1 ((r : ℝ) ^ 2 * phaseDistance s ^ 2) / (162 * Real.pi ^ 2)) :=
  bernoulli_phaseAverage_decay r s θ (round (s / (2 * Real.pi))) hr hθ₀ hθ₁ (phaseDistance_le_pi s)

end Erdos312FourierFactor

end

section

/- Deterministic Fourier decay from a finite window of nonresonant denominators. -/

namespace Erdos312FourierWindow

open Erdos312FourierFactor
open scoped BigOperators

noncomputable def factor (r : ℕ) (θ s : ℝ) : ℂ :=
  1 - (θ : ℂ) + (θ : ℂ) * phaseAverage r s

theorem factor_norm_le_one (r : ℕ) (θ s : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    ‖factor r θ s‖ ≤ 1 := by
  have hnorm := phaseAverage_norm_le_one r s
  have hre : 0 ≤ 1 - (phaseAverage r s).re := by
    linarith [Complex.re_le_norm (phaseAverage r s)]
  calc
    _ ≤ Real.exp (-θ * (1 - (phaseAverage r s).re) / 2) :=
      bernoulli_norm_le_exp _ θ hnorm hθ₀ hθ₁
    _ ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ₀) hre) (by norm_num))

theorem factor_product_le_exp {ι : Type*} (E G : Finset ι) (hGE : G ⊆ E)
    (r : ι → ℕ) (s : ι → ℝ) (θ δ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hr : ∀ i ∈ G, 1 ≤ r i)
    (hgap : ∀ i ∈ G, δ ≤ (r i : ℝ) * phaseDistance (s i)) :
    ‖∏ i ∈ E, factor (r i) θ (s i)‖ ≤
      Real.exp (-θ * (G.card : ℝ) * δ ^ 2 / (162 * Real.pi ^ 2)) := by
  have hsq₁ : δ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hδ₀ zero_le_one).mpr hδ₁
  have hgood (i : ι) (hi : i ∈ G) :
      ‖factor (r i) θ (s i)‖ ≤ Real.exp (-θ * δ ^ 2 / (162 * Real.pi ^ 2)) := by
    have hright := (sq_le_sq₀ hδ₀ (hδ₀.trans (hgap i hi))).mpr (hgap i hi)
    rw [mul_pow] at hright
    have hmin := le_min hsq₁ hright
    calc
      _ ≤ Real.exp (-θ * min 1 ((r i : ℝ) ^ 2 * phaseDistance (s i) ^ 2) /
          (162 * Real.pi ^ 2)) := bernoulli_phaseAverage_decay_distance _ _ _ (hr i hi) hθ₀ hθ₁
      _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hθ₀)) (by positivity))
  calc
    ‖∏ i ∈ E, factor (r i) θ (s i)‖ = ∏ i ∈ E, ‖factor (r i) θ (s i)‖ := norm_prod _ _
    _ ≤ ∏ i ∈ G, ‖factor (r i) θ (s i)‖ :=
      Finset.prod_le_prod_of_subset_of_le_one hGE (fun _ _ => norm_nonneg _)
        (fun i _ _ => factor_norm_le_one (r i) θ (s i) hθ₀ hθ₁)
    _ ≤ ∏ _ ∈ G, Real.exp (-θ * δ ^ 2 / (162 * Real.pi ^ 2)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) hgood
    _ = _ := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      ring

theorem window_factor_product_le_exp (E G : Finset ℕ) (hGE : G ⊆ E) (r : ℕ → ℕ)
    (ℓ R θ t : ℝ) (hℓ : 0 < ℓ) (hR₀ : 0 ≤ R) (hRℓ : R ≤ ℓ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) (hhalf : E.card ≤ 2 * G.card)
    (hmass : 2 * ℓ ≤ θ * (E.card : ℝ)) (hr : ∀ n ∈ G, 1 ≤ r n)
    (hratio : ∀ n ∈ G, 1 / (2 * ℓ) ≤ (r n : ℝ) / (n : ℝ))
    (hgap : ∀ n ∈ G, 2 * Real.pi * R / (n : ℝ) ≤ phaseDistance (t / (n : ℝ))) :
    ‖∏ n ∈ E, factor (r n) θ (t / (n : ℝ))‖ ≤
      Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ℓ)) := by
  have hgood (n : ℕ) (hn : n ∈ G) : R / ℓ ≤ (r n : ℝ) * phaseDistance (t / (n : ℝ)) := by
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc
      R / ℓ = 1 * (R / ℓ) := by rw [one_mul]
      _ ≤ Real.pi * (R / ℓ) := mul_le_mul_of_nonneg_right hπ (div_nonneg hR₀ hℓ.le)
      _ = (2 * Real.pi * R) * (1 / (2 * ℓ)) := by ring
      _ ≤ (2 * Real.pi * R) * ((r n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hratio n hn) (by positivity)
      _ = (r n : ℝ) * (2 * Real.pi * R / (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgap n hn) (by positivity)
  have hGmass : ℓ ≤ θ * (G.card : ℝ) := by
    have hhalf' : (E.card : ℝ) ≤ 2 * (G.card : ℝ) := by exact_mod_cast hhalf
    nlinarith only [hmass, mul_le_mul_of_nonneg_left hhalf' hθ₀]
  calc
    _ ≤ Real.exp (-θ * (G.card : ℝ) * (R / ℓ) ^ 2 / (162 * Real.pi ^ 2)) :=
      factor_product_le_exp E G hGE r (fun n => t / (n : ℝ)) θ (R / ℓ) hθ₀ hθ₁
        (div_nonneg hR₀ hℓ.le) ((div_le_one hℓ).mpr hRℓ) hr hgood
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ = -(θ * (G.card : ℝ)) * ((R / ℓ) ^ 2 / (162 * Real.pi ^ 2)) := by ring
        _ ≤ -ℓ * ((R / ℓ) ^ 2 / (162 * Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_right (neg_le_neg hGmass) (by positivity)
        _ = _ := by field_simp [hℓ.ne', Real.pi_pos.ne']

/-- The distance to the set of all integral multiples of the step size `a`. -/
noncomputable def multipleDistance (x a : ℝ) : ℝ :=
  Metric.infDist x (Set.range fun k : ℤ => (k : ℝ) * a)

theorem multipleDistance_eq_round (x a : ℝ) (ha : 0 < a) :
    multipleDistance x a = |x - (round (x / a) : ℝ) * a| := by
  have habs (k : ℤ) : |x - (k : ℝ) * a| = a * |x / a - (k : ℝ)| := by
    have hshift : x - (k : ℝ) * a = a * (x / a - (k : ℝ)) := by
      rw [mul_sub, ← mul_div_assoc, mul_comm a x, mul_div_cancel_right₀ _ ha.ne', mul_comm a (k : ℝ)]
    rw [hshift, abs_mul, abs_of_pos ha]
  unfold multipleDistance
  apply le_antisymm
  · simpa only [Real.dist_eq] using
      (Metric.infDist_le_dist_of_mem (x := x) (Set.mem_range_self (round (x / a))) :
        Metric.infDist x (Set.range fun k : ℤ => (k : ℝ) * a) ≤ dist x ((round (x / a) : ℝ) * a))
  · apply (Metric.le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq, habs, habs]
    exact mul_le_mul_of_nonneg_left (round_le (x / a) k) ha.le

theorem multipleDistance_neg (x a : ℝ) : multipleDistance (-x) a = multipleDistance x a := by
  have himage : (fun y : ℝ => -y) '' (Set.range fun k : ℤ => (k : ℝ) * a) =
      Set.range (fun k : ℤ => (k : ℝ) * a) := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨-k, by simp [neg_mul]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨((-k : ℤ) : ℝ) * a, ⟨-k, rfl⟩, by simp [neg_mul]⟩
  have h := Metric.infDist_image (x := x) (t := Set.range fun k : ℤ => (k : ℝ) * a)
    (isometry_neg : Isometry fun y : ℝ => -y)
  rw [himage] at h
  exact h

theorem multipleDistance_abs (x a : ℝ) : multipleDistance |x| a = multipleDistance x a := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, multipleDistance_neg]

theorem phaseDistance_div_eq_multipleDistance (t a : ℝ) (ha : 0 < a) :
    phaseDistance (t / a) = (2 * Real.pi / a) * multipleDistance (t / (2 * Real.pi)) a := by
  rw [phaseDistance, show t / a / (2 * Real.pi) = t / (2 * Real.pi) / a by ring,
    multipleDistance_eq_round _ _ ha]
  let k := round (t / (2 * Real.pi) / a)
  change |t / a - (k : ℝ) * (2 * Real.pi)| =
    (2 * Real.pi / a) * |t / (2 * Real.pi) - (k : ℝ) * a|
  have hshift : t / a - (k : ℝ) * (2 * Real.pi) =
      (2 * Real.pi / a) * (t / (2 * Real.pi) - (k : ℝ) * a) := by
    field_simp [ha.ne', Real.pi_pos.ne']
  rw [hshift, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / a)]

theorem phaseDistance_div_eq_multipleDistance_abs (t a : ℝ) (ha : 0 < a) :
    phaseDistance (t / a) = (2 * Real.pi / a) * multipleDistance (|t| / (2 * Real.pi)) a := by
  have hbar : |t| / (2 * Real.pi) = |t / (2 * Real.pi)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [hbar, multipleDistance_abs]
  exact phaseDistance_div_eq_multipleDistance t a ha

theorem window_factor_product_le_exp_of_multipleDistance (E G : Finset ℕ) (hGE : G ⊆ E)
    (r : ℕ → ℕ) (ℓ R θ t : ℝ) (hℓ : 0 < ℓ) (hR₀ : 0 ≤ R) (hRℓ : R ≤ ℓ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) (hhalf : E.card ≤ 2 * G.card)
    (hmass : 2 * ℓ ≤ θ * (E.card : ℝ)) (hr : ∀ n ∈ G, 1 ≤ r n) (hn : ∀ n ∈ G, 0 < n)
    (hratio : ∀ n ∈ G, 1 / (2 * ℓ) ≤ (r n : ℝ) / (n : ℝ))
    (hgap : ∀ n ∈ G, R ≤ multipleDistance (|t| / (2 * Real.pi)) (n : ℝ)) :
    ‖∏ n ∈ E, factor (r n) θ (t / (n : ℝ))‖ ≤
      Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ℓ)) := by
  apply window_factor_product_le_exp E G hGE r ℓ R θ t hℓ hR₀ hRℓ hθ₀ hθ₁ hhalf hmass hr hratio
  intro n hnG
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn n hnG
  rw [phaseDistance_div_eq_multipleDistance_abs _ _ hnPos]
  calc
    2 * Real.pi * R / (n : ℝ) = (2 * Real.pi / (n : ℝ)) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgap n hnG) (by positivity)

theorem exists_natMultiple_in_window (x R : ℝ) (n : ℕ) (hn : 0 < n)
    (hL : 0 < x - R) (hD : multipleDistance x (n : ℝ) ≤ R) :
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ x - R ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + R := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let k := round (x / (n : ℝ))
  let u : ℤ := k * (n : ℤ)
  have huReal : (u : ℝ) = (k : ℝ) * (n : ℝ) := by simp [u]
  have habs : |x - (u : ℝ)| ≤ R := by
    rw [huReal]
    change |x - (round (x / (n : ℝ)) : ℝ) * (n : ℝ)| ≤ R
    rwa [← multipleDistance_eq_round x (n : ℝ) hnR]
  have hlower : x - R ≤ (u : ℝ) := by linarith [(abs_le.mp habs).2]
  have hupper : (u : ℝ) ≤ x + R := by linarith [(abs_le.mp habs).1]
  have huPos : 0 < u := by exact_mod_cast hL.trans_le hlower
  let m := u.toNat
  have hmInt : (m : ℤ) = u := Int.toNat_of_nonneg huPos.le
  have hmReal : (m : ℝ) = (u : ℝ) := by exact_mod_cast hmInt
  have hmPos : 0 < m := by exact_mod_cast (show (0 : ℤ) < (m : ℤ) by rwa [hmInt])
  have hdivInt : (n : ℤ) ∣ (m : ℤ) := by
    rw [hmInt]
    exact ⟨k, mul_comm _ _⟩
  have hdiv : n ∣ m := by exact_mod_cast hdivInt
  exact ⟨m, hmPos, hdiv, hmReal.symm ▸ hlower, hmReal.symm ▸ hupper⟩

noncomputable def nearDenominators (E : Finset ℕ) (x R : ℝ) : Finset ℕ :=
  E.filter fun n => multipleDistance x (n : ℝ) ≤ R

/-- Counting the nearby denominators by integer multiples, as in (5.7). -/
theorem nearDenominators_card_le (E : Finset ℕ) (N x R : ℝ) (D : ℕ)
    (hR : 0 ≤ R) (hn : ∀ n ∈ E, 0 < n) (hL : 0 < x - R) (hU : x + R < N ^ 3)
    (hD : ∀ m : ℕ, 0 < m → (m : ℝ) < N ^ 3 → (E.filter fun n => n ∣ m).card ≤ D) :
    ((nearDenominators E x R).card : ℝ) ≤ (2 * R + 1) * (D : ℝ) := by
  let W := Erdos312Composite.intervalIntegers N (x - R) (x + R)
  let fibre (m : ℕ) := E.filter fun n => n ∣ m
  have hcover : nearDenominators E x R ⊆ W.biUnion fibre := by
    intro n hnB
    obtain ⟨hnE, hnear⟩ := Finset.mem_filter.mp hnB
    obtain ⟨m, hmPos, hdiv, hmL, hmU⟩ := exists_natMultiple_in_window x R n (hn n hnE) hL hnear
    have hmW : m ∈ W := Erdos312Composite.mem_intervalIntegers.mpr
      ⟨hmPos, hmU.trans hU.le, hmL, hmU⟩
    exact Finset.mem_biUnion.mpr ⟨m, hmW, Finset.mem_filter.mpr ⟨hnE, hdiv⟩⟩
  have hWeq : Erdos312CofactorWindow.multiples W 1 = W := by
    ext m
    simp [Erdos312CofactorWindow.multiples]
  have hWcard : (W.card : ℝ) ≤ 2 * R + 1 := by
    have hCount := Erdos312CofactorWindow.multiple_card_le_one_plus_length W 1 (x - R) (x + R)
      (by decide) (by linarith) (fun m hm => (Erdos312Composite.mem_intervalIntegers.mp hm).2.2)
    rw [hWeq] at hCount
    norm_num only [Nat.cast_one, div_one] at hCount
    linarith only [hCount]
  calc
    _ ≤ ((W.biUnion fibre).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ m ∈ W, ((fibre m).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ W, (D : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hmPos, _, _, hmU⟩ := Erdos312Composite.mem_intervalIntegers.mp hm
      exact_mod_cast hD m hmPos (hmU.trans_lt hU)
    _ = (W.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hWcard (by positivity)

/-- The interval count supplies a good subset for the deterministic product estimate. -/
theorem window_factor_product_le_exp_of_divisor_count (E : Finset ℕ) (r : ℕ → ℕ)
    (ℓ R θ t N : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hR₀ : 0 ≤ R) (hRℓ : R ≤ ℓ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) (hmass : 2 * ℓ ≤ θ * (E.card : ℝ))
    (hhalf : (2 * R + 1) * (D : ℝ) ≤ (E.card : ℝ) / 2)
    (hL : 0 < |t| / (2 * Real.pi) - R) (hU : |t| / (2 * Real.pi) + R < N ^ 3)
    (hD : ∀ m : ℕ, 0 < m → (m : ℝ) < N ^ 3 → (E.filter fun n => n ∣ m).card ≤ D)
    (hr : ∀ n ∈ E, 1 ≤ r n) (hn : ∀ n ∈ E, 0 < n)
    (hratio : ∀ n ∈ E, 1 / (2 * ℓ) ≤ (r n : ℝ) / (n : ℝ)) :
    ‖∏ n ∈ E, factor (r n) θ (t / (n : ℝ))‖ ≤
      Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ℓ)) := by
  let x := |t| / (2 * Real.pi)
  let B := nearDenominators E x R
  let G := E \ B
  have hBE : B ⊆ E := Finset.filter_subset _ _
  have hGE : G ⊆ E := Finset.sdiff_subset
  have hBcard : (B.card : ℝ) ≤ (E.card : ℝ) / 2 :=
    (nearDenominators_card_le E N x R D hR₀ hn hL hU hD).trans hhalf
  have hBhalf : 2 * B.card ≤ E.card := by
    exact_mod_cast (show (2 : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ) by linarith)
  have hGhalf : E.card ≤ 2 * G.card := by
    change E.card ≤ 2 * (E \ B).card
    rw [Finset.card_sdiff_of_subset hBE]
    omega
  refine window_factor_product_le_exp_of_multipleDistance E G hGE r ℓ R θ t hℓ hR₀ hRℓ hθ₀ hθ₁
    hGhalf hmass (fun n h => hr n (hGE h)) (fun n h => hn n (hGE h)) (fun n h => hratio n (hGE h)) ?_
  intro n hnG
  apply le_of_lt
  exact lt_of_not_ge (fun hNear => (Finset.mem_sdiff.mp hnG).2
    (Finset.mem_filter.mpr ⟨hGE hnG, hNear⟩))

end Erdos312FourierWindow

end

section

namespace Erdos312Composite

open Multiset

noncomputable def mass (A : Multiset ℕ) : ℝ :=
  (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum

def compositeDenominators (A : Multiset ℕ) : Prop :=
  ∀ n ∈ A, 2 ≤ n ∧ ¬ Nat.Prime n

def stable (A : Multiset ℕ) : Prop :=
  ∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p

def gap (A : Multiset ℕ) (δ : ℝ) : Prop :=
  ∀ S ≤ A, mass S ≤ 1 → mass S ≤ 1 - δ

def intervalMassEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ A : Multiset ℕ,
    compositeDenominators A → stable A → (∀ n ∈ A, (n : ℝ) < δ⁻¹) → gap A δ →
      mass A ≤ C * Real.log δ⁻¹

def stableCompositeExponential : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    compositeDenominators A → stable A → K < mass A →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

@[simp] theorem mass_add (A B : Multiset ℕ) : mass (A + B) = mass A + mass B := by
  simp [mass]

@[simp] theorem mass_singleton (n : ℕ) : mass ({n} : Multiset ℕ) = (n : ℝ)⁻¹ := by
  simp [mass]

theorem exists_maximal_subsum (A : Multiset ℕ) :
    ∃ S ≤ A, mass S ≤ 1 ∧ ∀ T ≤ A, mass T ≤ 1 → mass T ≤ mass S := by
  classical
  let eligible := A.powerset.toFinset.filter (fun S => mass S ≤ 1)
  have zero_mem : (0 : Multiset ℕ) ∈ eligible := by
    simp [eligible, Multiset.mem_powerset]
  let masses := eligible.image mass
  have nonempty : masses.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, zero_mem, mass_zero⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem masses nonempty)
  have hS' : S ≤ A ∧ mass S ≤ 1 := by
    simpa [eligible, Multiset.mem_powerset] using hS
  refine ⟨S, hS'.1, hS'.2, fun T hTA hT ↦ ?_⟩
  rw [hmax]
  apply Finset.le_max'
  apply Finset.mem_image.mpr
  exact ⟨T, by simpa [eligible, Multiset.mem_powerset] using And.intro hTA hT, rfl⟩

theorem complement_inverse_gap {A S : Multiset ℕ} (hSA : S ≤ A)
    (hS : ∀ T ≤ A, mass T ≤ 1 → mass T ≤ mass S) (hδ : 0 < 1 - mass S)
    (hA : compositeDenominators A) :
    ∀ n ∈ A - S, (n : ℝ) < (1 - mass S)⁻¹ := by
  intro n hn
  have hry : ({n} : Multiset ℕ) ≤ A - S := Multiset.singleton_le.mpr hn
  have hsum : ({n} : Multiset ℕ) + S ≤ A := by
    have hadd : ({n} : Multiset ℕ) + S ≤ (A - S) + S := Multiset.add_le_add_right hry
    simpa only [Multiset.sub_add_cancel hSA] using hadd
  have hnA := Multiset.mem_of_le (Multiset.sub_le_self _ _) hn
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from by have := (hA n hnA).1; omega)
  have hfrac : 1 - mass S < (n : ℝ)⁻¹ := by
    by_contra! h
    have hle : mass (({n} : Multiset ℕ) + S) ≤ 1 := by
      simp only [mass_add, mass_singleton]
      linarith
    have hcontr := hS _ hsum hle
    simp only [mass_add, mass_singleton] at hcontr
    linarith [inv_pos.mpr hnPos]
  have hinv := inv_lt_inv₀ (inv_pos.mpr hnPos) hδ |>.2 hfrac
  simpa using hinv

theorem exponential_of_interval_estimate (h : intervalMassEstimate) : stableCompositeExponential := by
  obtain ⟨C, hC, estimate⟩ := h
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := C + (Real.log 2)⁻¹
  have DPos : 0 < D := add_pos_of_nonneg_of_pos hC (inv_pos.mpr log2Pos)
  refine ⟨D⁻¹, inv_pos.mpr DPos, fun K hK A hA hstable hmass ↦ ?_⟩
  obtain ⟨S, hSA, hS, maximal⟩ := exists_maximal_subsum A
  refine ⟨S, hSA, ?_, hS⟩
  by_cases hexact : mass S = 1
  · rw [hexact]
    linarith [Real.exp_pos (-(D⁻¹ * K))]
  let δ := 1 - mass S
  have δPos : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hS hexact)
  let B := A - S
  have BSub : B ≤ A := Multiset.sub_le_self _ _
  have BMass : mass B + mass S = mass A := by rw [← mass_add, Multiset.sub_add_cancel hSA]
  have nonempty : B ≠ 0 := by
    intro hz
    rw [hz, mass_zero, zero_add] at BMass
    linarith
  have small : ∀ n ∈ B, (n : ℝ) < δ⁻¹ := complement_inverse_gap hSA maximal δPos hA
  obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero nonempty
  have nLarge : (2 : ℝ) ≤ n := by exact_mod_cast (hA n (Multiset.mem_of_le BSub hn)).1
  have NLarge := nLarge.trans_lt (small n hn)
  have half : δ < 1 / 2 := by
    have hinv := (inv_lt_inv₀ (inv_pos.mpr δPos) (by norm_num : (0 : ℝ) < 2)).2 NLarge
    simpa [one_div] using hinv
  have BComposite : compositeDenominators B := fun q hq ↦ hA q (Multiset.mem_of_le BSub hq)
  have BStable : stable B := fun q hq p pp pq ↦
    (Multiset.count_le_of_le q BSub).trans_lt (hstable q (Multiset.mem_of_le BSub hq) p pp pq)
  have BGap : gap B δ := by
    intro T hT ht
    simpa [δ] using maximal T (hT.trans BSub) ht
  have upper := estimate δ δPos half B BComposite BStable small BGap
  have logLarge : Real.log 2 ≤ Real.log δ⁻¹ :=
    Real.log_le_log (by norm_num) NLarge.le
  have absorb : 1 ≤ (Real.log 2)⁻¹ * Real.log δ⁻¹ := by
    calc
      1 = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ log2Pos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left logLarge (inv_nonneg.mpr log2Pos.le)
  have head : K < D * Real.log δ⁻¹ := by
    dsimp [D]
    rw [add_mul]
    linarith
  have margin : D⁻¹ * K < Real.log δ⁻¹ := by
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ DPos).2 (by simpa [mul_comm] using head)
  have expMargin := Real.exp_lt_exp.mpr (neg_lt_neg margin)
  rw [Real.log_inv, neg_neg, Real.exp_log δPos] at expMargin
  change 1 - mass S < Real.exp (-(D⁻¹ * K)) at expMargin
  linarith

end Erdos312Composite

end

section

/- The finite sampling laws and moment bounds in Korsky, §5.1.
    https://arxiv.org/html/2607.04157v2#S5.SS1 -/

namespace Erdos312FourierMoments

open scoped BigOperators

noncomputable def sample (n k : ℕ) : ℝ := (k : ℝ) / n

noncomputable def uniformAvg (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (r + 1), f k) / (r + 1)

/-- Choose index zero with probability `1 - θ`, and otherwise choose uniformly. -/
noncomputable def thinned (r : ℕ) (θ : ℝ) (f : ℕ → ℝ) : ℝ :=
  (1 - θ) * f 0 + θ * uniformAvg r f

/-- The atom at `k` in the thinned uniform law on `0, …, r`. -/
noncomputable def weight (r : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 - θ else 0) + θ / (r + 1)

theorem weight_nonneg (r k : ℕ) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    0 ≤ weight r θ k := by
  unfold weight
  exact add_nonneg (by split <;> positivity) (by positivity)

noncomputable def center (n r : ℕ) (θ : ℝ) : ℝ := θ * sample n r / 2

noncomputable def variance (n r : ℕ) (θ : ℝ) : ℝ :=
  thinned r θ fun k => (sample n k - center n r θ) ^ 2

noncomputable def thirdMoment (n r : ℕ) (θ : ℝ) : ℝ :=
  thinned r θ fun k => |sample n k - center n r θ| ^ 3

private theorem uniform_const (r : ℕ) (a : ℝ) : uniformAvg r (fun _ => a) = a := by
  have h : (r : ℝ) + 1 ≠ 0 := by positivity
  simp [uniformAvg, nsmul_eq_mul, h, mul_comm, Nat.cast_add]

private theorem uniform_add (r : ℕ) (f g : ℕ → ℝ) :
    uniformAvg r (fun k => f k + g k) = uniformAvg r f + uniformAvg r g := by
  simp [uniformAvg, Finset.sum_add_distrib, add_div]

private theorem uniform_sub (r : ℕ) (f g : ℕ → ℝ) :
    uniformAvg r (fun k => f k - g k) = uniformAvg r f - uniformAvg r g := by
  simp [uniformAvg, Finset.sum_sub_distrib, sub_div]

private theorem uniform_mul_left (r : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    uniformAvg r (fun k => a * f k) = a * uniformAvg r f := by
  unfold uniformAvg
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem uniform_mono (r : ℕ) (f g : ℕ → ℝ) (h : ∀ k ≤ r, f k ≤ g k) :
    uniformAvg r f ≤ uniformAvg r g := by
  unfold uniformAvg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private theorem thinned_mono (r : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (f g : ℕ → ℝ) (h : ∀ k ≤ r, f k ≤ g k) : thinned r θ f ≤ thinned r θ g :=
  add_le_add (mul_le_mul_of_nonneg_left (h 0 (Nat.zero_le _)) (sub_nonneg.mpr hθ₁))
    (mul_le_mul_of_nonneg_left (uniform_mono r f g h) hθ₀)

private theorem thinned_mul_left (r : ℕ) (θ a : ℝ) (f : ℕ → ℝ) :
    thinned r θ (fun k => a * f k) = a * thinned r θ f := by
  rw [thinned, uniform_mul_left, thinned]
  ring

theorem thinned_const (r : ℕ) (θ a : ℝ) : thinned r θ (fun _ => a) = a := by
  rw [thinned, uniform_const]
  ring

theorem thinned_eq_sum (r : ℕ) (θ : ℝ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (r + 1), weight r θ k * f k) = thinned r θ f := by
  simp only [weight, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range, Nat.zero_lt_succ, if_true, ← Finset.mul_sum, thinned, uniformAvg]
  ring

theorem weight_sum (r : ℕ) (θ : ℝ) : (∑ k ∈ Finset.range (r + 1), weight r θ k) = 1 := by
  simpa only [mul_one, thinned_const] using thinned_eq_sum r θ (fun _ => 1)

theorem uniform_mean (n r : ℕ) (hn : 0 < n) :
    uniformAvg r (sample n) = sample n r / 2 := by
  have hsum : (∑ k ∈ Finset.range (r + 1), (k : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have hnat := Finset.sum_range_id_mul_two (r + 1)
    simp only [Nat.add_sub_cancel] at hnat
    calc
      _ = (((∑ k ∈ Finset.range (r + 1), k) * 2 : ℕ) : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
      _ = _ := by rw [hnat, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hreal : (∑ k ∈ Finset.range (r + 1), (k : ℝ)) = ((r : ℝ) + 1) * r / 2 :=
    (eq_div_iff (by norm_num)).2 hsum
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrR : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [sample, uniformAvg, ← Finset.sum_div, hreal]
  field_simp

theorem thinned_mean (n r : ℕ) (θ : ℝ) (hn : 0 < n) :
    thinned r θ (sample n) = center n r θ := by
  rw [thinned, uniform_mean n r hn, center]
  simp only [sample, Nat.cast_zero, zero_div, mul_zero, zero_add]
  ring

theorem centered_weight_sum (n r : ℕ) (θ : ℝ) (hn : 0 < n) :
    (∑ k ∈ Finset.range (r + 1), weight r θ k * (sample n k - center n r θ)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, thinned_eq_sum, thinned_mean n r θ hn,
    ← Finset.sum_mul, weight_sum, one_mul, sub_self]

private theorem uniform_square_shift (n r : ℕ) (c : ℝ) (hn : 0 < n) :
    uniformAvg r (fun k => (sample n k - c) ^ 2) =
      uniformAvg r (fun k => (sample n k) ^ 2) - 2 * c * (sample n r / 2) + c ^ 2 := by
  have hfun : (fun k => (sample n k - c) ^ 2) =
      (fun k => (sample n k) ^ 2 - (2 * c) * sample n k + c ^ 2) := by
    funext k
    ring
  rw [hfun, uniform_add, uniform_sub, uniform_mul_left, uniform_mean n r hn, uniform_const]

private theorem variance_raw (n r : ℕ) (θ : ℝ) (hn : 0 < n) :
    variance n r θ = θ * uniformAvg r (fun k => (sample n k) ^ 2) - (center n r θ) ^ 2 := by
  rw [variance, thinned, uniform_square_shift n r _ hn]
  have hz : sample n 0 = 0 := by simp [sample]
  rw [hz, center]
  ring

private theorem variance_mixture (n r : ℕ) (θ : ℝ) (hn : 0 < n) :
    variance n r θ = θ * uniformAvg r (fun k => (sample n k - sample n r / 2) ^ 2) +
      θ * (1 - θ) * (sample n r) ^ 2 / 4 := by
  rw [variance_raw n r θ hn, uniform_square_shift n r (sample n r / 2) hn, center]
  ring

private theorem sample_bounds {n r k : ℕ} (hk : k ≤ r) :
    0 ≤ sample n k ∧ sample n k ≤ sample n r := by
  exact ⟨by unfold sample; positivity,
    div_le_div_of_nonneg_right (by exact_mod_cast hk) (Nat.cast_nonneg n)⟩

theorem marginal_variance_bounds (n r : ℕ) (θ : ℝ) (hn : 0 < n)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    θ * (sample n r) ^ 2 / 8 ≤ variance n r θ ∧ variance n r θ ≤ θ * (sample n r) ^ 2 := by
  have hAvg : 0 ≤ uniformAvg r (fun k => (sample n k - sample n r / 2) ^ 2) := by
    rw [← uniform_const r 0]
    exact uniform_mono r _ _ fun _ _ => sq_nonneg _
  constructor
  · rw [variance_mixture n r θ hn]
    have hleft : θ * (sample n r) ^ 2 / 8 ≤ θ * (1 - θ) * (sample n r) ^ 2 / 4 := by
      have h := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - θ by linarith)
        (mul_nonneg hθ₀ (sq_nonneg (sample n r)))
      nlinarith
    exact hleft.trans (le_add_of_nonneg_left (mul_nonneg hθ₀ hAvg))
  · rw [variance_raw n r θ hn]
    refine (sub_le_self _ (sq_nonneg (center n r θ))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hθ₀
    rw [← uniform_const r ((sample n r) ^ 2)]
    apply uniform_mono
    intro k hk
    exact pow_le_pow_left₀ (sample_bounds hk).1 (sample_bounds hk).2 2

theorem centered_sample_abs_le_width (n r k : ℕ) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hk : k ≤ r) : |sample n k - center n r θ| ≤ sample n r := by
  obtain ⟨hv₀, hv₁⟩ := sample_bounds (n := n) hk
  have hw := hv₀.trans hv₁
  have hc₀ : 0 ≤ center n r θ := by unfold center; positivity
  have hc₁ : center n r θ ≤ sample n r := by
    have h := mul_le_mul_of_nonneg_right hθ₁ hw
    unfold center
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem third_le_width_mul_variance (n r : ℕ) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    thirdMoment n r θ ≤ sample n r * variance n r θ := by
  rw [thirdMoment, variance, ← thinned_mul_left]
  apply thinned_mono r hθ₀ hθ₁
  intro k hk
  calc
    _ = |sample n k - center n r θ| * (sample n k - center n r θ) ^ 2 := by
      rw [pow_succ, sq_abs, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (centered_sample_abs_le_width n r k θ hθ₀ hθ₁ hk)
      (sq_nonneg _)

noncomputable def copyLimit (ell : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) / ell⌋₊

theorem copyLimit_width_bounds {ell : ℝ} {n : ℕ} (hell : 0 < ell) (hn : 2 * ell ≤ n) :
    1 ≤ copyLimit ell n ∧ (2 * ell)⁻¹ ≤ sample n (copyLimit ell n) ∧
      sample n (copyLimit ell n) ≤ ell⁻¹ := by
  have hnR : (0 : ℝ) < n := (by positivity : 0 < 2 * ell).trans_le hn
  have hratio : 2 ≤ (n : ℝ) / ell := (le_div_iff₀ hell).2 hn
  have hlo := Nat.lt_floor_add_one ((n : ℝ) / ell)
  have hhi := Nat.floor_le (div_nonneg hnR.le hell.le)
  change (n : ℝ) / ell < (copyLimit ell n : ℝ) + 1 at hlo
  change (copyLimit ell n : ℝ) ≤ (n : ℝ) / ell at hhi
  have hc : (n : ℝ) / (2 * ell) ≤ copyLimit ell n := by
    have hd : (n : ℝ) / (2 * ell) = ((n : ℝ) / ell) / 2 := by
      rw [div_div, mul_comm ell]
    rw [hd]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ copyLimit ell n by linarith)
  · apply (le_div_iff₀ hnR).2
    simpa [div_eq_mul_inv, mul_comm] using hc
  · apply (div_le_iff₀ hnR).2
    simpa [div_eq_mul_inv, mul_comm] using hhi

theorem copyLimit_bounds {ell : ℝ} {n m : ℕ}
    (hell : 0 < ell) (hn : 2 * ell ≤ n) (hm : ell⁻¹ ≤ sample n m) :
    1 ≤ copyLimit ell n ∧ copyLimit ell n ≤ m ∧
      (2 * ell)⁻¹ ≤ sample n (copyLimit ell n) ∧ sample n (copyLimit ell n) ≤ ell⁻¹ := by
  obtain ⟨hone, hlo, hhi⟩ := copyLimit_width_bounds hell hn
  have hnR : (0 : ℝ) < n := (by positivity : 0 < 2 * ell).trans_le hn
  have hle := (div_le_div_iff_of_pos_right hnR).1 (hhi.trans hm)
  exact ⟨hone, by exact_mod_cast hle, hlo, hhi⟩

def selectedCopies (denominators : Finset ℕ) (k : ℕ → ℕ) : Multiset ℕ :=
  ∑ n ∈ denominators, Multiset.replicate (k n) n

theorem selected_copies_valid (A : Multiset ℕ) (denominators : Finset ℕ) (k : ℕ → ℕ)
    (h : ∀ n ∈ denominators, k n ≤ A.count n) : selectedCopies denominators k ≤ A := by
  refine Multiset.le_iff_count.mpr fun n => ?_
  rw [selectedCopies, Multiset.count_sum']
  simp only [Multiset.count_replicate, Finset.sum_ite_eq']
  by_cases hn : n ∈ denominators
  · simpa [hn] using h n hn
  · simp [hn]

theorem selected_copies_mass (denominators : Finset ℕ) (k : ℕ → ℕ) :
    Erdos312Composite.mass (selectedCopies denominators k) =
      ∑ n ∈ denominators, sample n (k n) := by
  let massHom : Multiset ℕ →+ ℝ :=
    { toFun := Erdos312Composite.mass
      map_zero' := Erdos312Composite.mass_zero
      map_add' := Erdos312Composite.mass_add }
  change massHom (∑ n ∈ denominators, Multiset.replicate (k n) n) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [massHom, Erdos312Composite.mass, sample, div_eq_mul_inv, nsmul_eq_mul]

theorem sampling_support (A : Multiset ℕ) (denominators : Finset ℕ) (k : ℕ → ℕ)
    {ell : ℝ} (hell : 0 < ell) (hn : ∀ n ∈ denominators, 2 * ell ≤ n)
    (hm : ∀ n ∈ denominators, ell⁻¹ ≤ sample n (A.count n))
    (hk : ∀ n ∈ denominators, k n ≤ copyLimit ell n) :
    ∃ S ≤ A, Erdos312Composite.mass S = ∑ n ∈ denominators, sample n (k n) := by
  refine ⟨selectedCopies denominators k, selected_copies_valid A denominators k ?_,
    selected_copies_mass denominators k⟩
  intro n hnm
  exact (hk n hnm).trans (copyLimit_bounds hell (hn n hnm) (hm n hnm)).2.1

noncomputable def widthSum (denominators : Finset ℕ) (ell : ℝ) : ℝ :=
  ∑ n ∈ denominators, sample n (copyLimit ell n)

noncomputable def thinning (denominators : Finset ℕ) (ell : ℝ) : ℝ :=
  2 / widthSum denominators ell

theorem width_sum_bounds (denominators : Finset ℕ) {ell : ℝ} (hell : 0 < ell)
    (hn : ∀ n ∈ denominators, 2 * ell ≤ n) :
    (denominators.card : ℝ) * (2 * ell)⁻¹ ≤ widthSum denominators ell ∧
      widthSum denominators ell ≤ (denominators.card : ℝ) * ell⁻¹ := by
  constructor
  · simpa only [widthSum, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun n hnmem => (copyLimit_width_bounds hell (hn n hnmem)).2.1)
  · simpa only [widthSum, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun n hnmem => (copyLimit_width_bounds hell (hn n hnmem)).2.2)

theorem sampling_parameters (denominators : Finset ℕ) {ell : ℝ} (hell : 0 < ell)
    (hn : ∀ n ∈ denominators, 2 * ell ≤ n) (hsize : 8 * ell ≤ denominators.card) :
    4 ≤ widthSum denominators ell ∧ 0 < thinning denominators ell ∧
      thinning denominators ell ≤ 1 / 2 ∧
      2 * ell ≤ thinning denominators ell * (denominators.card : ℝ) ∧
      thinning denominators ell * (denominators.card : ℝ) ≤ 4 * ell := by
  let G := widthSum denominators ell
  let T : ℝ := denominators.card
  obtain ⟨hlo, hhi⟩ := width_sum_bounds denominators hell hn
  change T * (2 * ell)⁻¹ ≤ G at hlo
  change G ≤ T * ell⁻¹ at hhi
  have hTwoEll : 0 < 2 * ell := by positivity
  have hL : T ≤ G * (2 * ell) := (div_le_iff₀ hTwoEll).1 (by simpa [div_eq_mul_inv] using hlo)
  have hU : G * ell ≤ T := (le_div_iff₀ hell).1 (by simpa [div_eq_mul_inv] using hhi)
  have hG4 : 4 ≤ G := by
    apply (le_of_mul_le_mul_right _ hTwoEll)
    nlinarith
  have hG : 0 < G := by linarith
  change 4 ≤ G ∧ 0 < 2 / G ∧ 2 / G ≤ 1 / 2 ∧ 2 * ell ≤ 2 / G * T ∧ 2 / G * T ≤ 4 * ell
  refine ⟨hG4, div_pos (by norm_num) hG, (div_le_iff₀ hG).2 (by linarith), ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hG).2 (by nlinarith)
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hG).2 (by nlinarith)

theorem total_mean (denominators : Finset ℕ) {ell : ℝ} (hell : 0 < ell)
    (hn : ∀ n ∈ denominators, 2 * ell ≤ n) (hsize : 8 * ell ≤ denominators.card) :
    (∑ n ∈ denominators, thinned (copyLimit ell n) (thinning denominators ell) (sample n)) = 1 := by
  have hG : 0 < widthSum denominators ell :=
    (by norm_num : (0 : ℝ) < 4).trans_le (sampling_parameters denominators hell hn hsize).1
  calc
    _ = ∑ n ∈ denominators, (thinning denominators ell / 2) * sample n (copyLimit ell n) := by
      apply Finset.sum_congr rfl
      intro n hnm
      have hnpos : 0 < n := by
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * ell).trans_le (hn n hnm)
      rw [thinned_mean n _ _ hnpos, center]
      ring
    _ = (thinning denominators ell / 2) * widthSum denominators ell := by
      rw [widthSum, Finset.mul_sum]
    _ = 1 := by
      rw [thinning]
      field_simp

theorem total_variance (denominators : Finset ℕ) {ell : ℝ} (hell : 0 < ell)
    (hn : ∀ n ∈ denominators, 2 * ell ≤ n) (hsize : 8 * ell ≤ denominators.card) :
    (16 * ell)⁻¹ ≤
      (∑ n ∈ denominators, variance n (copyLimit ell n) (thinning denominators ell)) ∧
      (∑ n ∈ denominators, variance n (copyLimit ell n) (thinning denominators ell)) ≤
        4 / ell := by
  let θ := thinning denominators ell
  let t : ℝ := denominators.card
  obtain ⟨_, hθ, hθhalf, htLower, htUpper⟩ := sampling_parameters denominators hell hn hsize
  have hpoint (n : ℕ) (hnm : n ∈ denominators) :
      θ * (2 * ell)⁻¹ ^ 2 / 8 ≤ variance n (copyLimit ell n) θ ∧
        variance n (copyLimit ell n) θ ≤ θ * ell⁻¹ ^ 2 := by
    have hnpos : 0 < n := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * ell).trans_le (hn n hnm)
    obtain ⟨_, hwLower, hwUpper⟩ := copyLimit_width_bounds hell (hn n hnm)
    obtain ⟨hvLower, hvUpper⟩ := marginal_variance_bounds n (copyLimit ell n) θ hnpos hθ.le hθhalf
    refine ⟨?_, hvUpper.trans ?_⟩
    · apply le_trans _ hvLower
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwLower 2) hθ.le) (by norm_num)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sample_bounds (n := n) (le_refl (copyLimit ell n))).1 hwUpper 2) hθ.le
  constructor
  · calc
      (16 * ell)⁻¹ = (2 * ell) * ((2 * ell)⁻¹ ^ 2 / 8) := by
        field_simp
        norm_num
      _ ≤ (θ * t) * ((2 * ell)⁻¹ ^ 2 / 8) := mul_le_mul_of_nonneg_right htLower (by positivity)
      _ = t * (θ * (2 * ell)⁻¹ ^ 2 / 8) := by ring
      _ ≤ ∑ n ∈ denominators, variance n (copyLimit ell n) θ := by
        simpa only [t, Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum fun n hnm => (hpoint n hnm).1)
  · calc
      (∑ n ∈ denominators, variance n (copyLimit ell n) θ) ≤ t * (θ * ell⁻¹ ^ 2) := by
        simpa only [t, Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum fun n hnm => (hpoint n hnm).2)
      _ = (θ * t) * ell⁻¹ ^ 2 := by ring
      _ ≤ (4 * ell) * ell⁻¹ ^ 2 := mul_le_mul_of_nonneg_right htUpper (by positivity)
      _ = 4 / ell := by field_simp

theorem total_third_moment (denominators : Finset ℕ) {ell : ℝ} (hell : 0 < ell)
    (hn : ∀ n ∈ denominators, 2 * ell ≤ n) (hsize : 8 * ell ≤ denominators.card) :
    (∑ n ∈ denominators, thirdMoment n (copyLimit ell n) (thinning denominators ell)) ≤
      (∑ n ∈ denominators, variance n (copyLimit ell n) (thinning denominators ell)) / ell := by
  let θ := thinning denominators ell
  obtain ⟨_, hθ, hθhalf, _, _⟩ := sampling_parameters denominators hell hn hsize
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n hnm
  have hnpos : 0 < n := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * ell).trans_le (hn n hnm)
  have hv : 0 ≤ variance n (copyLimit ell n) θ :=
    (by positivity : 0 ≤ θ * sample n (copyLimit ell n) ^ 2 / 8).trans
      (marginal_variance_bounds n (copyLimit ell n) θ hnpos hθ.le hθhalf).1
  calc
    _ ≤ sample n (copyLimit ell n) * variance n (copyLimit ell n) θ :=
      third_le_width_mul_variance n (copyLimit ell n) θ hθ.le (hθhalf.trans (by norm_num))
    _ ≤ ell⁻¹ * variance n (copyLimit ell n) θ :=
      mul_le_mul_of_nonneg_right (copyLimit_width_bounds hell (hn n hnm)).2.2 hv
    _ = _ := by rw [div_eq_mul_inv, mul_comm]


end Erdos312FourierMoments

end

section

/- The joint finite sampling law and its character factorization in Korsky, §5.1. -/

namespace Erdos312FourierLaw

open Erdos312FourierMoments
open scoped BigOperators

abbrev Outcome (denominators : Finset ℕ) := ∀ n ∈ denominators, ℕ

noncomputable def outcomes (denominators : Finset ℕ) (ell : ℝ) : Finset (Outcome denominators) :=
  denominators.pi fun n => Finset.range (copyLimit ell n + 1)

noncomputable def jointWeight (denominators : Finset ℕ) (ell : ℝ)
    (k : Outcome denominators) : ℝ :=
  ∏ n ∈ denominators.attach, weight (copyLimit ell n.1) (thinning denominators ell) (k n.1 n.2)

noncomputable def outcomeMass (denominators : Finset ℕ) (k : Outcome denominators) : ℝ :=
  ∑ n ∈ denominators.attach, sample n.1 (k n.1 n.2)

theorem joint_weight_nonneg (denominators : Finset ℕ) (ell : ℝ) (k : Outcome denominators)
    (h₀ : 0 ≤ thinning denominators ell) (h₁ : thinning denominators ell ≤ 1) :
    0 ≤ jointWeight denominators ell k := by
  exact Finset.prod_nonneg fun _ _ => weight_nonneg _ _ _ h₀ h₁

theorem joint_weight_sum (denominators : Finset ℕ) (ell : ℝ) :
    (∑ k ∈ outcomes denominators ell, jointWeight denominators ell k) = 1 := by
  unfold outcomes jointWeight
  rw [← Finset.prod_sum denominators (fun n => Finset.range (copyLimit ell n + 1))
    (fun n j => weight (copyLimit ell n) (thinning denominators ell) j)]
  simp only [weight_sum, Finset.prod_const_one]

theorem outcome_support (A : Multiset ℕ) (denominators : Finset ℕ) {ell : ℝ}
    (hell : 0 < ell) (hn : ∀ n ∈ denominators, 2 * ell ≤ n)
    (hm : ∀ n ∈ denominators, ell⁻¹ ≤ sample n (A.count n))
    {k : Outcome denominators} (hk : k ∈ outcomes denominators ell) :
    ∃ S ≤ A, Erdos312Composite.mass S = outcomeMass denominators k := by
  classical
  let extended (n : ℕ) := if hn : n ∈ denominators then k n hn else 0
  have hvalid (n : ℕ) (hn : n ∈ denominators) : extended n ≤ copyLimit ell n := by
    have hmem := Finset.mem_pi.mp hk n hn
    simpa only [extended, dif_pos hn, ← Nat.lt_succ_iff, ← Finset.mem_range] using hmem
  obtain ⟨S, hSA, hS⟩ := sampling_support A denominators extended hell hn hm hvalid
  refine ⟨S, hSA, hS.trans ?_⟩
  unfold outcomeMass
  rw [← Finset.sum_attach denominators]
  apply Finset.sum_congr rfl
  intro n _
  simp only [extended, dif_pos n.2]

theorem characteristic_factorization (denominators : Finset ℕ) (ell : ℝ)
    (phase : ℕ → ℕ → ℝ) :
    (∑ k ∈ outcomes denominators ell, (jointWeight denominators ell k : ℂ) *
      Complex.exp (Complex.I * ((∑ n ∈ denominators.attach, phase n.1 (k n.1 n.2) : ℝ) : ℂ))) =
      ∏ n ∈ denominators, ∑ j ∈ Finset.range (copyLimit ell n + 1),
        (weight (copyLimit ell n) (thinning denominators ell) j : ℂ) *
          Complex.exp (Complex.I * (phase n j : ℂ)) := by
  rw [outcomes, Finset.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_mul_distrib, jointWeight, Complex.ofReal_prod]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem centered_characteristic_factorization (denominators : Finset ℕ) {ell : ℝ}
    (hell : 0 < ell) (hn : ∀ n ∈ denominators, 2 * ell ≤ n) (hsize : 8 * ell ≤ denominators.card)
    (t : ℝ) :
    (∑ k ∈ outcomes denominators ell, (jointWeight denominators ell k : ℂ) *
      Complex.exp (Complex.I * ((t * (outcomeMass denominators k - 1) : ℝ) : ℂ))) =
      ∏ n ∈ denominators, ∑ j ∈ Finset.range (copyLimit ell n + 1),
        (weight (copyLimit ell n) (thinning denominators ell) j : ℂ) *
          Complex.exp (Complex.I * ((t * (sample n j -
            center n (copyLimit ell n) (thinning denominators ell)) : ℝ) : ℂ)) := by
  let μ (n : ℕ) := center n (copyLimit ell n) (thinning denominators ell)
  have hcenters : (∑ n ∈ denominators.attach, μ n.1) = 1 := by
    rw [Finset.sum_attach, ← total_mean denominators hell hn hsize]
    apply Finset.sum_congr rfl
    intro n hnmem
    have hpos : 0 < n := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * ell).trans_le (hn n hnmem)
    exact (thinned_mean n _ _ hpos).symm
  rw [← characteristic_factorization denominators ell (fun n j => t * (sample n j - μ n))]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcenters, outcomeMass]

theorem exists_subsum_of_positive_weighted_test (A : Multiset ℕ) (denominators : Finset ℕ)
    {ell : ℝ} (hell : 0 < ell) (hn : ∀ n ∈ denominators, 2 * ell ≤ n)
    (hm : ∀ n ∈ denominators, ell⁻¹ ≤ sample n (A.count n)) (hsize : 8 * ell ≤ denominators.card)
    (test : ℝ → ℝ)
    (hpos : 0 < ∑ k ∈ outcomes denominators ell,
      jointWeight denominators ell k * test (outcomeMass denominators k)) :
    ∃ S ≤ A, 0 < test (Erdos312Composite.mass S) := by
  obtain ⟨_, hθ, hHalf, _, _⟩ := sampling_parameters denominators hell hn hsize
  by_contra! hnone
  apply hpos.not_ge
  apply Finset.sum_nonpos
  intro k hk
  obtain ⟨S, hSA, hMass⟩ := outcome_support A denominators hell hn hm hk
  exact mul_nonpos_of_nonneg_of_nonpos
    (joint_weight_nonneg denominators ell k hθ.le (hHalf.trans (by norm_num)))
    (hMass ▸ hnone S hSA)


end Erdos312FourierLaw

end

section

/- High-frequency decay from the interval-resonance condition in the staged reduction. -/

namespace Erdos312FourierIntervalEstimate

open Erdos312Composite Erdos312FourierFactor Erdos312FourierWindow Erdos312FourierMoments
open Erdos312FourierLaw
open scoped BigOperators

theorem nearDenominators_subset_resonantNumbers (A : Multiset ℕ) (i : ℕ) (E : Finset ℕ)
    (hE : E ⊆ groupedSupport A i) (N W x R : ℝ) (hn : ∀ n ∈ E, 0 < n)
    (hL : 0 < x - R) (hU : x + R ≤ N ^ 3) (hwidth : 2 * R ≤ groupLength W (Real.log N) i) :
    nearDenominators E x R ⊆ resonantNumbers A N W (x - R) i := by
  intro n hnNear
  obtain ⟨hnE, hnear⟩ := Finset.mem_filter.mp hnNear
  obtain ⟨m, hmPos, hdiv, hmL, hmU⟩ := exists_natMultiple_in_window x R n (hn n hnE) hL hnear
  have hmWidth : (m : ℝ) ≤ x - R + groupLength W (Real.log N) i := by linarith
  exact mem_resonantNumbers.mpr ⟨hE hnE, m, hmPos, hmU.trans hU, hmL, hmWidth, hdiv⟩

theorem interval_factor_product_le_exp (A : Multiset ℕ) (i : ℕ) (E : Finset ℕ)
    (hE : E ⊆ groupedSupport A i) (r : ℕ → ℕ) (N W ℓ R θ t : ℝ)
    (hℓ : 0 < ℓ) (hR₀ : 0 ≤ R) (hRℓ : R ≤ ℓ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2)
    (hmass : 2 * ℓ ≤ θ * (E.card : ℝ)) (hL : 0 < |t| / (2 * Real.pi) - R)
    (hU : |t| / (2 * Real.pi) + R ≤ N ^ 3) (hwidth : 2 * R ≤ groupLength W (Real.log N) i)
    (hres : ∀ a : ℝ, ((resonantNumbers A N W a i).card : ℝ) ≤ (E.card : ℝ) / 2)
    (hr : ∀ n ∈ E, 1 ≤ r n) (hn : ∀ n ∈ E, 0 < n)
    (hratio : ∀ n ∈ E, 1 / (2 * ℓ) ≤ (r n : ℝ) / (n : ℝ)) :
    ‖∏ n ∈ E, factor (r n) θ (t / (n : ℝ))‖ ≤ Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ℓ)) := by
  let x := |t| / (2 * Real.pi)
  let B := nearDenominators E x R
  let G := E \ B
  have hBE : B ⊆ E := Finset.filter_subset _ _
  have hGE : G ⊆ E := Finset.sdiff_subset
  have hBRes : B ⊆ resonantNumbers A N W (x - R) i :=
    nearDenominators_subset_resonantNumbers A i E hE N W x R hn hL hU hwidth
  have hBcard : (B.card : ℝ) ≤ (E.card : ℝ) / 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hBRes)).trans (hres _)
  have hBhalf : 2 * B.card ≤ E.card := by
    exact_mod_cast (show (2 : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ) by linarith)
  have hGhalf : E.card ≤ 2 * G.card := by
    change E.card ≤ 2 * (E \ B).card
    rw [Finset.card_sdiff_of_subset hBE]
    omega
  refine window_factor_product_le_exp_of_multipleDistance E G hGE r ℓ R θ t hℓ hR₀ hRℓ hθ₀ hθ₁
    hGhalf hmass (fun n h => hr n (hGE h)) (fun n h => hn n (hGE h))
    (fun n h => hratio n (hGE h)) ?_
  intro n hnG
  exact le_of_lt (lt_of_not_ge fun hNear => (Finset.mem_sdiff.mp hnG).2
    (Finset.mem_filter.mpr ⟨hGE hnG, hNear⟩))

noncomputable def samplingScale (N B : ℝ) (i : ℕ) : ℝ :=
  B * max (Real.log N) (groupRatio i)⁻¹

noncomputable def retainedDenominators (A : Multiset ℕ) (i : ℕ) (ℓ : ℝ) : Finset ℕ :=
  (groupedSupport A i).filter fun n => 2 * ℓ ≤ (n : ℝ)

theorem interval_high_frequency_bound (A : Multiset ℕ) (i : ℕ) (N B W A₀ κ η t : ℝ)
    (hN : 1 < N) (hA : ∀ n ∈ A, (n : ℝ) < N) (hB : 0 < B) (hA₀ : 0 ≤ A₀)
    (hRate : 324 * Real.pi ^ 2 ≤ A₀ ^ 2) (hBlarge : A₀ ^ 2 ≤ κ ^ 2 * B)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκη : 2 * Real.pi * κ < η)
    (hW : 2 * A₀ * Real.sqrt B ≤ W) :
    let ℓ := samplingScale N B i
    let E := retainedDenominators A i ℓ
    8 * ℓ ≤ (E.card : ℝ) →
    (∀ a : ℝ, ((resonantNumbers A N W a i).card : ℝ) ≤ (E.card : ℝ) / 2) →
    η * ℓ ≤ |t| → |t| ≤ N ^ 3 →
    ‖∏ n ∈ E, factor (copyLimit ℓ n) (thinning E ℓ) (t / (n : ℝ))‖ ≤ (N ^ 2)⁻¹ := by
  let ℓ := samplingScale N B i
  let E := retainedDenominators A i ℓ
  change 8 * ℓ ≤ (E.card : ℝ) →
    (∀ a : ℝ, ((resonantNumbers A N W a i).card : ℝ) ≤ (E.card : ℝ) / 2) →
    η * ℓ ≤ |t| → |t| ≤ N ^ 3 → _
  intro hsize hres ht₀ ht₁
  let x := Real.log N
  let L := max x (groupRatio i)⁻¹
  let R := A₀ * Real.sqrt (x * ℓ)
  have hx : 0 < x := Real.log_pos hN
  have hLpos : 0 < L := hx.trans_le (le_max_left _ _)
  have hℓ : 0 < ℓ := mul_pos hB hLpos
  have hE : E ⊆ groupedSupport A i := Finset.filter_subset _ _
  have hnScale (n : ℕ) (hn : n ∈ E) : 2 * ℓ ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2
  have hnPos (n : ℕ) (hn : n ∈ E) : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < (n : ℝ) from (by positivity : 0 < 2 * ℓ).trans_le (hnScale n hn))
  have hR₀ : 0 ≤ R := mul_nonneg hA₀ (Real.sqrt_nonneg _)
  have hRsq : R ^ 2 = A₀ ^ 2 * (x * ℓ) := by
    dsimp only [R]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hx.le hℓ.le)]
  have hRκ : R ≤ κ * ℓ := by
    apply (sq_le_sq₀ hR₀ (mul_nonneg hκ.le hℓ.le)).mp
    calc
      R ^ 2 = A₀ ^ 2 * (x * ℓ) := hRsq
      _ ≤ (κ ^ 2 * B) * (x * ℓ) := mul_le_mul_of_nonneg_right hBlarge (mul_nonneg hx.le hℓ.le)
      _ = κ ^ 2 * (B * x) * ℓ := by ring
      _ ≤ κ ^ 2 * ℓ * ℓ := by
        have hBx : B * x ≤ ℓ := mul_le_mul_of_nonneg_left (le_max_left _ _) hB.le
        gcongr
      _ = (κ * ℓ) ^ 2 := by ring
  have hRℓ : R ≤ ℓ := hRκ.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ₁ hℓ.le)
  have hpositiveWindow : 0 < |t| / (2 * Real.pi) - R := by
    apply sub_pos.mpr
    refine hRκ.trans_lt ((lt_div_iff₀ (by positivity)).mpr ?_)
    calc
      κ * ℓ * (2 * Real.pi) = (2 * Real.pi * κ) * ℓ := by ring
      _ < η * ℓ := mul_lt_mul_of_pos_right hκη hℓ
      _ ≤ |t| := ht₀
  have hℓN : 2 * ℓ < N := by
    have hTPos : 0 < E.card := by
      exact_mod_cast (show (0 : ℝ) < (E.card : ℝ) from (by positivity : 0 < 8 * ℓ).trans_le hsize)
    obtain ⟨n, hn⟩ := Finset.card_pos.mp hTPos
    have hnA : n ∈ A := Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hE hn)).1
    exact (hnScale n hn).trans_lt (hA n hnA)
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hNcube : N ≤ N ^ 3 := by
    have hN2 : (1 : ℝ) ≤ N ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hN.le 2
    nlinarith only [mul_le_mul_of_nonneg_left hN2 hNpos.le]
  have hupperWindow : |t| / (2 * Real.pi) + R ≤ N ^ 3 := by
    have hsmall : |t| / (2 * Real.pi) ≤ N ^ 3 / 2 :=
      (div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num : 0 < (2 : ℝ))
        (by linarith [Real.pi_gt_three])).trans (div_le_div_of_nonneg_right ht₁ (by norm_num))
    linarith only [hsmall, hRℓ, hℓN, hNcube]
  have hwidth : 2 * R ≤ groupLength W x i := by
    calc
      2 * R = (2 * A₀ * Real.sqrt B) * Real.sqrt (x * L) := by
        change 2 * (A₀ * Real.sqrt (x * (B * L))) = _
        rw [show x * (B * L) = B * (x * L) by ring, Real.sqrt_mul hB.le]
        ring
      _ ≤ groupLength W x i := mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg _)
  obtain ⟨_, hθ₀, hθ₁, hmass, _⟩ := sampling_parameters E hℓ hnScale hsize
  have hr (n : ℕ) (hn : n ∈ E) : 1 ≤ copyLimit ℓ n := (copyLimit_width_bounds hℓ (hnScale n hn)).1
  have hratio (n : ℕ) (hn : n ∈ E) : 1 / (2 * ℓ) ≤ (copyLimit ℓ n : ℝ) / (n : ℝ) := by
    simpa only [one_div, sample] using (copyLimit_width_bounds hℓ (hnScale n hn)).2.1
  calc
    _ ≤ Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ℓ)) :=
      interval_factor_product_le_exp A i E hE (copyLimit ℓ) N W ℓ R (thinning E ℓ) t
        hℓ hR₀ hRℓ hθ₀.le hθ₁ hmass hpositiveWindow hupperWindow hwidth hres hr hnPos hratio
    _ ≤ Real.exp (-(2 * x)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      apply neg_le_neg
      apply (le_div_iff₀ (by positivity)).mpr
      rw [hRsq]
      nlinarith only [mul_le_mul_of_nonneg_right hRate (mul_nonneg hx.le hℓ.le)]
    _ = (N ^ 2)⁻¹ := by rw [Real.exp_neg, two_mul, Real.exp_add, show x = Real.log N by rfl,
      Real.exp_log hNpos, pow_two]

theorem marginal_characteristic_eq_factor (n r : ℕ) (θ t : ℝ) :
    (∑ j ∈ Finset.range (r + 1), (weight r θ j : ℂ) *
      Complex.exp (Complex.I * ((t * sample n j : ℝ) : ℂ))) = factor r θ (t / (n : ℝ)) := by
  have hphase (j : ℕ) : Complex.exp (Complex.I * ((t * sample n j : ℝ) : ℂ)) =
      unitPhase ((j : ℝ) * (t / (n : ℝ))) := by
    unfold unitPhase sample
    congr 1
    push_cast
    ring
  have hweight (j : ℕ) : (weight r θ j : ℂ) =
      (if j = 0 then 1 - (θ : ℂ) else 0) + (θ : ℂ) / (((r + 1 : ℕ) : ℝ) : ℂ) := by
    by_cases hj : j = 0 <;> simp [weight, hj]
  have hzero : unitPhase 0 = 1 := by simp [unitPhase]
  simp only [hphase, hweight, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_true, Nat.cast_zero, hzero, mul_one]
  rw [← Finset.mul_sum]
  unfold factor phaseAverage
  ring

theorem centered_marginal_characteristic_eq_factor (n r : ℕ) (θ t c : ℝ) :
    (∑ j ∈ Finset.range (r + 1), (weight r θ j : ℂ) *
      Complex.exp (Complex.I * ((t * (sample n j - c) : ℝ) : ℂ))) =
      unitPhase (-t * c) * factor r θ (t / (n : ℝ)) := by
  rw [← marginal_characteristic_eq_factor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hphase : Complex.exp (Complex.I * ((t * (sample n j - c) : ℝ) : ℂ)) =
      unitPhase (-t * c) * Complex.exp (Complex.I * ((t * sample n j : ℝ) : ℂ)) := by
    rw [unitPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hphase]
  ring

theorem centered_characteristic_norm_eq_factor_product (E : Finset ℕ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hn : ∀ n ∈ E, 2 * ℓ ≤ (n : ℝ)) (hsize : 8 * ℓ ≤ (E.card : ℝ)) (t : ℝ) :
    ‖∑ k ∈ outcomes E ℓ, (jointWeight E ℓ k : ℂ) *
      Complex.exp (Complex.I * ((t * (outcomeMass E k - 1) : ℝ) : ℂ))‖ =
      ‖∏ n ∈ E, factor (copyLimit ℓ n) (thinning E ℓ) (t / (n : ℝ))‖ := by
  rw [centered_characteristic_factorization E hℓ hn hsize]
  simp only [centered_marginal_characteristic_eq_factor, norm_prod, norm_mul, unitPhase_norm, one_mul]

/-- The interval upper bound for the actual centered characteristic function. -/
theorem exists_centered_high_frequency_constants (η BMin : ℝ) (hη : 0 < η) (hηSmall : η ≤ 1 / 4) :
    ∃ B W : ℝ, max 2 BMin ≤ B ∧ 0 < W ∧ ∀ (A : Multiset ℕ) (i : ℕ) (N t : ℝ),
      1 < N → (∀ n ∈ A, (n : ℝ) < N) →
      let ℓ := samplingScale N B i
      let E := retainedDenominators A i ℓ
      8 * ℓ ≤ (E.card : ℝ) →
      (∀ a : ℝ, ((resonantNumbers A N W a i).card : ℝ) ≤ (E.card : ℝ) / 2) →
      η * ℓ ≤ |t| → |t| ≤ N ^ 3 →
      ‖∑ k ∈ outcomes E ℓ, (jointWeight E ℓ k : ℂ) *
        Complex.exp (Complex.I * ((t * (outcomeMass E k - 1) : ℝ) : ℂ))‖ ≤ (N ^ 2)⁻¹ := by
  let A₀ := 18 * Real.pi
  let κ := η / (4 * Real.pi)
  let B := 2 + max 0 BMin + (A₀ / κ) ^ 2
  let W := 2 * A₀ * Real.sqrt B
  have hA₀ : 0 < A₀ := mul_pos (by norm_num) Real.pi_pos
  have hκ : 0 < κ := div_pos hη (by positivity)
  have hκ₁ : κ ≤ 1 := (div_le_one (by positivity : 0 < 4 * Real.pi)).mpr
    (by linarith [Real.pi_gt_three])
  have hκη : 2 * Real.pi * κ < η := by
    calc
      _ = η / 2 := by
        dsimp only [κ]
        field_simp [Real.pi_pos.ne']
        norm_num
      _ < _ := by linarith
  have hB₂ : 2 ≤ B := by
    dsimp only [B]
    linarith only [le_max_left (0 : ℝ) BMin, sq_nonneg (A₀ / κ)]
  have hBMin : BMin ≤ B := by
    dsimp only [B]
    linarith only [le_max_right (0 : ℝ) BMin, sq_nonneg (A₀ / κ)]
  have hB : 0 < B := (by norm_num : 0 < (2 : ℝ)).trans_le hB₂
  have hRate : 324 * Real.pi ^ 2 ≤ A₀ ^ 2 := by
    dsimp only [A₀]
    nlinarith
  have hBlarge : A₀ ^ 2 ≤ κ ^ 2 * B := by
    have hcancel : κ ^ 2 * (A₀ / κ) ^ 2 = A₀ ^ 2 := by field_simp [hκ.ne']
    dsimp only [B]
    rw [mul_add, hcancel]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg κ) (by positivity))
  refine ⟨B, W, max_le hB₂ hBMin, mul_pos (mul_pos (by norm_num) hA₀) (Real.sqrt_pos.mpr hB), ?_⟩
  intro A i N t hN hA
  let ℓ := samplingScale N B i
  let E := retainedDenominators A i ℓ
  change 8 * ℓ ≤ (E.card : ℝ) →
    (∀ a : ℝ, ((resonantNumbers A N W a i).card : ℝ) ≤ (E.card : ℝ) / 2) →
    η * ℓ ≤ |t| → |t| ≤ N ^ 3 → _
  intro hsize hres ht₀ ht₁
  have hℓ : 0 < ℓ := mul_pos hB ((Real.log_pos hN).trans_le (le_max_left _ _))
  have hn (n : ℕ) (hn : n ∈ E) : 2 * ℓ ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2
  rw [centered_characteristic_norm_eq_factor_product E hℓ hn hsize]
  exact interval_high_frequency_bound A i N B W A₀ κ η t hN hA hB hA₀.le hRate hBlarge
    hκ hκ₁ hκη le_rfl hsize hres ht₀ ht₁

end Erdos312FourierIntervalEstimate

end

section

namespace Erdos312FourierTaylor

open Finset Complex

theorem phase_taylor (y : ℝ) (hy : |y| ≤ 1) :
    ‖Complex.exp (I * (y : ℂ)) - (1 + I * (y : ℂ) - (y : ℂ) ^ 2 / 2)‖ ≤ |y| ^ 3 := by
  have poly : (∑ m ∈ Finset.range 3, (I * (y : ℂ)) ^ m / (m.factorial : ℂ)) =
      1 + I * (y : ℂ) - (y : ℂ) ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]; ring
  have bound := Complex.exp_bound (x := I * (y : ℂ)) (n := 3)
    (by simpa [Complex.norm_mul] using hy) (by decide)
  rw [poly, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at bound
  exact bound.trans (by norm_num; linarith [pow_nonneg (abs_nonneg y) 3])

noncomputable def phaseSum {ι : Type*} (s : Finset ι) (p u : ι → ℝ) : ℂ :=
  ∑ j ∈ s, (p j : ℂ) * Complex.exp (I * (u j : ℂ))

theorem averaged_taylor {ι : Type*} (s : Finset ι) (p u : ι → ℝ)
    (prob : ∀ j ∈ s, 0 ≤ p j) (total : ∑ j ∈ s, p j = 1)
    (centered : ∑ j ∈ s, p j * u j = 0) (small : ∀ j ∈ s, |u j| ≤ 1) :
    ‖phaseSum s p u - (1 - ((∑ j ∈ s, p j * (u j) ^ 2 : ℝ) : ℂ) / 2)‖ ≤
      ∑ j ∈ s, p j * |u j| ^ 3 := by
  let poly (z : ℝ) : ℂ := 1 + I * (z : ℂ) - (z : ℂ) ^ 2 / 2
  have sum₀ : ∑ j ∈ s, (p j : ℂ) = 1 := by exact_mod_cast total
  have sum₁ : ∑ j ∈ s, (p j : ℂ) * (u j : ℂ) = 0 := by exact_mod_cast centered
  have polynomials : (∑ j ∈ s, (p j : ℂ) * poly (u j)) =
      1 - ((∑ j ∈ s, p j * (u j) ^ 2 : ℝ) : ℂ) / 2 := by
    calc
      _ = ∑ j ∈ s, ((p j : ℂ) + I * ((p j : ℂ) * (u j : ℂ)) -
          ((p j : ℂ) * (u j : ℂ) ^ 2) * (2 : ℂ)⁻¹) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [poly]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum₀, sum₁, mul_zero, add_zero]
        push_cast
        ring
  rw [← polynomials, phaseSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le s _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_sub, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (prob j hj)]
  exact mul_le_mul_of_nonneg_left (phase_taylor (u j) (small j hj)) (prob j hj)

theorem damped_surrogate {f : ℂ} {a e : ℝ}
    (aSmall : a ≤ 1) (eSmall : e ≤ a / 2)
    (err : ‖f - ((1 - a : ℝ) : ℂ)‖ ≤ e) :
    ‖f‖ ≤ Real.exp (-(a / 2)) := by
  have sur : ‖((1 - a : ℝ) : ℂ)‖ = 1 - a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 aSmall)]
  calc
    ‖f‖ = ‖(f - ((1 - a : ℝ) : ℂ)) + ((1 - a : ℝ) : ℂ)‖ := by simp
    _ ≤ ‖f - ((1 - a : ℝ) : ℂ)‖ + ‖((1 - a : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 - a / 2 := by rw [sur]; linarith
    _ ≤ Real.exp (-(a / 2)) := by linarith [Real.add_one_le_exp (-(a / 2))]

theorem surrogate_exp_error (f : ℂ) {a e : ℝ}
    (aNonneg : 0 ≤ a) (aSmall : a ≤ 1) (err : ‖f - ((1 - a : ℝ) : ℂ)‖ ≤ e) :
    ‖f - (Real.exp (-a) : ℝ)‖ ≤ e + a ^ 2 := by
  have realError := Real.abs_exp_sub_one_sub_id_le (x := -a) (by simpa [abs_of_nonneg aNonneg] using aSmall)
  have complexError : ‖((1 - a : ℝ) : ℂ) - (Real.exp (-a) : ℝ)‖ ≤ a ^ 2 := by
    rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show Real.exp (-a) - (1 - a) = Real.exp (-a) - 1 - -a by ring]
    simpa only [neg_sq] using realError
  calc
    ‖f - (Real.exp (-a) : ℝ)‖ =
        ‖(f - ((1 - a : ℝ) : ℂ)) + (((1 - a : ℝ) : ℂ) - (Real.exp (-a) : ℝ))‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add err complexError)

end Erdos312FourierTaylor

end

section

namespace Erdos312FourierProducts

open Finset

theorem contractive_prod_sub_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' (i : ι) (hi : i ∈ s) : ‖f i‖ ≤ 1 := hf i (Finset.mem_insert_of_mem hi)
    have hg' (i : ι) (hi : i ∈ s) : ‖g i‖ ≤ 1 := hg i (Finset.mem_insert_of_mem hi)
    have product_g : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg (g i)) hg'
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ = ‖f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i‖ := by
        congr 1
        ring
      _ ≤ ‖f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ + ‖(f a - g a) * ∏ i ∈ s, g i‖ :=
        norm_add_le _ _
      _ ≤ 1 * (∑ i ∈ s, ‖f i - g i‖) + ‖f a - g a‖ * 1 := by
        simp only [Complex.norm_mul]
        exact add_le_add
          (mul_le_mul (hf a (Finset.mem_insert_self a s)) (ih hf' hg') (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left product_g (norm_nonneg _))
      _ = _ := by ring

theorem damped_prod_sub_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (b : ι → ℝ)
    {D : ℝ} (smallDamping : ∀ i ∈ s, b i ≤ D)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ Real.exp (-b i))
    (hg : ∀ i ∈ s, ‖g i‖ ≤ Real.exp (-b i)) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤
      Real.exp (D - ∑ i ∈ s, b i) * ∑ i ∈ s, ‖f i - g i‖ := by
  let sf (i : ι) : ℂ := (Real.exp (b i) : ℝ) * f i
  let sg (i : ι) : ℂ := (Real.exp (b i) : ℝ) * g i
  have contractive (z : ℂ) {a : ℝ} (hz : ‖z‖ ≤ Real.exp (-a)) :
      ‖(Real.exp a : ℝ) * z‖ ≤ 1 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp a * Real.exp (-a) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have each (i : ι) (hi : i ∈ s) : ‖sf i - sg i‖ ≤ Real.exp D * ‖f i - g i‖ := by
    dsimp [sf, sg]
    rw [← mul_sub, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (smallDamping i hi)) (norm_nonneg _)
  have bound : ‖(∏ i ∈ s, sf i) - ∏ i ∈ s, sg i‖ ≤ Real.exp D * ∑ i ∈ s, ‖f i - g i‖ := by
    rw [Finset.mul_sum]
    exact (contractive_prod_sub_le_sum s sf sg (fun i hi => contractive _ (hf i hi))
      (fun i hi => contractive _ (hg i hi))).trans (Finset.sum_le_sum each)
  have scales : (∏ i ∈ s, (Real.exp (b i) : ℂ)) = (Real.exp (∑ i ∈ s, b i) : ℝ) := by
    rw [Real.exp_sum]
    push_cast
    rfl
  dsimp [sf, sg] at bound
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, scales, ← mul_sub, Complex.norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at bound
  calc
    _ ≤ (Real.exp D * ∑ i ∈ s, ‖f i - g i‖) / Real.exp (∑ i ∈ s, b i) :=
      (le_div_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using bound)
    _ = _ := by rw [Real.exp_sub]; ring

end Erdos312FourierProducts

end

section

/- Quantitative comparison between small-frequency products and a Gaussian. -/

namespace Erdos312FourierLowFreq

open Finset Erdos312FourierTaylor Erdos312FourierProducts

theorem gaussian_product_error {ι : Type*} (s : Finset ι) (f : ι → ℂ) (v : ι → ℝ)
    {b t : ℝ} (bNonneg : 0 ≤ b) (tSmall : |t| * b ≤ 1 / 4)
    (vNonneg : ∀ j ∈ s, 0 ≤ v j) (vSmall : ∀ j ∈ s, v j ≤ b ^ 2)
    (taylor : ∀ j ∈ s, ‖f j - ((1 - v j * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤ |t| ^ 3 * b * v j) :
    ‖(∏ j ∈ s, f j) - (Real.exp (-(t ^ 2 * ∑ j ∈ s, v j) / 2) : ℝ)‖ ≤
      Real.exp (1 - t ^ 2 * (∑ j ∈ s, v j) / 4) *
        (2 * |t| ^ 3 * b * ∑ j ∈ s, v j) := by
  let a (j : ι) := v j * t ^ 2 / 2
  let g (j : ι) : ℂ := (Real.exp (-a j) : ℝ)
  let e := |t| ^ 3 * b
  have aNonneg (j : ι) (hj : j ∈ s) : 0 ≤ a j := by
    dsimp [a]
    exact div_nonneg (mul_nonneg (vNonneg j hj) (sq_nonneg t)) (by norm_num)
  have aSmall (j : ι) (hj : j ∈ s) : a j ≤ 1 := by
    have nneg : 0 ≤ |t| * b := mul_nonneg (abs_nonneg _) bNonneg
    calc
      a j ≤ b ^ 2 * t ^ 2 / 2 := by dsimp [a]; gcongr; exact vSmall j hj
      _ = (|t| * b) ^ 2 / 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (1 / 4 : ℝ) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ nneg tSmall 2) (by norm_num)
      _ ≤ _ := by norm_num
  have eSmall (j : ι) (hj : j ∈ s) : e * v j ≤ a j / 2 := by
    calc
      _ = (|t| * b) * (v j * |t| ^ 2) := by dsimp [e]; ring
      _ ≤ (1 / 4) * (v j * |t| ^ 2) :=
        mul_le_mul_of_nonneg_right tSmall (mul_nonneg (vNonneg j hj) (sq_nonneg _))
      _ = _ := by dsimp [a]; rw [sq_abs]; ring
  have aSquare (j : ι) (hj : j ∈ s) : a j ^ 2 ≤ e * v j := by
    have vt : v j * |t| ≤ b := by
      calc
        _ ≤ b ^ 2 * |t| := mul_le_mul_of_nonneg_right (vSmall j hj) (abs_nonneg _)
        _ = (|t| * b) * b := by ring
        _ ≤ (1 / 4) * b := mul_le_mul_of_nonneg_right tSmall bNonneg
        _ ≤ _ := by linarith
    calc
      _ = (v j * |t|) * (v j * |t| ^ 3 / 4) := by
        dsimp [a]
        rw [← sq_abs t]
        ring
      _ ≤ b * (v j * |t| ^ 3 / 4) :=
        mul_le_mul_of_nonneg_right vt (div_nonneg (mul_nonneg (vNonneg j hj)
          (pow_nonneg (abs_nonneg _) 3)) (by norm_num))
      _ ≤ e * v j := by
        dsimp [e]
        nlinarith [mul_nonneg (mul_nonneg bNonneg (vNonneg j hj)) (pow_nonneg (abs_nonneg t) 3)]
  have fdamp (j : ι) (hj : j ∈ s) : ‖f j‖ ≤ Real.exp (-(a j / 2)) :=
    damped_surrogate (aSmall j hj) (eSmall j hj) (taylor j hj)
  have gdamp (j : ι) (hj : j ∈ s) : ‖g j‖ ≤ Real.exp (-(a j / 2)) := by
    dsimp [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [aNonneg j hj])
  have difference (j : ι) (hj : j ∈ s) : ‖f j - g j‖ ≤ 2 * e * v j := by
    have bound := surrogate_exp_error (f j) (aNonneg j hj) (aSmall j hj) (taylor j hj)
    dsimp [g]
    linarith [aSquare j hj]
  have all := damped_prod_sub_le_sum s f g (fun j => a j / 2) (D := 1)
    (fun j hj => by linarith [aSmall j hj]) fdamp gdamp
  have product_g : (∏ j ∈ s, g j) = (Real.exp (-(t ^ 2 * ∑ j ∈ s, v j) / 2) : ℝ) := by
    dsimp [g]
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    simp only [a, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have scale_sum : ∑ j ∈ s, a j / 2 = t ^ 2 * (∑ j ∈ s, v j) / 4 := by
    simp only [a, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← product_g]
  rw [scale_sum] at all
  refine all.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hsum := Finset.sum_le_sum difference
  simpa only [← Finset.mul_sum, e, mul_assoc] using hsum

end Erdos312FourierLowFreq

end

section

/- Gaussian comparison for the actual finite sampling law at low frequencies. -/

namespace Erdos312FourierLawLowFreq

open Erdos312FourierMoments Erdos312FourierLaw Erdos312FourierTaylor
open scoped BigOperators

theorem averaged_marginal_taylor (n r : ℕ) {θ b t : ℝ} (hn : 0 < n)
    (hθ₀ : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) (hw : sample n r ≤ b) (ht : |t| * b ≤ 1 / 4) :
    ‖phaseSum (Finset.range (r + 1)) (weight r θ)
      (fun k => t * (sample n k - center n r θ)) -
      ((1 - variance n r θ * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤ |t| ^ 3 * b * variance n r θ := by
  let s := Finset.range (r + 1)
  let p := weight r θ
  let x (k : ℕ) := sample n k - center n r θ
  have hθ₁ : θ ≤ 1 := hθhalf.trans (by norm_num)
  have hzero : ∑ k ∈ s, p k * (t * x k) = 0 := by
    calc
      _ = ∑ k ∈ s, t * (p k * x k) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← Finset.mul_sum, centered_weight_sum n r θ hn, mul_zero]
  have hsmall (k : ℕ) (hk : k ∈ s) : |t * x k| ≤ 1 := by
    rw [abs_mul]
    have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact (mul_le_mul_of_nonneg_left
      ((centered_sample_abs_le_width n r k θ hθ₀ hθ₁ hk').trans hw) (abs_nonneg t)).trans
      (ht.trans (by norm_num))
  have hsq : (∑ k ∈ s, p k * (t * x k) ^ 2) = variance n r θ * t ^ 2 := by
    calc
      _ = ∑ k ∈ s, t ^ 2 * (p k * (x k) ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        dsimp only [s, p, x]
        rw [← Finset.mul_sum, thinned_eq_sum, ← variance, mul_comm]
  have hcube : (∑ k ∈ s, p k * |t * x k| ^ 3) = |t| ^ 3 * thirdMoment n r θ := by
    calc
      _ = ∑ k ∈ s, |t| ^ 3 * (p k * |x k| ^ 3) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul, mul_pow]
        ring
      _ = _ := by
        dsimp only [s, p, x]
        rw [← Finset.mul_sum, thinned_eq_sum, ← thirdMoment]
  have hv : 0 ≤ variance n r θ :=
    (by positivity : 0 ≤ θ * sample n r ^ 2 / 8).trans (marginal_variance_bounds n r θ hn hθ₀ hθhalf).1
  have h := averaged_taylor s p (fun k => t * x k)
    (fun k _ => weight_nonneg r k θ hθ₀ hθ₁) (weight_sum r θ) hzero hsmall
  rw [hsq, hcube] at h
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  refine h.trans ?_
  calc
    _ ≤ |t| ^ 3 * (sample n r * variance n r θ) :=
      mul_le_mul_of_nonneg_left (third_le_width_mul_variance n r θ hθ₀ hθ₁) (by positivity)
    _ ≤ |t| ^ 3 * (b * variance n r θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hv) (by positivity)
    _ = _ := by ring

theorem centered_law_gaussian_error (denominators : Finset ℕ) {ell : ℝ} (hell : 0 < ell)
    (hn : ∀ n ∈ denominators, 2 * ell ≤ n) (hsize : 8 * ell ≤ denominators.card)
    {t : ℝ} (ht : |t| ≤ ell / 4) :
    let v := ∑ n ∈ denominators, variance n (copyLimit ell n) (thinning denominators ell)
    ‖(∑ k ∈ outcomes denominators ell, (jointWeight denominators ell k : ℂ) *
      Complex.exp (Complex.I * ((t * (outcomeMass denominators k - 1) : ℝ) : ℂ))) -
      (Real.exp (-(t ^ 2 * v) / 2) : ℝ)‖ ≤
      2 * Real.exp 1 * |t| ^ 3 * v / ell * Real.exp (-(v * t ^ 2) / 4) := by
  dsimp only
  rw [centered_characteristic_factorization denominators hell hn hsize t]
  let θ := thinning denominators ell
  let b := ell⁻¹
  let v (n : ℕ) := variance n (copyLimit ell n) θ
  let f (n : ℕ) := phaseSum (Finset.range (copyLimit ell n + 1)) (weight (copyLimit ell n) θ)
    (fun k => t * (sample n k - center n (copyLimit ell n) θ))
  obtain ⟨_, hθ, hθhalf, _, _⟩ := sampling_parameters denominators hell hn hsize
  have ht' : |t| * b ≤ 1 / 4 := by
    change |t| * ell⁻¹ ≤ 1 / 4
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hell).mpr (by linarith)
  have hpoint (n : ℕ) (hnm : n ∈ denominators) : 0 ≤ v n ∧ v n ≤ b ^ 2 ∧
      ‖f n - ((1 - v n * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤ |t| ^ 3 * b * v n := by
    have hnpos : 0 < n := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * ell).trans_le (hn n hnm)
    have hw := (copyLimit_width_bounds hell (hn n hnm)).2.2
    obtain ⟨hvLower, hvUpper⟩ := marginal_variance_bounds n (copyLimit ell n) θ hnpos hθ.le hθhalf
    have hw0 : 0 ≤ sample n (copyLimit ell n) := by unfold sample; positivity
    have hs : sample n (copyLimit ell n) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hw0 hw 2
    refine ⟨(by positivity : 0 ≤ θ * sample n (copyLimit ell n) ^ 2 / 8).trans hvLower, ?_,
      averaged_marginal_taylor n (copyLimit ell n) hnpos hθ.le hθhalf hw ht'⟩
    calc
      v n ≤ θ * sample n (copyLimit ell n) ^ 2 := hvUpper
      _ ≤ 1 * sample n (copyLimit ell n) ^ 2 :=
        mul_le_mul_of_nonneg_right (hθhalf.trans (by norm_num)) (sq_nonneg _)
      _ = sample n (copyLimit ell n) ^ 2 := one_mul _
      _ ≤ b ^ 2 := hs
  have h := Erdos312FourierLowFreq.gaussian_product_error denominators f v (b := b) (t := t)
    (by dsimp [b]; positivity) ht' (fun n hn => (hpoint n hn).1)
    (fun n hn => (hpoint n hn).2.1) (fun n hn => (hpoint n hn).2.2)
  refine h.trans_eq ?_
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  dsimp only [b, v, θ]
  rw [mul_comm (t ^ 2), div_eq_mul_inv]
  ring


end Erdos312FourierLawLowFreq

end

section

/- The finite sampling law as a measure of total mass one. -/

namespace Erdos312FourierLawMeasure

open Erdos312FourierMoments Erdos312FourierLaw Erdos312FourierBump MeasureTheory
open scoped BigOperators ENNReal

noncomputable def samplingMeasure (denominators : Finset ℕ) (ell : ℝ) : Measure ℝ :=
  ∑ k ∈ outcomes denominators ell,
    ENNReal.ofReal (jointWeight denominators ell k) • Measure.dirac (outcomeMass denominators k)

theorem samplingMeasure_isProbability (denominators : Finset ℕ) (ell : ℝ)
    (h₀ : 0 ≤ thinning denominators ell) (h₁ : thinning denominators ell ≤ 1) :
    IsProbabilityMeasure (samplingMeasure denominators ell) := by
  constructor
  rw [samplingMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => joint_weight_nonneg denominators ell k h₀ h₁),
    joint_weight_sum, ENNReal.ofReal_one]

theorem integral_samplingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (denominators : Finset ℕ) (ell : ℝ)
    (h₀ : 0 ≤ thinning denominators ell) (h₁ : thinning denominators ell ≤ 1) (f : ℝ → E) :
    (∫ z, f z ∂(samplingMeasure denominators ell)) =
      ∑ k ∈ outcomes denominators ell, jointWeight denominators ell k • f (outcomeMass denominators k) := by
  unfold samplingMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (joint_weight_nonneg denominators ell k h₀ h₁)]
  · intro k _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem centeredChar_samplingMeasure (denominators : Finset ℕ) (ell : ℝ)
    (h₀ : 0 ≤ thinning denominators ell) (h₁ : thinning denominators ell ≤ 1) (t : ℝ) :
    centeredChar (samplingMeasure denominators ell) t =
      ∑ k ∈ outcomes denominators ell, (jointWeight denominators ell k : ℂ) *
        Complex.exp (Complex.I * ((t * (outcomeMass denominators k - 1) : ℝ) : ℂ)) := by
  rw [centeredChar, integral_samplingMeasure denominators ell h₀ h₁]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.real_smul, centeredPhase]
  congr 2
  push_cast
  ring

theorem exists_subsum_of_positive_integral (A : Multiset ℕ) (denominators : Finset ℕ)
    {ell : ℝ} (hell : 0 < ell) (hn : ∀ n ∈ denominators, 2 * ell ≤ n)
    (hm : ∀ n ∈ denominators, ell⁻¹ ≤ sample n (A.count n)) (hsize : 8 * ell ≤ denominators.card)
    (test : ℝ → ℝ) (hpos : 0 < ∫ z, test z ∂(samplingMeasure denominators ell)) :
    ∃ S ≤ A, 0 < test (Erdos312Composite.mass S) := by
  obtain ⟨_, hθ, hHalf, _, _⟩ := sampling_parameters denominators hell hn hsize
  rw [integral_samplingMeasure denominators ell hθ.le (hHalf.trans (by norm_num))] at hpos
  exact exists_subsum_of_positive_weighted_test A denominators hell hn hm hsize test
    (by simpa only [smul_eq_mul] using hpos)

theorem exists_subsum_of_positive_scaled_bump (A : Multiset ℕ) (denominators : Finset ℕ)
    {ell N : ℝ} (hell : 0 < ell) (hN : 0 < N) (hn : ∀ n ∈ denominators, 2 * ell ≤ n)
    (hm : ∀ n ∈ denominators, ell⁻¹ ≤ sample n (A.count n)) (hsize : 8 * ell ≤ denominators.card)
    (hpos : 0 < ∫ z, Erdos312FourierBump.bump (N * (z - 1)) ∂(samplingMeasure denominators ell)) :
    ∃ S ≤ A, 1 - N⁻¹ < Erdos312Composite.mass S ∧ Erdos312Composite.mass S < 1 := by
  obtain ⟨S, hSA, hS⟩ := exists_subsum_of_positive_integral A denominators hell hn hm hsize
    (fun z => Erdos312FourierBump.bump (N * (z - 1))) hpos
  exact ⟨S, hSA, (Erdos312FourierBump.scaled_bump_pos_iff hN).1 hS⟩


end Erdos312FourierLawMeasure

end

section

/- The interval group estimate for the stable-composite reciprocal-sum reduction. -/

namespace Erdos312Composite

open Finset MeasureTheory ProbabilityTheory
open Erdos312FourierGroupSetup Erdos312FourierError Erdos312FourierBump
open Erdos312FourierIntervalEstimate Erdos312FourierMoments Erdos312FourierLaw
open Erdos312FourierLawLowFreq Erdos312FourierLawMeasure

theorem interval_groups :
    ∃ B W : ℝ, 0 < B ∧ 0 < W ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      (∀ n ∈ A, (n : ℝ) < N) →
      (∀ S ≤ A, mass S ≤ 1 → mass S ≤ 1 - N⁻¹) → hasGroupWindows A N B W := by
  classical
  let η : ℝ := 1 / 4
  have ηPos : 0 < η := by norm_num [η]
  let error : ℝ := 8192 * Real.exp 1 + 1056 / η + 32
  obtain ⟨L₀, L₀Big, positive⟩ := positive_bump_expectation_of_gaussian_error
    (a := 1 / 16) (b := 4) (by norm_num) (by norm_num) error
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B, W, BBounds, WPos, high⟩ := exists_centered_high_frequency_constants η
    (L₀ / Real.log 2) ηPos (by norm_num [η])
  have BBig : 2 ≤ B := (le_max_left _ _).trans BBounds
  have BPos : 0 < B := by linarith
  refine ⟨12 * B, W, by positivity, WPos, fun N NBig A cutoff noGap i => ?_⟩
  let L := max (Real.log N) (groupRatio i)⁻¹
  let ℓ := samplingScale N B i
  have ℓEq : ℓ = B * L := rfl
  have LBig : Real.log 2 ≤ L :=
    (Real.log_le_log (by norm_num) NBig.le).trans (le_max_left _ _)
  have ℓBig : L₀ ≤ ℓ := by
    rw [ℓEq]
    calc
      L₀ = (L₀ / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ log2Pos.ne').symm
      _ ≤ B * Real.log 2 :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans BBounds) log2Pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left LBig BPos.le
  have ℓOne : 1 ≤ ℓ := L₀Big.trans ℓBig
  have ℓPos := zero_lt_one.trans_le ℓOne
  by_contra! tooMany
  have fail (a : ℝ) : 12 * B * (L + (resonantNumbers A N W a i).card) < (groupedSupport A i).card :=
    tooMany a
  let d := retainedDenominators A i ℓ
  obtain ⟨hSize, hResonance⟩ := retained_size_and_resonance_bound (groupedSupport A i)
    (fun a => (resonantNumbers A N W a i).card) B L (by linarith) (by simpa [ℓEq] using ℓOne) fail
  have size : 8 * ℓ ≤ (d.card : ℝ) := by simpa only [d, retainedDenominators, ℓEq] using hSize
  have resonance : ∀ a : ℝ, ((resonantNumbers A N W a i).card : ℝ) ≤ (d.card : ℝ) / 2 :=
    fun a => by simpa only [d, retainedDenominators, ℓEq] using hResonance a
  have nRange (n : ℕ) (hn : n ∈ d) : n ∈ groupedSupport A i ∧ 2 * ℓ ≤ (n : ℝ) :=
    Finset.mem_filter.mp hn
  have nLower (n : ℕ) (hn : n ∈ d) : 2 * ℓ ≤ (n : ℝ) := (nRange n hn).2
  have ℓCutoff : 2 * ℓ < N := by
    have nonempty : d.Nonempty := Finset.card_pos.mp (by exact_mod_cast (by positivity : 0 < 8 * ℓ).trans_le size)
    obtain ⟨n, hn⟩ := nonempty
    exact (nLower n hn).trans_lt (cutoff n (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (nRange n hn).1).1))
  have rPos : 0 < groupRatio i := by dsimp [groupRatio]; positivity
  have ℓRatio : 2 * (groupRatio i)⁻¹ ≤ ℓ := by
    rw [ℓEq]
    exact mul_le_mul BBig (le_max_right _ _) (inv_nonneg.mpr rPos.le) BPos.le
  have invRatio : ℓ⁻¹ ≤ groupRatio i / 2 := by
    have h := (inv_le_inv₀ ℓPos (by positivity : 0 < 2 * (groupRatio i)⁻¹)).2 ℓRatio
    simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv] using h
  have weights (n : ℕ) (hn : n ∈ d) : ℓ⁻¹ ≤ sample n (A.count n) :=
    invRatio.trans (groupRatio_lower (nRange n hn).1).le
  obtain ⟨_, θPos, θHalf, _, _⟩ := sampling_parameters d ℓPos nLower size
  have θLe : thinning d ℓ ≤ 1 := θHalf.trans (by norm_num)
  let μ := samplingMeasure d ℓ
  let _ : IsProbabilityMeasure μ := samplingMeasure_isProbability d ℓ θPos.le θLe
  let V := ∑ n ∈ d, variance n (copyLimit ℓ n) (thinning d ℓ)
  obtain ⟨VLow, VHigh⟩ := total_variance d ℓPos nLower size
  have VPos : 0 < V := (inv_pos.mpr (by positivity : 0 < 16 * ℓ)).trans_le VLow
  let v : NNReal := ⟨V, VPos.le⟩
  have middle (t : ℝ) (ht : η * ℓ < |t|) (hN : |t| ≤ N ^ 3) :
      ‖centeredChar μ t‖ ≤ (N ^ 2)⁻¹ := by
    rw [centeredChar_samplingMeasure d ℓ θPos.le θLe]
    exact high A i N t (by linarith) cutoff size resonance ht.le hN
  have low (t : ℝ) (ht : |t| ≤ η * ℓ) :
      ‖centeredChar μ t - gaussian V t‖ ≤ envelope ℓ V t := by
    rw [centeredChar_samplingMeasure d ℓ θPos.le θLe]
    have hsmall : |t| ≤ ℓ / 4 := by dsimp [η] at ht; linarith
    have hh := centered_law_gaussian_error d ℓPos nLower size hsmall
    have gEqual : -(t ^ 2 * V) / 2 = -(V * t ^ 2 / 2) := by ring
    have eEqual : 2 * Real.exp 1 * |t| ^ 3 * V / ℓ * Real.exp (-(V * t ^ 2) / 4) =
        envelope ℓ V t := by dsimp [envelope]; ring_nf
    change ‖(_ : ℂ) - ((Real.exp (-(t ^ 2 * V) / 2) : ℝ) : ℂ)‖ ≤ _ at hh
    rw [gEqual, eEqual] at hh
    exact hh
  have gaussianEq (t : ℝ) : gaussian V t = (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) := by
    unfold gaussian
    congr 2
    change -(V * t ^ 2 / 2) = -V * t ^ 2 / 2
    ring
  have integrable : Integrable (fun t : ℝ => bumpFourier (t / N) * (centeredChar μ t - gaussian V t)) := by
    have hμ := integrable_fourier_expectation_integrand (show 0 < N by linarith) μ
    have hg := integrable_fourier_expectation_integrand (show 0 < N by linarith) (gaussianReal 1 v)
    apply (hμ.sub hg).congr
    filter_upwards [] with t
    change bumpFourier (t / N) * centeredChar μ t - bumpFourier (t / N) * centeredChar (gaussianReal 1 v) t =
      bumpFourier (t / N) * (centeredChar μ t - gaussian V t)
    rw [centeredChar_gaussianReal_one, gaussianEq, mul_sub]
  have estimate := integral_frequency_error_bound bumpFourier (centeredChar μ)
    (by linarith : 1 ≤ N) ℓOne ηPos VLow norm_bumpFourier_le
    (norm_centeredChar_le_one μ) low middle integrable
  have VLow' : (1 / 16 : ℝ) / ℓ ≤ (v : ℝ) := by
    change (1 / 16 : ℝ) / ℓ ≤ V
    convert VLow using 1
    field_simp
  have positiveTest := positive ℓ N ℓBig ℓCutoff μ v VLow' VHigh (by
    simp_rw [← gaussianEq]
    exact estimate)
  obtain ⟨S, hSA, hlo, hhi⟩ := exists_subsum_of_positive_scaled_bump A d ℓPos
    (by linarith : 0 < N) nLower weights size positiveTest
  exact (not_lt_of_ge (noGap S hSA hhi.le)) hlo

end Erdos312Composite

end

section

/- The arithmetic theorem instantiated at the exact staged reduction. -/

namespace Erdos312Composite

theorem exact_arithmetic_target : OMA.R_Erdos312_erdos_312_R1_H2_R1.H2 := by
  classical
  intro B W BPos WPos
  obtain ⟨C, CNonneg, bound⟩ := arithmetic_bound B W BPos WPos.le
  refine ⟨C, CNonneg, fun δ δPos δHalf A composite stable cutoff groups => ?_⟩
  apply bound δ δPos δHalf A composite stable cutoff
  intro i
  obtain ⟨a, ha⟩ := groups i
  refine ⟨a, ?_⟩
  have numbers : resonantNumbers A δ⁻¹ W a i = (groupedSupport A i).filter (fun n =>
      ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ (δ⁻¹) ^ 3 ∧ a ≤ t ∧
        (t : ℝ) ≤ a + groupLength W (Real.log δ⁻¹) i ∧ n ∣ t) := by
    ext n
    rw [mem_resonantNumbers, Finset.mem_filter]
  rw [numbers]
  unfold groupedSupport groupLength groupRatio
  convert ha using 1

end Erdos312Composite

end

section

/- Assemble the complete stable-composite unit-fraction estimate. -/

namespace Erdos312Composite

theorem exact_fourier_target : OMA.R_Erdos312_erdos_312_R1_H2_R1.H1 := by
  classical
  obtain ⟨B, W, BPos, WPos, groups⟩ := interval_groups
  refine ⟨B, W, BPos, WPos, fun δ δPos δHalf A hA hGap i => ?_⟩
  have NBig : (2 : ℝ) < δ⁻¹ := by
    simpa using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) δPos).2 δHalf
  have noGap (S : Multiset ℕ) (hSA : S ≤ A) (hs : mass S ≤ 1) : mass S ≤ 1 - (δ⁻¹)⁻¹ := by
    rw [inv_inv]
    exact hGap S hSA hs
  obtain ⟨a, ha⟩ := groups δ⁻¹ NBig A (fun n hn => (hA n hn).2) noGap i
  refine ⟨a, ?_⟩
  have numbers : resonantNumbers A δ⁻¹ W a i = (groupedSupport A i).filter (fun n =>
      ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ (δ⁻¹) ^ 3 ∧ a ≤ t ∧
        (t : ℝ) ≤ a + groupLength W (Real.log δ⁻¹) i ∧ n ∣ t) := by
    ext n
    rw [mem_resonantNumbers, Finset.mem_filter]
  rw [numbers] at ha
  unfold groupedSupport groupLength groupRatio at ha
  convert ha using 1

theorem stable_composite_solution : OMA.R_Erdos312_erdos_312_R1.H2 :=
  OMA.R_Erdos312_erdos_312_R1_H2_R1.main exact_fourier_target exact_arithmetic_target

end Erdos312Composite

end

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1.H2 :=
  Erdos312Composite.stable_composite_solution
