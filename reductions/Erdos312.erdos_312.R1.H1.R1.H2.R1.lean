import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1
import Mathlib

-- Reduction Erdos312.erdos_312.R1.H1.R1.H2.R1 of step Erdos312.erdos_312.R1.H1.R1.H2
-- Credit: @liuyd07
-- The parent sparse/dense reduction is by @JoakimMunkhammar.
-- The preprocessing proof uses the Fourier comparison in Korsky, arXiv:2607.04157v2, §5.

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R1

open scoped BigOperators

/-- Remove at most logarithmic reciprocal mass to retain only medium-sized heavy primes. -/
def H1 : Prop :=
  let mass (A : Multiset ℕ) := (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
  ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
    (∀ p ∈ A, p.Prime ∧ A.count p < p ∧ (p : ℝ) < N) →
    (∀ S ≤ A, mass S ≤ 1 → mass S ≤ 1 - N⁻¹) →
    let x := Real.log N
    ∃ H ≤ A,
      (∀ p ∈ H, p.Prime ∧ H.count p < p ∧ (p : ℝ) < N ∧ x * Real.log x < (p : ℝ) ∧
        Real.sqrt p * Real.log p < (H.count p : ℝ) ∧ Real.log p / x < (H.count p : ℝ) / p ∧
        Real.log p < max 1 ((x ^ 2 * Real.log (Real.exp 1 + x)) ^ (1 / 3 : ℝ))) ∧
      (∀ S ≤ H, mass S ≤ 1 → mass S ≤ 1 - N⁻¹) ∧
      (∑ p ∈ H.toFinset, Real.log p) ≤ D * x ^ 2 ∧ mass A ≤ mass H + D * x

/-- Bound the residual mass for primes at most x squared. -/
def H2 : Prop :=
  let mass (A : Multiset ℕ) := (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ H : Multiset ℕ,
    let x := Real.log N
    (∀ p ∈ H, p.Prime ∧ H.count p < p ∧ (p : ℝ) < N ∧ x * Real.log x < (p : ℝ) ∧
      Real.sqrt p * Real.log p < (H.count p : ℝ) ∧ Real.log p / x < (H.count p : ℝ) / p ∧
      Real.log p < max 1 ((x ^ 2 * Real.log (Real.exp 1 + x)) ^ (1 / 3 : ℝ))) →
    (∀ p ∈ H, (p : ℝ) ≤ x ^ 2) →
    (∀ S ≤ H, mass S ≤ 1 → mass S ≤ 1 - N⁻¹) →
    (∑ p ∈ H.toFinset, Real.log p) ≤ D * x ^ 2 → mass H ≤ C * x

/-- Bound the residual mass for primes above x squared and below the cutoff. -/
def H3 : Prop :=
  let mass (A : Multiset ℕ) := (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ H : Multiset ℕ,
    let x := Real.log N
    (∀ p ∈ H, p.Prime ∧ H.count p < p ∧ (p : ℝ) < N ∧ x * Real.log x < (p : ℝ) ∧
      Real.sqrt p * Real.log p < (H.count p : ℝ) ∧ Real.log p / x < (H.count p : ℝ) / p ∧
      Real.log p < max 1 ((x ^ 2 * Real.log (Real.exp 1 + x)) ^ (1 / 3 : ℝ))) →
    (∀ p ∈ H, x ^ 2 < (p : ℝ)) →
    (∀ S ≤ H, mass S ≤ 1 → mass S ≤ 1 - N⁻¹) →
    (∑ p ∈ H.toFinset, Real.log p) ≤ D * x ^ 2 → mass H ≤ C * x

private theorem exists_best_subsum (mass : Multiset ℕ → ℝ) (hZero : mass 0 = 0) (A : Multiset ℕ) :
    ∃ S ≤ A, mass S ≤ 1 ∧ ∀ T ≤ A, mass T ≤ 1 → mass T ≤ mass S := by
  classical
  let good := A.powerset.toFinset.filter fun S => mass S ≤ 1
  have hGood : (0 : Multiset ℕ) ∈ good := by simp [good, Multiset.mem_powerset, hZero]
  let masses := good.image mass
  have hne : masses.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, hGood, hZero⟩⟩
  obtain ⟨S, hS, hBest⟩ := Finset.mem_image.mp (Finset.max'_mem masses hne)
  obtain ⟨hSA, hOne⟩ : S ≤ A ∧ mass S ≤ 1 := by simpa [good, Multiset.mem_powerset] using hS
  refine ⟨S, hSA, hOne, fun T hTA hT => ?_⟩
  rw [hBest]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨T, by simpa [good, Multiset.mem_powerset] using And.intro hTA hT, rfl⟩)

theorem main : H1 → H2 → H3 → OMA.R_Erdos312_erdos_312_R1_H1_R1.H2 := by
  classical
  intro trim lower upper
  obtain ⟨D, hD, trim⟩ := trim
  obtain ⟨C₁, hC₁, lower⟩ := lower D hD
  obtain ⟨C₂, hC₂, upper⟩ := upper D hD
  let mass (A : Multiset ℕ) := (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
  have hZero : mass 0 = 0 := by simp [mass]
  have hAdd (A B : Multiset ℕ) : mass (A + B) = mass A + mass B := by simp [mass]
  have inverse (N : ℝ) (hN : 2 < N) (A : Multiset ℕ)
      (hA : ∀ p ∈ A, p.Prime ∧ A.count p < p ∧ (p : ℝ) < N)
      (hGap : ∀ S ≤ A, mass S ≤ 1 → mass S ≤ 1 - N⁻¹) :
      mass A ≤ (D + C₁ + C₂) * Real.log N := by
    obtain ⟨H, _, hH, hGapH, hLog, hMass⟩ := trim N hN A hA hGap
    let x := Real.log N
    let small (p : ℕ) := (p : ℝ) ≤ x ^ 2
    have inherit (P : ℕ → Prop) [DecidablePred P] (p : ℕ) (hp : p ∈ H.filter P) :
        p.Prime ∧ (H.filter P).count p < p ∧ (p : ℝ) < N ∧ x * Real.log x < (p : ℝ) ∧
        Real.sqrt p * Real.log p < ((H.filter P).count p : ℝ) ∧
        Real.log p / x < ((H.filter P).count p : ℝ) / p ∧
        Real.log p < max 1 ((x ^ 2 * Real.log (Real.exp 1 + x)) ^ (1 / 3 : ℝ)) := by
      obtain ⟨hpH, hpP⟩ := Multiset.mem_filter.mp hp
      rw [Multiset.count_filter_of_pos (p := P) (a := p) hpP]
      exact hH p hpH
    have log_part (P : ℕ → Prop) [DecidablePred P] :
        (∑ p ∈ (H.filter P).toFinset, Real.log p) ≤ D * x ^ 2 := by
      have hs : (H.filter P).toFinset ⊆ H.toFinset := fun _ hp =>
        Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)).1
      exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => Real.log_natCast_nonneg p)).trans hLog
    have part_gap (P : ℕ → Prop) [DecidablePred P] (S : Multiset ℕ) (hS : S ≤ H.filter P)
        (hOne : mass S ≤ 1) : mass S ≤ 1 - N⁻¹ :=
      hGapH S (hS.trans (Multiset.filter_le _ _)) hOne
    have h₁ := lower N hN (H.filter small) (inherit small)
      (fun _ hp => (Multiset.mem_filter.mp hp).2) (part_gap small) (log_part small)
    have h₂ := upper N hN (H.filter fun p => ¬small p) (inherit (fun p => ¬small p))
      (fun _ hp => lt_of_not_ge (Multiset.mem_filter.mp hp).2)
      (part_gap (fun p => ¬small p)) (log_part (fun p => ¬small p))
    have hSplit : mass (H.filter small) + mass (H.filter fun p => ¬small p) = mass H := by
      rw [← hAdd, Multiset.filter_add_not]
    change mass A ≤ (D + C₁ + C₂) * x
    rw [add_mul, add_mul]
    linarith only [hMass, hSplit, h₁, h₂]
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let W := D + C₁ + C₂ + (Real.log 2)⁻¹
  have hW : 0 < W := add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr hLog2)
  refine ⟨W⁻¹, inv_pos.mpr hW, fun K hK A hPrime hStable _ hMass => ?_⟩
  obtain ⟨S, hSA, hS, hMax⟩ := exists_best_subsum mass hZero A
  change K < mass A at hMass
  change ∃ T ≤ A, 1 - Real.exp (-(W⁻¹ * K)) < mass T ∧ mass T ≤ 1
  refine ⟨S, hSA, ?_, hS⟩
  by_cases hOne : mass S = 1
  · linarith [Real.exp_pos (-(W⁻¹ * K))]
  let δ := 1 - mass S
  let B := A - S
  have hδ : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hS hOne)
  have hBA : B ≤ A := Multiset.sub_le_self _ _
  have hTot : mass B + mass S = mass A := by rw [← hAdd, Multiset.sub_add_cancel hSA]
  have hBNe : B ≠ 0 := by
    intro hz
    rw [hz, hZero, zero_add] at hTot
    linarith only [hTot, hS, hK, hMass]
  have hLimit (p : ℕ) (hp : p ∈ B) : (p : ℝ) < δ⁻¹ := by
    have hpA := Multiset.mem_of_le hBA hp
    have hSingle : ({p} : Multiset ℕ) ≤ B := Multiset.singleton_le.mpr hp
    have hS' : ({p} : Multiset ℕ) + S ≤ A := by
      have h : ({p} : Multiset ℕ) + S ≤ B + S := Multiset.add_le_add_right hSingle
      simpa only [B, Multiset.sub_add_cancel hSA] using h
    have hpPos : (0 : ℝ) < p := by exact_mod_cast (hPrime p hpA).pos
    have hRecip : δ < (p : ℝ)⁻¹ := by
      by_contra! h
      have hMass' : mass (({p} : Multiset ℕ) + S) = (p : ℝ)⁻¹ + mass S := by rw [hAdd]; simp [mass]
      have hOne' : mass (({p} : Multiset ℕ) + S) ≤ 1 := by
        change (p : ℝ)⁻¹ ≤ 1 - mass S at h
        linarith only [hMass', h]
      have hBest := hMax _ hS' hOne'
      linarith only [hBest, hMass', inv_pos.mpr hpPos]
    simpa using (inv_lt_inv₀ (inv_pos.mpr hpPos) hδ).mpr hRecip
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hBNe
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast (hPrime p (Multiset.mem_of_le hBA hp)).two_le
  have hN : 2 < δ⁻¹ := hpTwo.trans_lt (hLimit p hp)
  have hInv := inverse δ⁻¹ hN B (by
    intro p hp
    have hpA := Multiset.mem_of_le hBA hp
    have hP := hPrime p hpA
    exact ⟨hP, (Multiset.count_le_of_le p hBA).trans_lt (hStable p hpA p hP (dvd_refl p)), hLimit p hp⟩)
    (fun T hTB hT => by simpa [δ] using hMax T (hTB.trans hBA) hT)
  have hAbsorb : 1 ≤ (Real.log 2)⁻¹ * Real.log δ⁻¹ := by
    rw [← inv_mul_cancel₀ hLog2.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hN.le) (inv_nonneg.mpr hLog2.le)
  have hHead : K < W * Real.log δ⁻¹ := by dsimp [W]; rw [add_mul]; linarith only [hInv, hAbsorb, hS, hTot, hMass]
  have hMargin : W⁻¹ * K < Real.log δ⁻¹ := by
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ hW).mpr (by simpa only [mul_comm] using hHead)
  have hExp := Real.exp_lt_exp.mpr (neg_lt_neg hMargin)
  rw [Real.log_inv, neg_neg, Real.exp_log hδ] at hExp
  change 1 - mass S < _ at hExp
  linarith only [hExp]

end OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R1
