import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1_H2_R1
import Mathlib

/-! The preprocessing step for high-multiplicity prime denominators in Erdős Problem 312. -/

-- Credit: @liuyd07
-- The random reciprocal subsum and Fourier comparison follow Korsky, arXiv:2607.04157v2, Section 5.
-- A CRT exceptional-frequency count and a smaller resonance window bound the large prime tail.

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

namespace Erdos312WeightedPrime

open Erdos312Composite

def stablePrimes (A : Multiset ℕ) : Prop :=
  ∀ p ∈ A, p.Prime ∧ A.count p < p

theorem stablePrimes_of_le {T A : Multiset ℕ} (hTA : T ≤ A) (hA : stablePrimes A) :
    stablePrimes T := by
  intro p hp
  obtain ⟨hPrime, hCount⟩ := hA p (Multiset.mem_of_le hTA hp)
  exact ⟨hPrime, (Multiset.count_le_of_le p hTA).trans_lt hCount⟩

theorem prime_cutoff {A S : Multiset ℕ} (hSA : S ≤ A) (hA : stablePrimes A)
    (hS : ∀ T ≤ A, mass T ≤ 1 → mass T ≤ mass S) (hδ : 0 < 1 - mass S) :
    ∀ p ∈ A - S, (p : ℝ) < (1 - mass S)⁻¹ := by
  intro p hp
  have hsingleton : ({p} : Multiset ℕ) ≤ A - S := Multiset.singleton_le.mpr hp
  have hT : ({p} : Multiset ℕ) + S ≤ (A - S) + S := Multiset.add_le_add_right hsingleton
  have hadd : ({p} : Multiset ℕ) + S ≤ A := by
    simpa only [Multiset.sub_add_cancel hSA] using hT
  have hpPos : (0 : ℝ) < p := by
    exact_mod_cast (hA p (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp)).1.pos
  have hrecip : 1 - mass S < (p : ℝ)⁻¹ := by
    by_contra! h
    have htotal : mass (({p} : Multiset ℕ) + S) ≤ 1 := by
      simp only [mass_add, mass_singleton]
      linarith
    have hnonpos := hS _ hadd htotal
    simp only [mass_add, mass_singleton] at hnonpos
    linarith [inv_pos.mpr hpPos]
  simpa using (inv_lt_inv₀ (inv_pos.mpr hpPos) hδ).mpr hrecip

theorem exponential_of_prime_interval_bound {P : Multiset ℕ → Prop}
    (hereditary : ∀ ⦃T A : Multiset ℕ⦄, T ≤ A → P A → P T)
    (estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → P A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
      mass A ≤ C * Real.log N) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
      stablePrimes A → P A → K < mass A →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 := by
  obtain ⟨C, hC, bound⟩ := estimate
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := C + (Real.log 2)⁻¹
  have hD : 0 < D := add_pos_of_nonneg_of_pos hC (inv_pos.mpr hLogTwo)
  refine ⟨D⁻¹, inv_pos.mpr hD, fun K hK A hStable hExtra hMass => ?_⟩
  obtain ⟨S, hSA, hS, hMax⟩ := exists_maximal_subsum A
  refine ⟨S, hSA, ?_, hS⟩
  by_cases hExact : mass S = 1
  · linarith [Real.exp_pos (-(D⁻¹ * K))]
  let δ := 1 - mass S
  let B := A - S
  have hδ : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hS hExact)
  have hBA : B ≤ A := Multiset.sub_le_self _ _
  have hStableB := stablePrimes_of_le hBA hStable
  have hAdd : mass B + mass S = mass A := by rw [← mass_add, Multiset.sub_add_cancel hSA]
  have hNe : B ≠ 0 := by
    intro heq
    rw [heq, mass_zero, zero_add] at hAdd
    linarith only [hAdd, hS, hK, hMass]
  have hCut := prime_cutoff hSA hStable hMax hδ
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hNe
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast (hStableB p hp).1.two_le
  have hN : 2 < δ⁻¹ := hpTwo.trans_lt (hCut p hp)
  have hGap : gap B (δ⁻¹)⁻¹ := by
    intro T hTB hT
    simpa [δ] using hMax T (hTB.trans hBA) hT
  have hBound := bound δ⁻¹ hN B hStableB (hereditary hBA hExtra) hCut hGap
  have hOne : 1 ≤ (Real.log 2)⁻¹ * Real.log δ⁻¹ := by
    rw [← inv_mul_cancel₀ hLogTwo.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hN.le) (inv_nonneg.mpr hLogTwo.le)
  have hHead : K < D * Real.log δ⁻¹ := by
    dsimp [D]
    rw [add_mul]
    linarith only [hBound, hOne, hS, hAdd, hMass]
  have hMargin : D⁻¹ * K < Real.log δ⁻¹ := by
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ hD).mpr (by simpa only [mul_comm] using hHead)
  have hExp := Real.exp_lt_exp.mpr (neg_lt_neg hMargin)
  rw [Real.log_inv, neg_neg, Real.exp_log hδ] at hExp
  change 1 - mass S < _ at hExp
  linarith only [hExp]

end Erdos312WeightedPrime

end

section

open scoped BigOperators

namespace Erdos312WeightedPrime

noncomputable def cappedMass (A : Multiset ℕ) (cap : ℕ → ℝ) : ℝ :=
  ∑ p ∈ A.toFinset, min ((A.count p : ℝ) / p) (cap p)

theorem cappedMass_mono_cap (A : Multiset ℕ) {cap cap' : ℕ → ℝ}
    (hcap : ∀ p ∈ A, cap p ≤ cap' p) : cappedMass A cap ≤ cappedMass A cap' :=
  Finset.sum_le_sum fun p hp => min_le_min le_rfl (hcap p (Multiset.mem_toFinset.mp hp))

private theorem min_sub_min_le {u v c : ℝ} (hv : v ≤ u) : min u c - min v c ≤ u - v := by
  calc
    _ ≤ |min u c - min v c| := le_abs_self _
    _ ≤ max |u - v| |c - c| := abs_min_sub_min_le_max _ _ _ _
    _ = _ := by rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr hv), max_eq_left (sub_nonneg.mpr hv)]

/-- Deleting a submultiset loses at most its uncapped reciprocal mass. -/
theorem cappedMass_tsub_loss (A S : Multiset ℕ) (hSA : S ≤ A) (cap : ℕ → ℝ)
    (hcap : ∀ p ∈ A, 0 ≤ cap p) :
    cappedMass A cap ≤ cappedMass (A - S) cap + (S.map fun p : ℕ => (p : ℝ)⁻¹).sum := by
  classical
  let B := A - S
  have hBA : B ≤ A := Multiset.sub_le_self _ _
  have hB_support : B.toFinset ⊆ A.toFinset := fun p hp =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le hBA (Multiset.mem_toFinset.mp hp))
  have hS_support : S.toFinset ⊆ A.toFinset := fun p hp =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le hSA (Multiset.mem_toFinset.mp hp))
  have hB : (∑ p ∈ A.toFinset, min ((B.count p : ℝ) / p) (cap p)) = cappedMass B cap := by
    unfold cappedMass
    symm
    apply Finset.sum_subset hB_support
    intro p hp hnp
    have hnp' : p ∉ B := fun h => hnp (Multiset.mem_toFinset.mpr h)
    rw [Multiset.count_eq_zero_of_notMem hnp', Nat.cast_zero, zero_div,
      min_eq_left (hcap p (Multiset.mem_toFinset.mp hp))]
  have hS : (∑ p ∈ A.toFinset, (S.count p : ℝ) / p) = (S.map fun p : ℕ => (p : ℝ)⁻¹).sum := by
    calc
      _ = ∑ p ∈ S.toFinset, (S.count p : ℝ) / p := by
        symm
        apply Finset.sum_subset hS_support
        intro p _ hnp
        have hnp' : p ∉ S := fun h => hnp (Multiset.mem_toFinset.mpr h)
        rw [Multiset.count_eq_zero_of_notMem hnp', Nat.cast_zero, zero_div]
      _ = _ := by
        simpa only [nsmul_eq_mul, div_eq_mul_inv] using
          (Finset.sum_multiset_map_count S (fun p : ℕ => (p : ℝ)⁻¹)).symm
  have hpoint (p : ℕ) : min ((A.count p : ℝ) / p) (cap p) ≤
      min ((B.count p : ℝ) / p) (cap p) + (S.count p : ℝ) / p := by
    have hcount : B.count p + S.count p = A.count p := by
      rw [show B = A - S by rfl, Multiset.count_sub, Nat.sub_add_cancel (Multiset.count_le_of_le p hSA)]
    have hreal : (B.count p : ℝ) + S.count p = A.count p := by exact_mod_cast hcount
    have hweight : (B.count p : ℝ) / p + (S.count p : ℝ) / p = (A.count p : ℝ) / p := by
      rw [← add_div, hreal]
    have hnonneg : 0 ≤ (S.count p : ℝ) / p := by positivity
    have hmin := min_sub_min_le (c := cap p) (show (B.count p : ℝ) / p ≤ (A.count p : ℝ) / p by
      linarith only [hweight, hnonneg])
    linarith only [hmin, hweight]
  unfold cappedMass at ⊢
  change (∑ p ∈ A.toFinset, min ((A.count p : ℝ) / p) (cap p)) ≤
    cappedMass B cap + (S.map fun p : ℕ => (p : ℝ)⁻¹).sum
  calc
    _ ≤ ∑ p ∈ A.toFinset, (min ((B.count p : ℝ) / p) (cap p) + (S.count p : ℝ) / p) :=
      Finset.sum_le_sum fun p _ => hpoint p
    _ = _ := by rw [Finset.sum_add_distrib, hB, hS]

end Erdos312WeightedPrime

end

section

/-! Uniqueness of stable prime digits, even modulo integer reciprocal mass. -/

namespace Erdos312PrimeUniqueness

open Finset

theorem prime_digits_unique (s : Finset ℕ) (prime : ∀ p ∈ s, p.Prime)
    (a b : ℕ → ℕ) (ha : ∀ p ∈ s, a p < p) (hb : ∀ p ∈ s, b p < p) (m : ℕ)
    (massEq : (∑ p ∈ s, (a p : ℝ) / p) = m + ∑ p ∈ s, (b p : ℝ) / p) :
    (∀ p ∈ s, a p = b p) ∧ m = 0 := by
  classical
  let P := ∏ p ∈ s, p
  let Q (p : ℕ) := ∏ r ∈ s.erase p, r
  have product_eq (p : ℕ) (hp : p ∈ s) : p * Q p = P := Finset.mul_prod_erase s id hp
  have clear (f : ℕ → ℕ) : ((∑ p ∈ s, f p * Q p : ℕ) : ℝ) =
      (∑ p ∈ s, (f p : ℝ) / p) * P := by
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have product_real : (p : ℝ) * (Q p : ℝ) = P := by exact_mod_cast product_eq p hp
    have pPos : (0 : ℝ) < p := by exact_mod_cast (prime p hp).pos
    rw [← product_real]
    field_simp
  have numerator : (∑ p ∈ s, a p * Q p) = m * P + ∑ p ∈ s, b p * Q p := by
    exact_mod_cast (calc
      ((∑ p ∈ s, a p * Q p : ℕ) : ℝ) = (∑ p ∈ s, (a p : ℝ) / p) * P := clear a
      _ = (m : ℝ) * P + (∑ p ∈ s, (b p : ℝ) / p) * P := by rw [massEq, add_mul]
      _ = (m : ℝ) * P + ((∑ p ∈ s, b p * Q p : ℕ) : ℝ) := by rw [clear b])
  have digits (p : ℕ) (hp : p ∈ s) : a p = b p := by
    have pp := prime p hp
    have notDiv : ¬ p ∣ Q p := by
      intro hdvd
      obtain ⟨r, hr, hpr⟩ := (pp.prime.dvd_finsetProd_iff id).1 hdvd
      rcases (Nat.dvd_prime (prime r (Finset.mem_of_mem_erase hr))).1 hpr with h | h
      · exact pp.ne_one h
      · exact (Finset.mem_erase.mp hr).1 h.symm
    have rest (f : ℕ → ℕ) : p ∣ ∑ r ∈ s.erase p, f r * Q r := by
      apply Finset.dvd_sum
      intro r hr
      have hpr : p ∈ s.erase r := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1.symm, hp⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpr) _
    have pick (f : ℕ → ℕ) : (∑ r ∈ s, f r * Q r) ≡ f p * Q p [MOD p] := by
      rw [← Finset.sum_erase_add s (fun r => f r * Q r) hp]
      simpa using (rest f).modEq_zero_nat.add (Nat.ModEq.refl (f p * Q p))
    have shift : p ∣ m * P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) _
    have sum_equiv : (∑ r ∈ s, a r * Q r) ≡ ∑ r ∈ s, b r * Q r [MOD p] := by
      rw [numerator]
      simpa using shift.modEq_zero_nat.add (Nat.ModEq.refl (∑ r ∈ s, b r * Q r))
    have picked := (pick a).symm.trans (sum_equiv.trans (pick b))
    exact (Nat.ModEq.cancel_right_of_coprime (pp.coprime_iff_not_dvd.mpr notDiv) picked).eq_of_lt_of_lt
      (ha p hp) (hb p hp)
  refine ⟨digits, ?_⟩
  have hSame : (∑ p ∈ s, (a p : ℝ) / p) = ∑ p ∈ s, (b p : ℝ) / p := by
    exact Finset.sum_congr rfl fun p hp => by rw [digits p hp]
  rw [hSame] at massEq
  exact_mod_cast (show (m : ℝ) = 0 by linarith)

theorem stable_prime_mass_not_one (A : Multiset ℕ) (prime : ∀ p ∈ A, p.Prime)
    (stable : ∀ p ∈ A, A.count p < p) :
    (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≠ 1 := by
  intro eq
  have hEq : (∑ p ∈ A.toFinset, (A.count p : ℝ) / p) = 1 := by
    rw [← eq]
    simpa only [nsmul_eq_mul, div_eq_mul_inv] using
      (Finset.sum_multiset_map_count A (fun p : ℕ => (p : ℝ)⁻¹)).symm
  have falseEq := (prime_digits_unique A.toFinset
    (fun p hp => prime p (Multiset.mem_toFinset.mp hp)) A.count (fun _ => 0)
    (fun p hp => stable p (Multiset.mem_toFinset.mp hp))
    (fun p hp => (prime p (Multiset.mem_toFinset.mp hp)).pos) 1
    (by simpa using hEq)).2
  omega

end Erdos312PrimeUniqueness

end

section

namespace Erdos312WeightedPrime

open Finset Erdos312Composite

noncomputable def logCap (a x : ℝ) (p : ℕ) : ℝ := a * Real.log p / x

def cappedIntervalEstimate (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
    stablePrimes A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
      cappedMass A (logCap a (Real.log N)) ≤ C * Real.log N

theorem cappedMass_le_mass (A : Multiset ℕ) (cap : ℕ → ℝ) :
    cappedMass A cap ≤ mass A := by
  unfold cappedMass mass
  calc
    _ ≤ ∑ p ∈ A.toFinset, (A.count p : ℝ) / p := Finset.sum_le_sum fun p _ => min_le_left _ _
    _ = _ := by
      simpa only [nsmul_eq_mul, div_eq_mul_inv] using
        (Finset.sum_multiset_map_count A (fun p : ℕ => (p : ℝ)⁻¹)).symm

/-- A logarithmic bound on capped mass in all inverse instances implies the
exponential approximation for inputs whose capped mass is a fixed fraction of the scale. -/
theorem exponential_of_capped_interval_estimate {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ)
    (hBound : cappedIntervalEstimate a) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 2 / ρ ≤ K → ∀ A : Multiset ℕ,
      stablePrimes A → ρ * K ≤ cappedMass A (logCap a K) →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 := by
  obtain ⟨C, hC, bound⟩ := hBound
  let c := min 1 (ρ / (4 * (C + 1)))
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨c, hc, fun K hK A hA hcap => ?_⟩
  have hKPos : 0 < K := (by positivity : 0 < 2 / ρ).trans_le hK
  have hKMass : 2 ≤ ρ * K := by rw [mul_comm]; exact (div_le_iff₀ hρ).mp hK
  obtain ⟨S, hSA, hS, hMax⟩ := exists_maximal_subsum A
  refine ⟨S, hSA, ?_, hS⟩
  have hStableS := stablePrimes_of_le hSA hA
  have hNe : mass S ≠ 1 := Erdos312PrimeUniqueness.stable_prime_mass_not_one S
    (fun p hp => (hStableS p hp).1) (fun p hp => (hStableS p hp).2)
  let δ := 1 - mass S
  have hδ : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hS hNe)
  let N := δ⁻¹
  let x := Real.log N
  let B := A - S
  have hBA : B ≤ A := Multiset.sub_le_self _ _
  have hStableB := stablePrimes_of_le hBA hA
  have hBNe : B ≠ 0 := by
    intro hz
    have hAdd : mass B + mass S = mass A := by rw [← mass_add, Multiset.sub_add_cancel hSA]
    rw [hz, mass_zero, zero_add] at hAdd
    linarith only [hAdd, hS, hKMass, hcap, cappedMass_le_mass A (logCap a K)]
  have hCut : ∀ p ∈ B, (p : ℝ) < N := prime_cutoff hSA hA hMax hδ
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hBNe
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast (hStableB p hp).1.two_le
  have hN := hpTwo.trans_lt (hCut p hp)
  have hx : 0 < x := Real.log_pos (by linarith)
  have hgap : gap B N⁻¹ := by
    intro T hTB hT
    simpa [N, δ] using hMax T (hTB.trans hBA) hT
  have hMass := bound N hN B hStableB hCut hgap
  have hMargin : c * K < x := by
    by_contra! hle
    have hxK : x ≤ K := hle.trans (by
      simpa using mul_le_mul_of_nonneg_right (show c ≤ 1 from min_le_left _ _) hKPos.le)
    have hNum (q : ℕ) (hq : q ∈ A) : 0 ≤ a * Real.log q := mul_nonneg ha
      (Real.log_nonneg (by exact_mod_cast (hA q hq).1.one_lt.le))
    have hLoss := cappedMass_tsub_loss A S hSA (logCap a K)
      (fun q hq => div_nonneg (hNum q hq) hKPos.le)
    have hMono := cappedMass_mono_cap B (cap := logCap a K) (cap' := logCap a x)
      (fun q hq => div_le_div_of_nonneg_left (hNum q (Multiset.mem_of_le hBA hq)) hx hxK)
    have hCmargin : C * x ≤ ρ * K / 4 := by
      have hSmall := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp
        (show c ≤ ρ / (4 * (C + 1)) from min_le_right _ _)
      have hSmall' : 4 * (C * c) ≤ ρ := by nlinarith only [hSmall, hc.le]
      calc
        C * x ≤ C * (c * K) := mul_le_mul_of_nonneg_left hle hC
        _ = (4 * (C * c) * K) / 4 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSmall' hKPos.le) (by norm_num)
    change cappedMass B (logCap a x) ≤ C * x at hMass
    change cappedMass A (logCap a K) ≤ cappedMass B (logCap a K) + mass S at hLoss
    linarith only [hcap, hKMass, hS, hLoss, hMono, hMass, hCmargin]
  have hExp := Real.exp_lt_exp.mpr (neg_lt_neg hMargin)
  change Real.exp (-Real.log δ⁻¹) < _ at hExp
  rw [Real.log_inv, neg_neg, Real.exp_log hδ] at hExp
  change 1 - mass S < _ at hExp
  linarith

end Erdos312WeightedPrime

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

def hasGroupWindows (A : Multiset ℕ) (N B W : ℝ) : Prop :=
  ∀ i : ℕ, ∃ a : ℝ, ((groupedSupport A i).card : ℝ) ≤
    B * (max (Real.log N) (groupRatio i)⁻¹ + (resonantNumbers A N W a i).card)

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

/-! An integrable majorant for the three ranges in the Fourier comparison. -/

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

/-! Single-factor Fourier bounds for Korsky's inequality (5.6). -/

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

/-! Deterministic Fourier decay from a finite window of nonresonant denominators. -/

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

/-! The finite sampling laws and moment bounds in Korsky, §5.1.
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

/-! The joint finite sampling law and its character factorization in Korsky, §5.1. -/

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

/-! High-frequency decay from the interval-resonance condition in the staged reduction. -/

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

/-! Quantitative comparison between small-frequency products and a Gaussian. -/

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

/-! Gaussian comparison for the actual finite sampling law at low frequencies. -/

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

/-! The finite sampling law as a measure of total mass one. -/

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

/-! The interval group estimate for the stable-composite reciprocal-sum reduction. -/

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

namespace Erdos312WeightedPrime

open Finset Erdos312Composite Erdos312CofactorWindow

theorem prime_resonance_card (A : Multiset ℕ) {N W : ℝ} (hN : 1 ≤ N) (hW : 0 ≤ W)
    (hp : ∀ p ∈ A, p.Prime) (a : ℝ) (i : ℕ) :
    ((resonantNumbers A N W a i).card : ℝ) ≤
      (1 + groupLength W (Real.log N) i) * (3 * Real.log N / Real.log 2) := by
  let width := groupLength W (Real.log N) i
  let I := intervalIntegers N a (a + width)
  have hI (n : ℕ) (hn : n ∈ I) : 0 < n ∧ (n : ℝ) ≤ N ^ 3 ∧ a ≤ n ∧ (n : ℝ) ≤ a + width :=
    mem_intervalIntegers.mp hn
  have hsub : resonantNumbers A N W a i ⊆ eligiblePrimes I 1 2 := by
    intro p hres
    obtain ⟨hpg, n, hn0, hnN, hnL, hnU, hdvd⟩ := mem_resonantNumbers.mp hres
    have hprime := hp p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hpg).1)
    apply (mem_eligiblePrimes (by decide) (fun n hn => (hI n hn).1)).mpr
    exact ⟨hprime, hprime.two_le, n, mem_intervalIntegers.mpr ⟨hn0, hnN, hnL, hnU⟩, by simpa using hdvd⟩
  have hwidth : 0 ≤ width := mul_nonneg hW (Real.sqrt_nonneg _)
  have hCount := cofactor_interval_count_cube I 1 2 N a (a + width) (by decide) (by decide)
    hN (by linarith) (fun n hn => ⟨(hI n hn).1, (hI n hn).2.1⟩) (fun n hn => (hI n hn).2.2)
  rw [add_sub_cancel_left] at hCount
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by simpa using hCount)

/-- In the absence of a near-one sum, primes with small individual reciprocal mass
have at most logarithmic total mass. -/
theorem prime_light_mass_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      (∀ p ∈ A, p.Prime ∧ (p : ℝ) < N ∧ A.count p < p ∧ (A.count p : ℝ) / p ≤ (Real.log N)⁻¹) →
      gap A N⁻¹ → mass A ≤ C * Real.log N := by
  classical
  obtain ⟨B, W, hB, hW, groups⟩ := interval_groups
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * B / Real.log 2 + B * (3 / Real.log 2) * (4 / Real.log 2 + 8 * W),
    by positivity, ?_⟩
  intro N hN A hA hgap
  let x := Real.log N
  let w (p : ℕ) := (A.count p : ℝ) / p
  let I := Finset.range ⌈x / Real.log 2⌉₊
  let J := I.filter fun i => (groupedSupport A i).Nonempty
  have hxBig : Real.log 2 ≤ x := Real.log_le_log (by norm_num) hN.le
  have hx : 0 < x := log2Pos.trans_le hxBig
  have hStable : stable A := by
    intro p hp r hr hdiv
    rcases (Nat.dvd_prime (hA p hp).1).mp hdiv with h | h
    · exact (hr.ne_one h).elim
    · simpa [h] using (hA p hp).2.2.1
  have hm : mass A = ∑ i ∈ J, ∑ p ∈ groupedSupport A i, w p := by
    have hSplit := mass_as_grouped_sum A (inv_pos.mpr (by linarith : 0 < N))
      (fun p hp => ⟨(hA p hp).1.two_le, by simpa using (hA p hp).2.1⟩) hStable
    rw [inv_inv] at hSplit
    change mass A = ∑ i ∈ I, ∑ p ∈ groupedSupport A i, w p at hSplit
    rw [hSplit]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hEmpty : groupedSupport A i = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      exact fun hne => hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
    simp [hEmpty]
  have hJCard : (J.card : ℝ) ≤ 2 * (x / Real.log 2) := by
    have hI : (I.card : ℝ) ≤ 2 * (x / Real.log 2) := by
      have hone : 1 ≤ x / Real.log 2 := (le_div_iff₀ log2Pos).2 (by simpa using hxBig)
      have hceil := (Nat.ceil_lt_add_one (div_nonneg hx.le log2Pos.le)).le
      simp only [I, Finset.card_range]
      linarith
    exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hI
  have hα (i : ℕ) : 0 < groupRatio i := by unfold groupRatio; positivity
  have hαx (i : ℕ) (hi : i ∈ J) : groupRatio i / 2 < x⁻¹ := by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
    have hpA := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1
    exact (groupRatio_lower hp).trans_le (hA p hpA).2.2.2
  have hMul (i : ℕ) (hi : i ∈ J) : groupRatio i * x ≤ 2 := by
    have hdiv : groupRatio i / 2 < 1 / x := by rw [one_div]; exact hαx i hi
    have := (lt_div_iff₀ hx).mp hdiv
    linarith
  have hCap (i : ℕ) (hi : i ∈ J) : groupRatio i ≤ 2 / x :=
    (le_div_iff₀ hx).mpr (hMul i hi)
  choose a ha using groups N hN A (fun p hp => (hA p hp).2.1) hgap
  let count (i : ℕ) : ℝ := (resonantNumbers A N W (a i) i).card
  have hLocal (i : ℕ) (hi : i ∈ J) : count i ≤
      (3 * x / Real.log 2) * (1 + (W * Real.sqrt (2 * x)) / (1 * Real.sqrt (groupRatio i))) := by
    have hCount := prime_resonance_card A (by linarith : 1 ≤ N) hW.le (fun p hp => (hA p hp).1) (a i) i
    have hWidth := window_width_le (hα i) hx hW.le (hαx i hi)
    change groupLength W x i ≤ _ at hWidth
    calc
      count i ≤ (1 + groupLength W x i) * (3 * x / Real.log 2) := hCount
      _ ≤ _ := by rw [mul_comm, one_mul]; exact mul_le_mul_of_nonneg_left (add_le_add_right hWidth 1) (by positivity)
  have weighted := sum_weighted_groups J count (cap := 2 / x) (factor := 3 * x / Real.log 2)
    (width := W * Real.sqrt (2 * x)) (q := 1) (by positivity) (by positivity) (by positivity) (by norm_num)
    hCap hLocal
  have hRoot : Real.sqrt (2 * x) * Real.sqrt (2 / x) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show (2 * x * (2 / x) : ℝ) = 2 ^ 2 by field_simp [hx.ne'],
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hWgt : ∑ i ∈ J, groupRatio i * count i ≤ (3 * x / Real.log 2) * (4 / Real.log 2 + 8 * W) := by
    have invBound : 4 / x ≤ 4 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num) log2Pos hxBig
    calc
      _ ≤ (3 * x / Real.log 2) * (2 * (2 / x) + ((W * Real.sqrt (2 * x)) / 1) * (4 * Real.sqrt (2 / x))) := weighted
      _ = (3 * x / Real.log 2) * (4 / x + 8 * W) := by
        congr 1
        calc
          _ = 4 / x + 4 * W * (Real.sqrt (2 * x) * Real.sqrt (2 / x)) := by ring
          _ = _ := by rw [hRoot]; ring
      _ ≤ (3 * x / Real.log 2) * (4 / Real.log 2 + 8 * W) := by gcongr
  have hGroup (i : ℕ) (hi : i ∈ J) :
      ∑ p ∈ groupedSupport A i, w p ≤ 2 * B + B * (groupRatio i * count i) := by
    have hMax : groupRatio i * max x (groupRatio i)⁻¹ ≤ 2 := by
      rw [mul_max_of_nonneg _ _ (hα i).le, mul_inv_cancel₀ (hα i).ne']
      exact max_le (hMul i hi) (by norm_num)
    calc
      _ ≤ ∑ _p ∈ groupedSupport A i, groupRatio i :=
        Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.2
      _ = groupRatio i * ((groupedSupport A i).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ groupRatio i * (B * (max x (groupRatio i)⁻¹ + count i)) :=
        mul_le_mul_of_nonneg_left (ha i) (hα i).le
      _ = B * (groupRatio i * max x (groupRatio i)⁻¹) + B * (groupRatio i * count i) := by ring
      _ ≤ _ := add_le_add (by rw [mul_comm 2 B]; exact mul_le_mul_of_nonneg_left hMax hB.le) le_rfl
  rw [hm]
  calc
    _ ≤ ∑ i ∈ J, (2 * B + B * (groupRatio i * count i)) := Finset.sum_le_sum hGroup
    _ = 2 * B * (J.card : ℝ) + B * ∑ i ∈ J, groupRatio i * count i := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, Finset.mul_sum, mul_comm, mul_assoc]
    _ ≤ 2 * B * (2 * (x / Real.log 2)) + B * ((3 * x / Real.log 2) * (4 / Real.log 2 + 8 * W)) := by gcongr
    _ = _ := by change _ = (4 * B / Real.log 2 + B * (3 / Real.log 2) * (4 / Real.log 2 + 8 * W)) * x; ring

end Erdos312WeightedPrime

end

section

namespace Erdos312WeightedPrime

open Finset Erdos312Composite

private theorem cappedMass_filter_split (A : Multiset ℕ) (cap : ℕ → ℝ)
    (s : ℕ → Prop) [DecidablePred s] :
    cappedMass A cap = cappedMass (A.filter s) cap + cappedMass (A.filter fun p => ¬s p) cap := by
  unfold cappedMass
  simp only [Multiset.toFinset_filter]
  rw [← Finset.sum_filter_add_sum_filter_not A.toFinset s
    (fun p => min ((A.count p : ℝ) / p) (cap p))]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Multiset.count_filter_of_pos (p := s) (a := p) (Finset.mem_filter.mp hp).2]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Multiset.count_filter_of_pos (p := fun q => ¬s q) (a := p) (Finset.mem_filter.mp hp).2]

private theorem cappedMass_of_small_primes (A : Multiset ℕ) (cap : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hA : stablePrimes A) (hSmall : ∀ p ∈ A, (p : ℝ) < L) : cappedMass A cap ≤ L + 1 := by
  have hsub : A.toFinset ⊆ Finset.range ⌈L⌉₊ := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (hSmall p (Multiset.mem_toFinset.mp hp)))
  unfold cappedMass
  calc
    _ ≤ ∑ _p ∈ A.toFinset, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpP, hpStable⟩ := hA p (Multiset.mem_toFinset.mp hp)
      have hPos : (0 : ℝ) < p := by exact_mod_cast hpP.pos
      exact (min_le_left _ _).trans ((div_le_one hPos).mpr (Nat.cast_le.mpr hpStable.le))
    _ = (A.toFinset.card : ℝ) := by simp
    _ ≤ (⌈L⌉₊ : ℝ) := Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)
    _ ≤ L + 1 := (Nat.ceil_lt_add_one hL).le

/-- The Fourier estimate on the retained primes suffices for the original capped mass,
because small denominators and light weights each cost at most logarithmic mass. -/
theorem capped_interval_of_retained {a B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (retained : ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
      (∀ p ∈ A, 2 * (B * Real.log N) ≤ (p : ℝ) ∧ (B * Real.log N)⁻¹ ≤ (A.count p : ℝ) / p) →
      cappedMass A (logCap a (Real.log N)) ≤ C * Real.log N) : cappedIntervalEstimate a := by
  classical
  obtain ⟨Cl, hCl, lightBound⟩ := prime_light_mass_bound
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBPos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨2 * B + (Real.log 2)⁻¹ + Cl + C, by positivity, ?_⟩
  intro N hN A hA hCut hGap
  let x := Real.log N
  let ell := B * x
  let cap := logCap a x
  let small (p : ℕ) := (p : ℝ) < 2 * ell
  let light (p : ℕ) := (A.count p : ℝ) / p < ell⁻¹
  let U := A.filter small
  let V := A.filter (fun p => ¬small p)
  let L := V.filter light
  let H := V.filter (fun p => ¬light p)
  have hxBig : Real.log 2 ≤ x := Real.log_le_log (by norm_num) hN.le
  have hx := log2Pos.trans_le hxBig
  have hxEll : x ≤ ell := by simpa [ell] using mul_le_mul_of_nonneg_right hB hx.le
  have hInv : ell⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (hx.trans_le hxEll) hx).mpr hxEll
  have hUA : U ≤ A := Multiset.filter_le _ _
  have hVA : V ≤ A := Multiset.filter_le _ _
  have hLA : L ≤ A := (Multiset.filter_le _ _).trans hVA
  have hHA : H ≤ A := (Multiset.filter_le _ _).trans hVA
  have hSmall : cappedMass U cap ≤ 2 * ell + 1 :=
    cappedMass_of_small_primes U cap (by dsimp [ell]; positivity) (stablePrimes_of_le hUA hA)
      (fun p hp => (Multiset.mem_filter.mp hp).2)
  have hL : cappedMass L cap ≤ Cl * x := by
    apply (cappedMass_le_mass L cap).trans
    apply lightBound N hN L
    · intro p hp
      have hpA := Multiset.mem_of_le hLA hp
      obtain ⟨hPrime, hCount⟩ := stablePrimes_of_le hLA hA p hp
      have hpLight : light p := (Multiset.mem_filter.mp hp).2
      have hWeight : (L.count p : ℝ) / p ≤ (A.count p : ℝ) / p :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Multiset.count_le_of_le p hLA)) (Nat.cast_nonneg _)
      exact ⟨hPrime, hCut p hpA, hCount, hWeight.trans (hpLight.le.trans hInv)⟩
    · exact fun S hSL hS => hGap S (hSL.trans hLA) hS
  have hH : cappedMass H cap ≤ C * x := by
    apply retained N hN H (stablePrimes_of_le hHA hA)
      (fun p hp => hCut p (Multiset.mem_of_le hHA hp)) (fun S hSH hS => hGap S (hSH.trans hHA) hS)
    intro p hp
    obtain ⟨hpV, hpHeavy⟩ := Multiset.mem_filter.mp hp
    have hpLarge := (Multiset.mem_filter.mp hpV).2
    have hCount : H.count p = A.count p := by
      dsimp [H, V]
      rw [Multiset.count_filter_of_pos (p := fun q => ¬light q) (a := p) hpHeavy,
        Multiset.count_filter_of_pos (p := fun q => ¬small q) (a := p) hpLarge]
    constructor
    · exact le_of_not_gt hpLarge
    · rw [hCount]
      exact le_of_not_gt hpHeavy
  have hOne : 1 ≤ (Real.log 2)⁻¹ * x := by
    rw [← inv_mul_cancel₀ log2Pos.ne']
    exact mul_le_mul_of_nonneg_left hxBig (inv_nonneg.mpr log2Pos.le)
  change cappedMass A cap ≤ _
  rw [cappedMass_filter_split A cap small, cappedMass_filter_split V cap light]
  change cappedMass U cap + (cappedMass L cap + cappedMass H cap) ≤ _
  change _ ≤ (2 * B + (Real.log 2)⁻¹ + Cl + C) * x
  rw [add_mul, add_mul, add_mul]
  dsimp [ell] at hSmall
  linarith only [hSmall, hL, hH, hOne]

end Erdos312WeightedPrime

end

section

open scoped BigOperators

namespace Erdos312WeightedPrime

theorem prime_divisor_log_budget {q : ℕ} (hq : 0 < q) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ q) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log q := by
  have hsubset : S ⊆ q.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2, hq.ne'⟩
  have hprod : (∏ p ∈ S, p) ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsubset).trans (Nat.prod_primeFactors_dvd q)
  have hle : (∏ p ∈ S, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq hprod
  have hpos (p : ℕ) (hp : p ∈ S) : (0 : ℝ) < p := by exact_mod_cast (hS p hp).1.pos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  exact Real.log_le_log (Finset.prod_pos hpos) hle

theorem prime_divisor_weight_budget {q : ℕ} (hq : 0 < q) {S : Finset ℕ} {w : ℕ → ℝ}
    {x A : ℝ} (hx : 0 < x) (hA : 0 ≤ A) (hq' : (q : ℝ) ≤ Real.exp (3 * x))
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ q) (hw : ∀ p ∈ S, w p ≤ A * Real.log (p : ℝ) / x) :
    ∑ p ∈ S, w p ≤ 3 * A := by
  have hlog : Real.log q ≤ 3 * x := by
    rw [← Real.log_exp (3 * x)]
    exact Real.log_le_log (by exact_mod_cast hq) hq'
  calc
    _ ≤ ∑ p ∈ S, A * Real.log (p : ℝ) / x := Finset.sum_le_sum hw
    _ = A * (∑ p ∈ S, Real.log (p : ℝ)) / x := by rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ A * (3 * x) / x := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((prime_divisor_log_budget hq hS).trans hlog) hA) hx.le
    _ = _ := by field_simp [hx.ne']

private theorem sum_biUnion_le {ι α : Type*} [DecidableEq α] (U : Finset ι)
    (S : ι → Finset α) (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∑ p ∈ U.biUnion S, w p ≤ ∑ q ∈ U, ∑ p ∈ S q, w p := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert q U hq ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hq]
    calc
      _ ≤ (∑ p ∈ S q ∪ U.biUnion S, w p) + (∑ p ∈ S q ∩ U.biUnion S, w p) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hw p)
      _ = (∑ p ∈ S q, w p) + ∑ p ∈ U.biUnion S, w p := Finset.sum_union_inter
      _ ≤ _ := add_le_add le_rfl ih

/-- A short window of integers can carry only bounded resonant mass at linear logarithmic weights. -/
theorem prime_window_weight_budget (W S : Finset ℕ) (w : ℕ → ℝ) {x A : ℝ}
    (hx : 0 < x) (hA : 0 ≤ A) (hW : ∀ q ∈ W, 0 < q ∧ (q : ℝ) ≤ Real.exp (3 * x))
    (hS : ∀ p ∈ S, p.Prime) (hw₀ : ∀ p, 0 ≤ w p) (hw : ∀ p ∈ S, w p ≤ A * Real.log p / x) :
    ∑ p ∈ W.biUnion (fun q => S.filter (· ∣ q)), w p ≤ (W.card : ℝ) * (3 * A) := by
  calc
    _ ≤ ∑ q ∈ W, ∑ p ∈ S.filter (· ∣ q), w p := sum_biUnion_le W _ w hw₀
    _ ≤ ∑ _q ∈ W, 3 * A := by
      apply Finset.sum_le_sum
      intro q hq
      apply prime_divisor_weight_budget (hW q hq).1 hx hA (hW q hq).2
      · intro p hp
        obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp hp
        exact ⟨hS p hpS, hdiv⟩
      · exact fun p hp => hw p (Finset.mem_filter.mp hp).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

noncomputable def activation {ι : Type*} (S : Finset ι) (w r : ι → ℝ) (p : ι) : ℝ :=
    (2 / (∑ q ∈ S, w q * r q)) * w p

/-- Use activation proportional to the weight so that far-resonant weight controls Fourier decay. -/
theorem activation_bounds {ι : Type*} (S : Finset ι) (w r : ι → ℝ) {ell : ℝ}
    (hell : 0 < ell) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (hr : ∀ p ∈ S, 1 / (2 * ell) ≤ r p ∧ r p ≤ 1 / ell)
    (hM : 8 * ell ≤ ∑ p ∈ S, w p) :
    (∀ p ∈ S, 0 ≤ activation S w r p ∧ activation S w r p ≤ 1 / 2) ∧
    (∑ p ∈ S, activation S w r p * r p) / 2 = 1 ∧
    2 * ell ≤ ∑ p ∈ S, activation S w r p ∧
    (∑ p ∈ S, activation S w r p) ≤ 4 * ell ∧
    ∀ F : Finset ι, (∑ p ∈ S, w p) / 2 ≤ ∑ p ∈ F, w p →
      ell ≤ ∑ p ∈ F, activation S w r p := by
  let D : ℝ := ∑ p ∈ S, w p * r p
  let K : ℝ := 2 / D
  let θ := activation S w r
  have hD : (∑ p ∈ S, w p) / (2 * ell) ≤ D := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by simpa only [one_div] using (hr p hp).1) (hw p hp).1
  have hD₄ : 4 ≤ D := (show 4 ≤ (∑ p ∈ S, w p) / (2 * ell) from
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hM])).trans hD
  have hD₀ : 0 < D := by linarith only [hD₄]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKmax : K ≤ 1 / 2 := by
    change 2 / D ≤ 1 / 2
    exact (div_le_iff₀ hD₀).mpr (by linarith only [hD₄])
  have hθ (p : ι) (hp : p ∈ S) : 0 ≤ θ p ∧ θ p ≤ 1 / 2 := by
    change 0 ≤ K * w p ∧ K * w p ≤ 1 / 2
    exact ⟨mul_nonneg hK (hw p hp).1, (mul_le_of_le_one_right hK (hw p hp).2).trans hKmax⟩
  have hθR : ∑ p ∈ S, θ p * r p = 2 := by
    calc
      _ = ∑ p ∈ S, K * (w p * r p) := by
        apply Finset.sum_congr rfl
        intro p _
        exact mul_assoc K (w p) (r p)
      _ = K * D := by rw [← Finset.mul_sum]
      _ = 2 := div_mul_cancel₀ _ hD₀.ne'
  have hlo : 2 * ell ≤ ∑ p ∈ S, θ p := by
    have h := calc
      2 = ∑ p ∈ S, θ p * r p := hθR.symm
      _ ≤ ∑ p ∈ S, θ p * (1 / ell) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hr p hp).2 (hθ p hp).1
      _ = (∑ p ∈ S, θ p) / ell := by rw [← Finset.sum_mul, mul_one_div]
    exact (le_div_iff₀ hell).mp h
  have hhi : (∑ p ∈ S, θ p) ≤ 4 * ell := by
    have h := calc
      (∑ p ∈ S, θ p) / (2 * ell) = ∑ p ∈ S, θ p * (1 / (2 * ell)) := by
        rw [← Finset.sum_mul, mul_one_div]
      _ ≤ ∑ p ∈ S, θ p * r p :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hr p hp).1 (hθ p hp).1
      _ = 2 := hθR
    have := (div_le_iff₀ (by positivity : 0 < 2 * ell)).mp h
    linarith only [this]
  refine ⟨hθ, by rw [hθR]; norm_num, hlo, hhi, ?_⟩
  intro F hF
  have hhalf : (∑ p ∈ S, θ p) / 2 ≤ ∑ p ∈ F, θ p := by
    change (∑ p ∈ S, K * w p) / 2 ≤ ∑ p ∈ F, K * w p
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hF hK
  linarith only [hlo, hhalf]

end Erdos312WeightedPrime

end

section

open scoped BigOperators

namespace Erdos312WeightedPrime

open Erdos312FourierFactor Erdos312FourierWindow

/-- The high-frequency factor bound with a different activation at each denominator. -/
theorem weighted_factor_product_le_exp {ι : Type*} (E G : Finset ι) (hGE : G ⊆ E)
    (r : ι → ℕ) (s θ : ι → ℝ) (δ : ℝ)
    (hθ : ∀ i ∈ E, 0 ≤ θ i ∧ θ i ≤ 1 / 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hr : ∀ i ∈ G, 1 ≤ r i) (hgap : ∀ i ∈ G, δ ≤ (r i : ℝ) * phaseDistance (s i)) :
    ‖∏ i ∈ E, factor (r i) (θ i) (s i)‖ ≤
      Real.exp (-(∑ i ∈ G, θ i) * δ ^ 2 / (162 * Real.pi ^ 2)) := by
  have hsq₁ : δ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hδ₀ zero_le_one).mpr hδ₁
  have hgood (i : ι) (hi : i ∈ G) :
      ‖factor (r i) (θ i) (s i)‖ ≤ Real.exp (-θ i * δ ^ 2 / (162 * Real.pi ^ 2)) := by
    have hsq := (sq_le_sq₀ hδ₀ (hδ₀.trans (hgap i hi))).mpr (hgap i hi)
    rw [mul_pow] at hsq
    have hθi := hθ i (hGE hi)
    calc
      _ ≤ Real.exp (-θ i * min 1 ((r i : ℝ) ^ 2 * phaseDistance (s i) ^ 2) /
          (162 * Real.pi ^ 2)) := bernoulli_phaseAverage_decay_distance _ _ _ (hr i hi) hθi.1 hθi.2
      _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left (le_min hsq₁ hsq) (neg_nonpos.mpr hθi.1)) (by positivity))
  calc
    ‖∏ i ∈ E, factor (r i) (θ i) (s i)‖ = ∏ i ∈ E, ‖factor (r i) (θ i) (s i)‖ := norm_prod _ _
    _ ≤ ∏ i ∈ G, ‖factor (r i) (θ i) (s i)‖ :=
      Finset.prod_le_prod_of_subset_of_le_one hGE (fun _ _ => norm_nonneg _)
        (fun i hi _ => factor_norm_le_one (r i) (θ i) (s i) (hθ i hi).1 (hθ i hi).2)
    _ ≤ ∏ i ∈ G, Real.exp (-θ i * δ ^ 2 / (162 * Real.pi ^ 2)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) hgood
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib]

theorem near_weight_le (E : Finset ℕ) (w : ℕ → ℝ) {N A u R : ℝ} (hN : 1 < N)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hL : 0 < u - R) (hU : u + R ≤ N ^ 3)
    (hp : ∀ p ∈ E, p.Prime) (hw₀ : ∀ p, 0 ≤ w p)
    (hw : ∀ p ∈ E, w p ≤ A * Real.log p / Real.log N) :
    ∑ p ∈ nearDenominators E u R, w p ≤ (2 * R + 1) * (3 * A) := by
  let W := Erdos312Composite.intervalIntegers N (u - R) (u + R)
  have hcover : nearDenominators E u R ⊆ W.biUnion (fun q => E.filter (· ∣ q)) := by
    intro p hnear
    obtain ⟨hpE, hdist⟩ := Finset.mem_filter.mp hnear
    obtain ⟨m, hmPos, hdiv, hmL, hmU⟩ := exists_natMultiple_in_window u R p (hp p hpE).pos hL hdist
    have hmW : m ∈ W := Erdos312Composite.mem_intervalIntegers.mpr ⟨hmPos, hmU.trans hU, hmL, hmU⟩
    exact Finset.mem_biUnion.mpr ⟨m, hmW, Finset.mem_filter.mpr ⟨hpE, hdiv⟩⟩
  have hWeq : Erdos312CofactorWindow.multiples W 1 = W := by
    ext m
    simp [Erdos312CofactorWindow.multiples]
  have hWcard : (W.card : ℝ) ≤ 2 * R + 1 := by
    have hCount := Erdos312CofactorWindow.multiple_card_le_one_plus_length W 1 (u - R) (u + R)
      (by decide) (by linarith) (fun m hm => (Erdos312Composite.mem_intervalIntegers.mp hm).2.2)
    rw [hWeq] at hCount
    norm_num only [Nat.cast_one, div_one] at hCount
    linarith only [hCount]
  have hCube : Real.exp (3 * Real.log N) = N ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hbounds (q : ℕ) (hq : q ∈ W) : 0 < q ∧ (q : ℝ) ≤ Real.exp (3 * Real.log N) := by
    rw [hCube]
    exact ⟨(Erdos312Composite.mem_intervalIntegers.mp hq).1, (Erdos312Composite.mem_intervalIntegers.mp hq).2.1⟩
  calc
    _ ≤ ∑ p ∈ W.biUnion (fun q => E.filter (· ∣ q)), w p :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => hw₀ p)
    _ ≤ (W.card : ℝ) * (3 * A) :=
      prime_window_weight_budget W E w (Real.log_pos hN) hA hbounds hp hw₀ hw
    _ ≤ _ := mul_le_mul_of_nonneg_right hWcard (by positivity)

theorem near_weight_le_of_log_lower (E : Finset ℕ) (w : ℕ → ℝ) {N L u R : ℝ} (hN : 1 < N)
    (hLogPos : 0 < L) (hR : 0 ≤ R) (hL : 0 < u - R) (hU : u + R ≤ N ^ 3)
    (hp : ∀ p ∈ E, p.Prime) (hw : ∀ p ∈ E, w p ≤ 1) (hLog : ∀ p ∈ E, L ≤ Real.log p) :
    ∑ p ∈ nearDenominators E u R, w p ≤ (2 * R + 1) * (3 * Real.log N / L) := by
  have hx := Real.log_pos hN
  have hUnit (p : ℕ) (hpE : p ∈ E) : (1 : ℝ) ≤ (Real.log N / L) * Real.log p / Real.log N := by
    rw [show (Real.log N / L) * Real.log p / Real.log N = Real.log p / L by field_simp]
    exact (one_le_div hLogPos).mpr (hLog p hpE)
  calc
    _ ≤ ∑ _p ∈ nearDenominators E u R, (1 : ℝ) :=
      Finset.sum_le_sum fun p hpNear => hw p (Finset.mem_filter.mp hpNear).1
    _ ≤ (2 * R + 1) * (3 * (Real.log N / L)) := near_weight_le E (fun _ => 1) hN
      (div_nonneg hx.le hLogPos.le) hR hL hU hp (fun _ => zero_le_one) hUnit
    _ = _ := by ring

theorem weighted_factor_decay_of_near_mass (E : Finset ℕ) (r : ℕ → ℕ) (w : ℕ → ℝ)
    {ell R t : ℝ} (hell : 0 < ell) (hR : 0 ≤ R) (hRell : R ≤ ell)
    (hpPos : ∀ p ∈ E, 0 < p) (hr : ∀ p ∈ E, 1 ≤ r p)
    (hw₀ : ∀ p, 0 ≤ w p) (hw₁ : ∀ p ∈ E, w p ≤ 1)
    (hratio : ∀ p ∈ E, 1 / (2 * ell) ≤ (r p : ℝ) / p ∧ (r p : ℝ) / p ≤ 1 / ell)
    (hM : 8 * ell ≤ ∑ p ∈ E, w p)
    (hNear : (∑ p ∈ nearDenominators E (|t| / (2 * Real.pi)) R, w p) ≤ (∑ p ∈ E, w p) / 2) :
    ‖∏ p ∈ E, factor (r p) (activation E w (fun n => (r n : ℝ) / n) p) (t / (p : ℝ))‖ ≤
      Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ell)) := by
  classical
  let B := nearDenominators E (|t| / (2 * Real.pi)) R
  let G := E \ B
  let θ := activation E w (fun n => (r n : ℝ) / n)
  have hBE : B ⊆ E := Finset.filter_subset _ _
  have hGE : G ⊆ E := Finset.sdiff_subset
  have hFar : (∑ p ∈ E, w p) / 2 ≤ ∑ p ∈ G, w p := by
    have hSplit : (∑ p ∈ G, w p) + ∑ p ∈ B, w p = ∑ p ∈ E, w p := Finset.sum_sdiff hBE
    linarith only [hNear, hSplit]
  have hθ := activation_bounds E w (fun n => (r n : ℝ) / n) hell (fun p hpE => ⟨hw₀ p, hw₁ p hpE⟩) hratio hM
  have hGmass : ell ≤ ∑ p ∈ G, θ p := hθ.2.2.2.2 G hFar
  have hgap (p : ℕ) (hpG : p ∈ G) : R / ell ≤ (r p : ℝ) * phaseDistance (t / (p : ℝ)) := by
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPos p (hGE hpG)
    have hdist : R ≤ multipleDistance (|t| / (2 * Real.pi)) (p : ℝ) := by
      apply le_of_lt
      exact lt_of_not_ge fun hnear => (Finset.mem_sdiff.mp hpG).2 (Finset.mem_filter.mpr ⟨hGE hpG, hnear⟩)
    rw [phaseDistance_div_eq_multipleDistance_abs _ _ hpPos]
    calc
      R / ell ≤ Real.pi * (R / ell) := by
        conv_lhs => rw [← one_mul (R / ell)]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (div_nonneg hR hell.le)
      _ = (2 * Real.pi * R) * (1 / (2 * ell)) := by ring
      _ ≤ (2 * Real.pi * R) * ((r p : ℝ) / p) := mul_le_mul_of_nonneg_left (hratio p (hGE hpG)).1 (by positivity)
      _ = (r p : ℝ) * ((2 * Real.pi / p) * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist (by positivity)) (by positivity)
  calc
    _ ≤ Real.exp (-(∑ p ∈ G, θ p) * (R / ell) ^ 2 / (162 * Real.pi ^ 2)) :=
      weighted_factor_product_le_exp E G hGE r (fun p => t / (p : ℝ)) θ (R / ell)
        hθ.1 (div_nonneg hR hell.le) ((div_le_one hell).mpr hRell) (fun p hpG => hr p (hGE hpG)) hgap
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ = -(∑ p ∈ G, θ p) * ((R / ell) ^ 2 / (162 * Real.pi ^ 2)) := by ring
        _ ≤ -ell * ((R / ell) ^ 2 / (162 * Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_right (neg_le_neg hGmass) (by positivity)
        _ = _ := by field_simp [hell.ne', Real.pi_pos.ne']

theorem weighted_window_factor_decay (E : Finset ℕ) (r : ℕ → ℕ) (w : ℕ → ℝ) {N A ell R t : ℝ}
    (hN : 1 < N) (hA : 0 ≤ A) (hell : 0 < ell) (hR : 0 ≤ R) (hRell : R ≤ ell)
    (hL : 0 < |t| / (2 * Real.pi) - R) (hU : |t| / (2 * Real.pi) + R ≤ N ^ 3)
    (hp : ∀ p ∈ E, p.Prime) (hr : ∀ p ∈ E, 1 ≤ r p)
    (hw₀ : ∀ p, 0 ≤ w p) (hw₁ : ∀ p ∈ E, w p ≤ 1)
    (hw : ∀ p ∈ E, w p ≤ A * Real.log p / Real.log N)
    (hratio : ∀ p ∈ E, 1 / (2 * ell) ≤ (r p : ℝ) / p ∧ (r p : ℝ) / p ≤ 1 / ell)
    (hM : 8 * ell ≤ ∑ p ∈ E, w p) (hhalf : (2 * R + 1) * (3 * A) ≤ (∑ p ∈ E, w p) / 2) :
    ‖∏ p ∈ E, factor (r p) (activation E w (fun n => (r n : ℝ) / n) p) (t / (p : ℝ))‖ ≤
      Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ell)) := by
  exact weighted_factor_decay_of_near_mass E r w hell hR hRell (fun p hpE => (hp p hpE).pos)
    hr hw₀ hw₁ hratio hM ((near_weight_le E w hN hA hR hL hU hp hw₀ hw).trans hhalf)

/-- Once the window has the prescribed squared radius, the middle-frequency bound is `N⁻²`. -/
theorem weighted_window_factor_inv_sq (E : Finset ℕ) (r : ℕ → ℕ) (w : ℕ → ℝ) {N A ell R t : ℝ}
    (hN : 1 < N) (hA : 0 ≤ A) (hell : 0 < ell) (hR : 0 ≤ R) (hRell : R ≤ ell)
    (hRate : 324 * Real.pi ^ 2 * Real.log N * ell ≤ R ^ 2)
    (hL : 0 < |t| / (2 * Real.pi) - R) (hU : |t| / (2 * Real.pi) + R ≤ N ^ 3)
    (hp : ∀ p ∈ E, p.Prime) (hr : ∀ p ∈ E, 1 ≤ r p)
    (hw₀ : ∀ p, 0 ≤ w p) (hw₁ : ∀ p ∈ E, w p ≤ 1)
    (hw : ∀ p ∈ E, w p ≤ A * Real.log p / Real.log N)
    (hratio : ∀ p ∈ E, 1 / (2 * ell) ≤ (r p : ℝ) / p ∧ (r p : ℝ) / p ≤ 1 / ell)
    (hM : 8 * ell ≤ ∑ p ∈ E, w p) (hhalf : (2 * R + 1) * (3 * A) ≤ (∑ p ∈ E, w p) / 2) :
    ‖∏ p ∈ E, factor (r p) (activation E w (fun n => (r n : ℝ) / n) p) (t / (p : ℝ))‖ ≤
      (N ^ 2)⁻¹ := by
  calc
    _ ≤ Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ell)) :=
      weighted_window_factor_decay E r w hN hA hell hR hRell hL hU hp hr hw₀ hw₁ hw hratio hM hhalf
    _ ≤ Real.exp (-(2 * Real.log N)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      apply neg_le_neg
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hRate]
    _ = (N ^ 2)⁻¹ := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by linarith), pow_two]

end Erdos312WeightedPrime

end

section

open scoped BigOperators

namespace Erdos312WeightedPrime

open Erdos312FourierMoments Erdos312FourierLawLowFreq Erdos312FourierTaylor

theorem variable_total_variance (E : Finset ℕ) (r : ℕ → ℕ) (θ : ℕ → ℝ) {ell : ℝ}
    (hell : 0 < ell) (hn : ∀ n ∈ E, 0 < n)
    (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1 / 2)
    (hw : ∀ n ∈ E, (2 * ell)⁻¹ ≤ sample n (r n) ∧ sample n (r n) ≤ ell⁻¹)
    (hlo : 2 * ell ≤ ∑ n ∈ E, θ n) (hhi : (∑ n ∈ E, θ n) ≤ 4 * ell) :
    (16 * ell)⁻¹ ≤ (∑ n ∈ E, variance n (r n) (θ n)) ∧
      (∑ n ∈ E, variance n (r n) (θ n)) ≤ 4 / ell := by
  have hpoint (n : ℕ) (hnm : n ∈ E) :
      θ n * ((2 * ell)⁻¹ ^ 2 / 8) ≤ variance n (r n) (θ n) ∧
        variance n (r n) (θ n) ≤ θ n * ell⁻¹ ^ 2 := by
    obtain ⟨hvLower, hvUpper⟩ := marginal_variance_bounds n (r n) (θ n) (hn n hnm)
      (hθ n hnm).1 (hθ n hnm).2
    refine ⟨?_, hvUpper.trans ?_⟩
    · rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hw n hnm).1 2) (hθ n hnm).1)
        (by norm_num)).trans hvLower
    · have hsample : 0 ≤ sample n (r n) := by unfold sample; positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsample (hw n hnm).2 2) (hθ n hnm).1
  constructor
  · calc
      (16 * ell)⁻¹ = (2 * ell) * ((2 * ell)⁻¹ ^ 2 / 8) := by
        field_simp [hell.ne']
        norm_num
      _ ≤ (∑ n ∈ E, θ n) * ((2 * ell)⁻¹ ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = ∑ n ∈ E, θ n * ((2 * ell)⁻¹ ^ 2 / 8) := Finset.sum_mul _ _ _
      _ ≤ ∑ n ∈ E, variance n (r n) (θ n) := Finset.sum_le_sum fun n hnE => (hpoint n hnE).1
  · calc
      (∑ n ∈ E, variance n (r n) (θ n)) ≤ ∑ n ∈ E, θ n * ell⁻¹ ^ 2 :=
        Finset.sum_le_sum fun n hnE => (hpoint n hnE).2
      _ = (∑ n ∈ E, θ n) * ell⁻¹ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * ell) * ell⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = 4 / ell := by field_simp [hell.ne']

noncomputable def variableCenteredMarginal (n r : ℕ) (θ t : ℝ) : ℂ :=
  phaseSum (Finset.range (r + 1)) (weight r θ) (fun k => t * (sample n k - center n r θ))

theorem variable_gaussian_product_error (E : Finset ℕ) (r : ℕ → ℕ) (θ : ℕ → ℝ) {ell t : ℝ}
    (hell : 0 < ell) (hn : ∀ n ∈ E, 0 < n) (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1 / 2)
    (hw : ∀ n ∈ E, sample n (r n) ≤ ell⁻¹) (ht : |t| ≤ ell / 4) :
    let V := ∑ n ∈ E, variance n (r n) (θ n)
    ‖(∏ n ∈ E, variableCenteredMarginal n (r n) (θ n) t) - (Real.exp (-(t ^ 2 * V) / 2) : ℝ)‖ ≤
      2 * Real.exp 1 * |t| ^ 3 * V / ell * Real.exp (-(V * t ^ 2) / 4) := by
  dsimp only
  let v := fun n => variance n (r n) (θ n)
  let f := fun n => variableCenteredMarginal n (r n) (θ n) t
  have ht' : |t| * ell⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hell).mpr (by linarith only [ht])
  have hv (n : ℕ) (hnE : n ∈ E) : 0 ≤ v n ∧ v n ≤ ell⁻¹ ^ 2 := by
    obtain ⟨hθ₀, hθ₁⟩ := hθ n hnE
    obtain ⟨hv₀, hv₁⟩ := marginal_variance_bounds n (r n) (θ n) (hn n hnE) hθ₀ hθ₁
    have hsample : 0 ≤ sample n (r n) := by unfold sample; positivity
    refine ⟨(by positivity : 0 ≤ θ n * sample n (r n) ^ 2 / 8).trans hv₀, hv₁.trans ?_⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) (hθ₁.trans (by norm_num))).trans
      (pow_le_pow_left₀ hsample (hw n hnE) 2)
  have h := Erdos312FourierLowFreq.gaussian_product_error E f v (b := ell⁻¹) (t := t)
    (inv_nonneg.mpr hell.le) ht' (fun n hnE => (hv n hnE).1) (fun n hnE => (hv n hnE).2)
    (fun n hnE => averaged_marginal_taylor n (r n) (hn n hnE) (hθ n hnE).1 (hθ n hnE).2 (hw n hnE) ht')
  refine h.trans_eq ?_
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  dsimp only [v]
  rw [mul_comm (t ^ 2), div_eq_mul_inv]
  ring

end Erdos312WeightedPrime

end

section

open scoped BigOperators ENNReal

namespace Erdos312WeightedPrime

open Erdos312Composite Erdos312FourierMoments Erdos312FourierLaw Erdos312FourierTaylor
open Erdos312FourierBump Erdos312FourierFactor Erdos312FourierWindow Erdos312FourierIntervalEstimate
open MeasureTheory

noncomputable def variableJointWeight (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ) (k : Outcome E) : ℝ :=
  ∏ n ∈ E.attach, weight (copyLimit ell n.1) (θ n.1) (k n.1 n.2)

theorem variableJointWeight_nonneg (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ) (k : Outcome E)
    (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1) : 0 ≤ variableJointWeight E ell θ k :=
  Finset.prod_nonneg fun n _ => weight_nonneg _ _ _ (hθ n.val n.property).1 (hθ n.val n.property).2

theorem variableJointWeight_sum (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ) :
    ∑ k ∈ outcomes E ell, variableJointWeight E ell θ k = 1 := by
  unfold outcomes variableJointWeight
  rw [← Finset.prod_sum E (fun n => Finset.range (copyLimit ell n + 1))
    (fun n j => weight (copyLimit ell n) (θ n) j)]
  simp only [weight_sum, Finset.prod_const_one]

noncomputable def variableSamplingMeasure (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ) : Measure ℝ :=
  ∑ k ∈ outcomes E ell, ENNReal.ofReal (variableJointWeight E ell θ k) • Measure.dirac (outcomeMass E k)

theorem variableSamplingMeasure_isProbability (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ)
    (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1) : IsProbabilityMeasure (variableSamplingMeasure E ell θ) := by
  constructor
  rw [variableSamplingMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => variableJointWeight_nonneg E ell θ k hθ),
    variableJointWeight_sum, ENNReal.ofReal_one]

theorem integral_variableSamplingMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ) (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1)
    (f : ℝ → F) : (∫ z, f z ∂(variableSamplingMeasure E ell θ)) =
      ∑ k ∈ outcomes E ell, variableJointWeight E ell θ k • f (outcomeMass E k) := by
  unfold variableSamplingMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (variableJointWeight_nonneg E ell θ k hθ)]
  · intro k _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem variable_characteristic_factorization (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ)
    (phase : ℕ → ℕ → ℝ) :
    (∑ k ∈ outcomes E ell, (variableJointWeight E ell θ k : ℂ) *
      Complex.exp (Complex.I * ((∑ n ∈ E.attach, phase n.1 (k n.1 n.2) : ℝ) : ℂ))) =
      ∏ n ∈ E, ∑ j ∈ Finset.range (copyLimit ell n + 1),
        (weight (copyLimit ell n) (θ n) j : ℂ) * Complex.exp (Complex.I * (phase n j : ℂ)) := by
  rw [outcomes, Finset.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_mul_distrib, variableJointWeight, Complex.ofReal_prod]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem variable_centeredChar_sampling_factorization (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ)
    (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1)
    (hmean : ∑ n ∈ E, center n (copyLimit ell n) (θ n) = 1) (t : ℝ) :
    centeredChar (variableSamplingMeasure E ell θ) t =
      ∏ n ∈ E, variableCenteredMarginal n (copyLimit ell n) (θ n) t := by
  rw [centeredChar, integral_variableSamplingMeasure E ell θ hθ]
  simp only [variableCenteredMarginal, phaseSum]
  rw [← variable_characteristic_factorization E ell θ
    (fun n j => t * (sample n j - center n (copyLimit ell n) (θ n)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.real_smul, centeredPhase]
  congr 2
  have hmean' : (∑ n ∈ E.attach, center n.val (copyLimit ell n.val) (θ n.val)) = 1 :=
    (Finset.sum_attach E (fun n => center n (copyLimit ell n) (θ n))).trans hmean
  have hEq : (∑ n ∈ E.attach, t * (sample n.1 (k n.1 n.2) - center n.1 (copyLimit ell n.1) (θ n.1))) =
      t * (outcomeMass E k - 1) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hmean', outcomeMass]
  rw [hEq]
  push_cast
  ring

theorem variable_centeredChar_norm_eq_product (E : Finset ℕ) (ell : ℝ) (θ : ℕ → ℝ)
    (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1)
    (hmean : ∑ n ∈ E, center n (copyLimit ell n) (θ n) = 1) (t : ℝ) :
    ‖centeredChar (variableSamplingMeasure E ell θ) t‖ =
      ‖∏ n ∈ E, factor (copyLimit ell n) (θ n) (t / (n : ℝ))‖ := by
  rw [variable_centeredChar_sampling_factorization E ell θ hθ hmean]
  simp only [variableCenteredMarginal, phaseSum, centered_marginal_characteristic_eq_factor,
    norm_prod, norm_mul, unitPhase_norm, one_mul]

theorem variable_exists_subsum_of_positive_bump (A : Multiset ℕ) (E : Finset ℕ)
    {ell N : ℝ} (hell : 0 < ell) (hN : 0 < N) (hn : ∀ n ∈ E, 2 * ell ≤ n)
    (hm : ∀ n ∈ E, ell⁻¹ ≤ sample n (A.count n)) (θ : ℕ → ℝ)
    (hθ : ∀ n ∈ E, 0 ≤ θ n ∧ θ n ≤ 1)
    (hpos : 0 < ∫ z, bump (N * (z - 1)) ∂(variableSamplingMeasure E ell θ)) :
    ∃ S ≤ A, 1 - N⁻¹ < mass S ∧ mass S < 1 := by
  rw [integral_variableSamplingMeasure E ell θ hθ] at hpos
  by_contra hnone
  apply hpos.not_ge
  apply Finset.sum_nonpos
  intro k hk
  obtain ⟨S, hSA, hMass⟩ := outcome_support A E hell hn hm hk
  rw [smul_eq_mul, ← hMass]
  apply mul_nonpos_of_nonneg_of_nonpos (variableJointWeight_nonneg E ell θ k hθ)
  exact not_lt.mp (fun h => hnone ⟨S, hSA, (scaled_bump_pos_iff hN).mp h⟩)

end Erdos312WeightedPrime

end

section

open scoped BigOperators NNReal

namespace Erdos312WeightedPrime

open Erdos312Composite Erdos312FourierMoments Erdos312FourierBump Erdos312FourierError
open MeasureTheory ProbabilityTheory

/-- The eligible prime denominators of a forbidden-gap multiset have capped mass `O(log N)`. -/
theorem retained_capped_mass_bound (A : ℝ) (hA : 0 ≤ A) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 < C ∧ ∀ (N : ℝ), 2 < N → ∀ D : Multiset ℕ,
    (∀ n ∈ D, (n : ℝ) < N) → (∀ S ≤ D, mass S ≤ 1 → mass S ≤ 1 - N⁻¹) →
    ∀ (E : Finset ℕ) (w : ℕ → ℝ),
    (∀ p ∈ E, p ∈ D ∧ p.Prime ∧ 2 * (B * Real.log N) ≤ (p : ℝ) ∧
      (B * Real.log N)⁻¹ ≤ sample p (D.count p)) →
    (∀ p, 0 ≤ w p) → (∀ p ∈ E, w p ≤ 1 ∧ w p ≤ A * Real.log p / Real.log N) →
    (∑ p ∈ E, w p) ≤ C * Real.log N := by
  classical
  let η : ℝ := 1 / 4
  let err : ℝ := 8192 * Real.exp 1 + 1056 / η + 32
  obtain ⟨L₀, hL₀, positive⟩ := positive_bump_expectation_of_gaussian_error
    (a := 1 / 16) (b := 4) (by norm_num) (by norm_num) err
  let κ : ℝ := 1 / (16 * Real.pi)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκone : κ ≤ 1 := by
    dsimp [κ]
    apply (div_le_iff₀ (by positivity : 0 < 16 * Real.pi)).mpr
    linarith [Real.pi_gt_three]
  have hκη : 2 * Real.pi * κ < η := by
    dsimp [κ, η]
    field_simp [Real.pi_pos.ne']
    nlinarith [Real.pi_pos]
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := max 1 (max (L₀ / Real.log 2) (324 * Real.pi ^ 2 / κ ^ 2))
  have hBOne : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hBOne
  have hBRate : 324 * Real.pi ^ 2 ≤ κ ^ 2 * B := by
    have h : 324 * Real.pi ^ 2 / κ ^ 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    simpa only [mul_comm B (κ ^ 2)] using (div_le_iff₀ (by positivity : 0 < κ ^ 2)).mp h
  let C : ℝ := 8 * B + 6 * A * (2 * κ * B + (Real.log 2)⁻¹)
  refine ⟨B, C, hBOne, by dsimp [C]; positivity, ?_⟩
  intro N hN D cutoff nogap E w hE hw₀ hw
  let x := Real.log N
  let ell := B * x
  let R := κ * ell
  let r := copyLimit ell
  let θ := activation E w (fun n => (r n : ℝ) / n)
  let M := ∑ p ∈ E, w p
  have hNx : Real.log 2 ≤ x := Real.log_le_log (by norm_num) hN.le
  have hx : 0 < x := hlog₂.trans_le hNx
  have hN₀ : 0 < N := by linarith
  have hell : 0 < ell := mul_pos hB hx
  have hellBig : L₀ ≤ ell := by
    calc
      L₀ = (L₀ / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
      _ ≤ B * Real.log 2 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hlog₂.le
      _ ≤ ell := mul_le_mul_of_nonneg_left hNx hB.le
  have hellOne : 1 ≤ ell := hL₀.trans hellBig
  change M ≤ C * x
  by_contra! hMlarge
  have hM : 8 * ell ≤ M := by
    calc
      _ = (8 * B) * x := by dsimp [ell]; ring
      _ ≤ C * x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx.le
      _ ≤ _ := hMlarge.le
  have hhalf : (2 * R + 1) * (3 * A) ≤ M / 2 := by
    have hone : 1 ≤ x / Real.log 2 := (one_le_div hlog₂).mpr hNx
    have hbound : (2 * R + 1) * (6 * A) ≤ C * x := by
      calc
        _ ≤ (2 * R + x / Real.log 2) * (6 * A) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hone) (by positivity)
        _ = (6 * A * (2 * κ * B + (Real.log 2)⁻¹)) * x := by dsimp [R, ell]; rw [div_eq_mul_inv]; ring
        _ ≤ C * x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx.le
    nlinarith only [hbound, hMlarge]
  have hn (n : ℕ) (hnE : n ∈ E) : 2 * ell ≤ (n : ℝ) := (hE n hnE).2.2.1
  have hnp (n : ℕ) (hnE : n ∈ E) : 0 < n := (hE n hnE).2.1.pos
  have hm (n : ℕ) (hnE : n ∈ E) : ell⁻¹ ≤ sample n (D.count n) := (hE n hnE).2.2.2
  have hr (n : ℕ) (hnE : n ∈ E) : 1 ≤ r n := (copyLimit_width_bounds hell (hn n hnE)).1
  have hwidth (n : ℕ) (hnE : n ∈ E) : (2 * ell)⁻¹ ≤ sample n (r n) ∧ sample n (r n) ≤ ell⁻¹ :=
    (copyLimit_width_bounds hell (hn n hnE)).2
  have hwidth' (n : ℕ) (hnE : n ∈ E) : 1 / (2 * ell) ≤ (r n : ℝ) / n ∧ (r n : ℝ) / n ≤ 1 / ell := by
    simpa only [one_div, sample] using hwidth n hnE
  have hact := activation_bounds E w (fun n => (r n : ℝ) / n) hell
    (fun n hnE => ⟨hw₀ n, (hw n hnE).1⟩) hwidth' hM
  have hθ (n : ℕ) (hnE : n ∈ E) : 0 ≤ θ n ∧ θ n ≤ 1 / 2 := hact.1 n hnE
  have hθone (n : ℕ) (hnE : n ∈ E) : 0 ≤ θ n ∧ θ n ≤ 1 :=
    ⟨(hθ n hnE).1, (hθ n hnE).2.trans (by norm_num)⟩
  have hmean : ∑ n ∈ E, center n (r n) (θ n) = 1 := by
    simp only [center, sample, ← Finset.sum_div]
    exact hact.2.1
  have hellN : 2 * ell < N := by
    have hEne : E.Nonempty := by
      by_contra hEne
      have hzero : M = 0 := by simp [M, Finset.not_nonempty_iff_eq_empty.mp hEne]
      linarith only [hM, hell, hzero]
    obtain ⟨n, hnE⟩ := hEne
    exact (hn n hnE).trans_lt (cutoff n (hE n hnE).1)
  let μ := variableSamplingMeasure E ell θ
  let _ : IsProbabilityMeasure μ := variableSamplingMeasure_isProbability E ell θ hθone
  let V := ∑ n ∈ E, variance n (r n) (θ n)
  obtain ⟨VLow, VHigh⟩ := variable_total_variance E r θ hell hnp hθ hwidth hact.2.2.1 hact.2.2.2.1
  have VPos : 0 < V := (inv_pos.mpr (by positivity : 0 < 16 * ell)).trans_le VLow
  let v : ℝ≥0 := ⟨V, VPos.le⟩
  have middle (t : ℝ) (ht : η * ell < |t|) (htN : |t| ≤ N ^ 3) : ‖centeredChar μ t‖ ≤ (N ^ 2)⁻¹ := by
    have hR : 0 ≤ R := mul_nonneg hκ.le hell.le
    have hRell : R ≤ ell := mul_le_of_le_one_left hell.le hκone
    have hRate : 324 * Real.pi ^ 2 * Real.log N * ell ≤ R ^ 2 := by
      calc
        _ ≤ (κ ^ 2 * B) * x * ell := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBRate hx.le) hell.le
        _ = _ := by dsimp [R, ell]; ring
    have hL : 0 < |t| / (2 * Real.pi) - R := by
      apply sub_pos.mpr
      apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      calc
        R * (2 * Real.pi) = (2 * Real.pi * κ) * ell := by dsimp [R]; ring
        _ < η * ell := mul_lt_mul_of_pos_right hκη hell
        _ ≤ |t| := ht.le
    have hU : |t| / (2 * Real.pi) + R ≤ N ^ 3 := by
      have hsmall : |t| / (2 * Real.pi) ≤ N ^ 3 / 2 :=
        (div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num : 0 < (2 : ℝ))
          (by linarith [Real.pi_gt_three])).trans (div_le_div_of_nonneg_right htN (by norm_num))
      have hNcube : N ≤ N ^ 3 := by
        have hN2 : (1 : ℝ) ≤ N ^ 2 := by
          simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (show 1 ≤ N by linarith) 2
        nlinarith only [mul_le_mul_of_nonneg_left hN2 hN₀.le]
      linarith only [hsmall, hRell, hellN, hNcube]
    change ‖centeredChar (variableSamplingMeasure E ell θ) t‖ ≤ _
    rw [variable_centeredChar_norm_eq_product E ell θ hθone hmean]
    exact weighted_window_factor_inv_sq E r w (by linarith) hA hell hR hRell hRate hL hU
      (fun n hnE => (hE n hnE).2.1) hr hw₀ (fun n hnE => (hw n hnE).1)
      (fun n hnE => (hw n hnE).2) hwidth' hM hhalf
  have low (t : ℝ) (ht : |t| ≤ η * ell) : ‖centeredChar μ t - gaussian V t‖ ≤ envelope ell V t := by
    change ‖centeredChar (variableSamplingMeasure E ell θ) t - gaussian V t‖ ≤ _
    rw [variable_centeredChar_sampling_factorization E ell θ hθone hmean]
    have hsmall : |t| ≤ ell / 4 := by dsimp [η] at ht; linarith only [ht]
    have hh := variable_gaussian_product_error E r θ hell hnp hθ (fun n hnE => (hwidth n hnE).2) hsmall
    have hG : -(t ^ 2 * V) / 2 = -(V * t ^ 2 / 2) := by ring
    have hExp : -(V * t ^ 2) / 4 = -(V / 4) * t ^ 2 := by ring
    have hEnv : 2 * Real.exp 1 * |t| ^ 3 * V / ell * Real.exp (-(V * t ^ 2) / 4) = envelope ell V t := by
      unfold envelope
      rw [hExp]
      ring
    change ‖(_ : ℂ) - ((Real.exp (-(t ^ 2 * V) / 2) : ℝ) : ℂ)‖ ≤
      2 * Real.exp 1 * |t| ^ 3 * V / ell * Real.exp (-(V * t ^ 2) / 4) at hh
    rw [hG, hEnv] at hh
    exact hh
  have gaussianEq (t : ℝ) : gaussian V t = (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) := by
    unfold gaussian
    congr 2
    change -(V * t ^ 2 / 2) = -V * t ^ 2 / 2
    ring
  have integrable : Integrable (fun t : ℝ => bumpFourier (t / N) * (centeredChar μ t - gaussian V t)) := by
    have hμ := integrable_fourier_expectation_integrand hN₀ μ
    have hg := integrable_fourier_expectation_integrand hN₀ (gaussianReal 1 v)
    apply (hμ.sub hg).congr
    filter_upwards [] with t
    change bumpFourier (t / N) * centeredChar μ t - bumpFourier (t / N) * centeredChar (gaussianReal 1 v) t =
      bumpFourier (t / N) * (centeredChar μ t - gaussian V t)
    rw [centeredChar_gaussianReal_one, gaussianEq, mul_sub]
  have estimate := integral_frequency_error_bound bumpFourier (centeredChar μ)
    (by linarith : 1 ≤ N) hellOne (by norm_num [η]) VLow norm_bumpFourier_le
    (norm_centeredChar_le_one μ) low middle integrable
  have VLow' : (1 / 16 : ℝ) / ell ≤ (v : ℝ) := by
    change (1 / 16 : ℝ) / ell ≤ V
    convert VLow using 1
    field_simp [hell.ne']
  have hpos : 0 < ∫ z, bump (N * (z - 1)) ∂μ := positive ell N hellBig hellN μ v VLow' VHigh (by
    change ‖∫ t : ℝ, bumpFourier (t / N) * (centeredChar μ t - gaussian V t)‖ ≤ err at estimate
    simpa only [gaussianEq] using estimate)
  obtain ⟨S, hSD, hwin, hone⟩ := variable_exists_subsum_of_positive_bump D E hell hN₀ hn hm θ hθone hpos
  exact (not_le_of_gt hwin) (nogap S hSD hone.le)

end Erdos312WeightedPrime

end

section

namespace Erdos312WeightedPrime

open Finset Erdos312Composite Erdos312FourierMoments

theorem capped_interval_estimate (a : ℝ) (ha : 0 ≤ a) : cappedIntervalEstimate a := by
  classical
  obtain ⟨B, C, hB, hC, bound⟩ := retained_capped_mass_bound a ha
  apply capped_interval_of_retained hB hC.le
  intro N hN A hA hCut hGap hRetain
  let cap := logCap a (Real.log N)
  let w (p : ℕ) := min ((A.count p : ℝ) / p) (cap p)
  have hx : 0 < Real.log N := Real.log_pos (by linarith)
  have hMem (p : ℕ) (hp : p ∈ A.toFinset) : p ∈ A ∧ p.Prime ∧
      2 * (B * Real.log N) ≤ (p : ℝ) ∧ (B * Real.log N)⁻¹ ≤ sample p (A.count p) := by
    have h := Multiset.mem_toFinset.mp hp
    exact ⟨h, (hA p h).1, (hRetain p h).1, (hRetain p h).2⟩
  have hw₀ (p : ℕ) : 0 ≤ w p := by
    unfold w cap logCap
    exact le_min (by positivity) (div_nonneg (mul_nonneg ha (Real.log_natCast_nonneg p)) hx.le)
  have hw₁ (p : ℕ) (hp : p ∈ A.toFinset) : w p ≤ 1 ∧ w p ≤ a * Real.log p / Real.log N := by
    obtain ⟨hPrime, hStable⟩ := hA p (Multiset.mem_toFinset.mp hp)
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hPrime.pos
    exact ⟨(min_le_left _ _).trans ((div_le_one hpPos).mpr (Nat.cast_le.mpr hStable.le)), min_le_right _ _⟩
  exact bound N hN A hCut hGap A.toFinset w hMem hw₀ hw₁

/-- A linear lower bound on capped reciprocal mass implies a strict exponential gap. -/
theorem stable_prime_capped_exponential (a ρ : ℝ) (ha : 0 ≤ a) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 2 / ρ ≤ K → ∀ A : Multiset ℕ,
      stablePrimes A → ρ * K ≤ cappedMass A (logCap a K) →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 :=
  exponential_of_capped_interval_estimate ha hρ (capped_interval_estimate a ha)

end Erdos312WeightedPrime

end

section

/-! A Chebyshev bound for the reciprocal square-root sum weighted by logarithms. -/

namespace Erdos312PrimeSqrtLogBound

open scoped BigOperators

theorem sum_prime_log_div_sqrt_le_nat (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ m) :
    (∑ p ∈ S, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤
      (8 * Real.log 4) * Real.sqrt (m : ℝ) := by
  induction m using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      have hzero : (∑ p ∈ S, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hprime, hle⟩ := hS p hp
        exact (hprime.pos.not_ge hle).elim
      simp [hzero]
    let SLo := S.filter fun p => p ≤ m / 2
    let SHi := S.filter fun p => ¬p ≤ m / 2
    let f (p : ℕ) := Real.log (p : ℝ) / Real.sqrt (p : ℝ)
    have hmPos : 0 < m := Nat.pos_of_ne_zero hm
    have hmRoot : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hmPos)
    have hlog₀ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlo : (∑ p ∈ SLo, f p) ≤ (8 * Real.log 4) * Real.sqrt ((m / 2 : ℕ) : ℝ) :=
      ih (m / 2) (Nat.div_lt_self hmPos (by decide)) SLo fun p hp =>
        ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
    have hfloor : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
      exact_mod_cast Nat.div_mul_le_self m 2
    have hhalf : Real.sqrt ((m / 2 : ℕ) : ℝ) ≤ (3 / 4) * Real.sqrt (m : ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hfloor, show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hlo' : (∑ p ∈ SLo, f p) ≤ (8 * Real.log 4) * ((3 / 4) * Real.sqrt (m : ℝ)) :=
      hlo.trans (mul_le_mul_of_nonneg_left hhalf (by positivity))
    have hSHi : SHi ⊆ Nat.primesLE m := by
      intro p hp
      obtain ⟨hprime, hle⟩ := hS p (Finset.mem_filter.mp hp).1
      exact Nat.mem_primesLE.mpr ⟨hle, hprime⟩
    have hlog : (∑ p ∈ SHi, Real.log (p : ℝ)) ≤ Real.log 4 * (m : ℝ) := calc
      _ ≤ ∑ p ∈ Nat.primesLE m, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSHi fun p _ _ => Real.log_natCast_nonneg p
      _ = Chebyshev.theta (m : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log m).symm
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg m)
    have hhi : (∑ p ∈ SHi, f p) ≤ 2 * Real.log 4 * Real.sqrt (m : ℝ) := by
      calc
        _ ≤ ∑ p ∈ SHi, (2 / Real.sqrt (m : ℝ)) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
          have hpRoot : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr
            (by exact_mod_cast (hS p hpS).1.pos)
          have hpLarge : (m : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast (show m ≤ 4 * p by omega)
          have hroot : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
            apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
            rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
            nlinarith only [hpLarge]
          have hInv : 1 / Real.sqrt (p : ℝ) ≤ 2 / Real.sqrt (m : ℝ) :=
            (div_le_div_iff₀ hpRoot hmRoot).mpr (by simpa only [one_mul] using hroot)
          calc
            f p = (1 / Real.sqrt (p : ℝ)) * Real.log (p : ℝ) := by dsimp only [f]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hInv (Real.log_natCast_nonneg p)
        _ = (2 / Real.sqrt (m : ℝ)) * (∑ p ∈ SHi, Real.log (p : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ (2 / Real.sqrt (m : ℝ)) * (Real.log 4 * (m : ℝ)) := by gcongr
        _ = (2 / Real.sqrt (m : ℝ)) * (Real.log 4 * (Real.sqrt (m : ℝ)) ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
        _ = _ := by field_simp [hmRoot.ne']
    calc
      _ = (∑ p ∈ SLo, f p) + ∑ p ∈ SHi, f p :=
        (Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ m / 2) f).symm
      _ ≤ (8 * Real.log 4) * ((3 / 4) * Real.sqrt (m : ℝ)) + 2 * Real.log 4 * Real.sqrt (m : ℝ) :=
        add_le_add hlo' hhi
      _ = _ := by ring

theorem sum_prime_log_div_sqrt_le (S : Finset ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y) :
    (∑ p ∈ S, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ (8 * Real.log 4) * Real.sqrt Y := by
  let m := ⌊Y⌋₊
  have hm : (m : ℝ) ≤ Y := Nat.floor_le hY
  calc
    _ ≤ (8 * Real.log 4) * Real.sqrt (m : ℝ) := sum_prime_log_div_sqrt_le_nat S m fun p hp =>
      ⟨(hS p hp).1, (Nat.le_floor_iff hY).mpr (hS p hp).2⟩
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

end Erdos312PrimeSqrtLogBound

end

section

namespace Erdos312WeightedPrime

open Finset Erdos312Composite

def sqrtLogPrimeCounts (a : ℝ) (A : Multiset ℕ) : Prop :=
  ∀ p ∈ A, (A.count p : ℝ) ≤ a * Real.sqrt p * Real.log p

theorem sqrtLogPrimeCounts_of_le {a : ℝ} {A T : Multiset ℕ} (hTA : T ≤ A)
    (hA : sqrtLogPrimeCounts a A) : sqrtLogPrimeCounts a T :=
  fun p hp => (Nat.cast_le.mpr (Multiset.count_le_of_le p hTA)).trans (hA p (Multiset.mem_of_le hTA hp))

theorem prime_sqrt_log_interval_bound (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → sqrtLogPrimeCounts a A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
      mass A ≤ C * Real.log N := by
  classical
  obtain ⟨C, hC, bound⟩ := capped_interval_estimate a ha
  refine ⟨a * (8 * Real.log 4) + C, by positivity, ?_⟩
  intro N hN A hPrime hCount hCut hGap
  let x := Real.log N
  let w (p : ℕ) := (A.count p : ℝ) / p
  let small (p : ℕ) := (p : ℝ) ≤ x ^ 2
  let L := A.toFinset.filter small
  let H := A.toFinset.filter (fun p => ¬small p)
  have hx : 0 < x := Real.log_pos (by linarith)
  have hWeight (p : ℕ) (hp : p ∈ A.toFinset) : w p ≤ a * (Real.log p / Real.sqrt p) := by
    have hpA := Multiset.mem_toFinset.mp hp
    have hPos : (0 : ℝ) < p := by exact_mod_cast (hPrime p hpA).1.pos
    have hRoot := Real.sqrt_pos.mpr hPos
    calc
      _ ≤ (a * Real.sqrt p * Real.log p) / p := div_le_div_of_nonneg_right (hCount p hpA) hPos.le
      _ = (a * Real.log p) * (Real.sqrt p) ^ 2 / (p * Real.sqrt p) := by field_simp
      _ = _ := by rw [Real.sq_sqrt hPos.le]; field_simp
  have hSmall : ∑ p ∈ L, w p ≤ a * (8 * Real.log 4) * x := by
    have hTheta := Erdos312PrimeSqrtLogBound.sum_prime_log_div_sqrt_le L (x ^ 2) (sq_nonneg _) (fun p hp =>
      ⟨(hPrime p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).1, (Finset.mem_filter.mp hp).2⟩)
    calc
      _ ≤ ∑ p ∈ L, a * (Real.log p / Real.sqrt p) := Finset.sum_le_sum fun p hp => hWeight p (Finset.mem_filter.mp hp).1
      _ = a * ∑ p ∈ L, Real.log p / Real.sqrt p := (Finset.mul_sum ..).symm
      _ ≤ a * ((8 * Real.log 4) * Real.sqrt (x ^ 2)) := mul_le_mul_of_nonneg_left hTheta ha
      _ = _ := by rw [Real.sqrt_sq hx.le]; ring
  have hFull (p : ℕ) (hp : p ∈ H) : w p = min (w p) (logCap a x p) := by
    obtain ⟨hpA, hpLarge⟩ := Finset.mem_filter.mp hp
    have hpPos : (0 : ℝ) < p := by exact_mod_cast (hPrime p (Multiset.mem_toFinset.mp hpA)).1.pos
    have hRoot := (Real.le_sqrt hx.le hpPos.le).mpr (le_of_lt (lt_of_not_ge hpLarge))
    have hLog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    symm
    apply min_eq_left
    calc
      _ ≤ a * (Real.log p / Real.sqrt p) := hWeight p hpA
      _ ≤ a * (Real.log p / x) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hLog hx hRoot) ha
      _ = logCap a x p := by unfold logCap; ring
  have hLarge : ∑ p ∈ H, w p ≤ cappedMass A (logCap a x) := by
    calc
      _ = ∑ p ∈ H, min (w p) (logCap a x p) := Finset.sum_congr rfl hFull
      _ ≤ cappedMass A (logCap a x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => le_min (by dsimp [w]; positivity)
            (div_nonneg (mul_nonneg ha (Real.log_natCast_nonneg p)) hx.le))
  have hMass : mass A = ∑ p ∈ A.toFinset, w p := by
    simpa only [mass, w, nsmul_eq_mul, div_eq_mul_inv] using
      Finset.sum_multiset_map_count A (fun p : ℕ => (p : ℝ)⁻¹)
  rw [hMass, ← Finset.sum_filter_add_sum_filter_not A.toFinset small w]
  change (∑ p ∈ L, w p) + (∑ p ∈ H, w p) ≤ (a * (8 * Real.log 4) + C) * x
  rw [add_mul]
  exact add_le_add hSmall (hLarge.trans (bound N hN A hPrime hCut hGap))

/-- A logarithmic factor above square-root multiplicity still allows an exponential gap. -/
theorem stable_prime_sqrt_log_exponential (a : ℝ) (ha : 0 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
      stablePrimes A → sqrtLogPrimeCounts a A → K < mass A →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 :=
  exponential_of_prime_interval_bound (fun ⦃T A⦄ hTA hA => sqrtLogPrimeCounts_of_le (T := T) (A := A) hTA hA)
    (prime_sqrt_log_interval_bound a ha)

/-- Primes whose reciprocal mass reaches the cap have a quadratic logarithmic budget. -/
theorem logarithmic_budget_above_cap (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ → ∀ S : Finset ℕ,
      S ⊆ A.toFinset → (∀ p ∈ S, logCap a (Real.log N) p ≤ (A.count p : ℝ) / p) →
      (∑ p ∈ S, Real.log p) ≤ C * (Real.log N) ^ 2 := by
  obtain ⟨C, hC, bound⟩ := capped_interval_estimate a ha.le
  refine ⟨C / a, div_nonneg hC ha.le, ?_⟩
  intro N hN A hStable hCut hGap S hS hLarge
  let x := Real.log N
  have hx : 0 < x := Real.log_pos (by linarith)
  have hCap : ∑ p ∈ S, logCap a x p ≤ C * x := by
    calc
      _ = ∑ p ∈ S, min ((A.count p : ℝ) / p) (logCap a x p) :=
        Finset.sum_congr rfl fun p hp => (min_eq_right (hLarge p hp)).symm
      _ ≤ cappedMass A (logCap a x) := Finset.sum_le_sum_of_subset_of_nonneg hS
        (fun p _ _ => le_min (by positivity)
          (div_nonneg (mul_nonneg ha.le (Real.log_natCast_nonneg p)) hx.le))
      _ ≤ _ := bound N hN A hStable hCut hGap
  have hScale : a * (∑ p ∈ S, Real.log p) / x ≤ C * x := by
    simpa only [logCap, ← Finset.sum_div, ← Finset.mul_sum] using hCap
  have hMul := (div_le_iff₀ hx).mp hScale
  change _ ≤ C / a * x ^ 2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).mpr
  convert hMul using 1 <;> ring

end Erdos312WeightedPrime

end

section

namespace Erdos312WeightedPrime

open Finset Erdos312Composite

private theorem mass_filter_split (A : Multiset ℕ) (s : ℕ → Prop) [DecidablePred s] :
    mass A = mass (A.filter s) + mass (A.filter fun p => ¬s p) := by
  rw [← mass_add, Multiset.filter_add_not]

/-- After removing at most logarithmic mass, both the actual multiplicity and
the capped reciprocal weight are large. The remaining product is controlled
through the sum of prime logarithms. -/
theorem reduce_to_heavy_primes (a : ℝ) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
      ∃ H ≤ A, stablePrimes H ∧ (∀ p ∈ H, (p : ℝ) < N) ∧ gap H N⁻¹ ∧
        (∀ p ∈ H, a * Real.sqrt p * Real.log p < (H.count p : ℝ) ∧
          logCap a (Real.log N) p < (H.count p : ℝ) / p) ∧
        (∑ p ∈ H.toFinset, Real.log p) ≤ D * (Real.log N) ^ 2 ∧
        mass A ≤ mass H + D * Real.log N := by
  classical
  obtain ⟨C₁, hC₁, capped⟩ := capped_interval_estimate a ha.le
  obtain ⟨C₂, hC₂, moderate⟩ := prime_sqrt_log_interval_bound a ha.le
  obtain ⟨C₃, hC₃, logBudget⟩ := logarithmic_budget_above_cap a ha
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro N hN A hStable hCut hGap
  let x := Real.log N
  let w (p : ℕ) := (A.count p : ℝ) / p
  let cap := logCap a x
  let light (p : ℕ) := w p ≤ cap p
  let near (p : ℕ) := (A.count p : ℝ) ≤ a * Real.sqrt p * Real.log p
  let L := A.filter light
  let V := A.filter (fun p => ¬light p)
  let M := V.filter near
  let H := V.filter (fun p => ¬near p)
  have hx : 0 < x := Real.log_pos (by linarith)
  have hVA : V ≤ A := Multiset.filter_le _ _
  have hHA : H ≤ A := (Multiset.filter_le _ _).trans hVA
  have hMA : M ≤ A := (Multiset.filter_le _ _).trans hVA
  have hL : mass L ≤ C₁ * x := by
    have hCount : mass L = ∑ p ∈ L.toFinset, (L.count p : ℝ) / p := by
      simpa only [mass, nsmul_eq_mul, div_eq_mul_inv] using
        Finset.sum_multiset_map_count L (fun p : ℕ => (p : ℝ)⁻¹)
    rw [hCount]
    calc
      _ = ∑ p ∈ L.toFinset, min (w p) (cap p) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpLight : light p := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)).2
        change ((A.filter light).count p : ℝ) / p = _
        rw [Multiset.count_filter_of_pos (p := light) (a := p) hpLight]
        exact (min_eq_left hpLight).symm
      _ ≤ cappedMass A cap := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun p hp => Multiset.mem_toFinset.mpr
            (Multiset.mem_of_le (Multiset.filter_le _ _) (Multiset.mem_toFinset.mp hp))
        · exact fun p _ _ => le_min (by dsimp [w]; positivity)
            (div_nonneg (mul_nonneg ha.le (Real.log_natCast_nonneg p)) hx.le)
      _ ≤ _ := capped N hN A hStable hCut hGap
  have hM : mass M ≤ C₂ * x := by
    apply moderate N hN M (stablePrimes_of_le hMA hStable)
    · intro p hp
      exact (Nat.cast_le.mpr (Multiset.count_le_of_le p hMA)).trans (Multiset.mem_filter.mp hp).2
    · exact fun p hp => hCut p (Multiset.mem_of_le hMA hp)
    · exact fun S hSM hS => hGap S (hSM.trans hMA) hS
  have hLocal (p : ℕ) (hp : p ∈ H) :
      a * Real.sqrt p * Real.log p < (H.count p : ℝ) ∧ cap p < (H.count p : ℝ) / p := by
    obtain ⟨hpV, hnotNear⟩ := Multiset.mem_filter.mp hp
    have hnotLight := (Multiset.mem_filter.mp hpV).2
    have hCount : H.count p = A.count p := by
      dsimp [H, V]
      rw [Multiset.count_filter_of_pos (p := fun q => ¬near q) (a := p) hnotNear,
        Multiset.count_filter_of_pos (p := fun q => ¬light q) (a := p) hnotLight]
    rw [hCount]
    exact ⟨lt_of_not_ge hnotNear, lt_of_not_ge hnotLight⟩
  refine ⟨H, hHA, stablePrimes_of_le hHA hStable, fun p hp => hCut p (Multiset.mem_of_le hHA hp),
    fun S hSH hS => hGap S (hSH.trans hHA) hS, hLocal, ?_, ?_⟩
  · have hlog := logBudget N hN A hStable hCut hGap H.toFinset
      (fun p hp => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hHA (Multiset.mem_toFinset.mp hp))) (by
        intro p hp
        have hpH := Multiset.mem_toFinset.mp hp
        exact (hLocal p hpH).2.le.trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Multiset.count_le_of_le p hHA)) (Nat.cast_nonneg _)))
    exact hlog.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x))
  · have hSplit : mass A = mass L + (mass M + mass H) := by
      rw [mass_filter_split A light, mass_filter_split V near]
    change _ ≤ mass H + (C₁ + C₂ + C₃) * x
    rw [hSplit, add_mul, add_mul]
    linarith only [hL, hM, mul_nonneg hC₃ hx.le]

/-- A mass bound on the remaining heavy prime support implies the full stable
prime-denominator case of Erdős 312. -/
theorem exponent_of_heavy_prime_bound (a : ℝ) (ha : 0 < a)
    (heavyBound : ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℝ, 2 < N → ∀ H : Multiset ℕ,
        stablePrimes H → (∀ p ∈ H, (p : ℝ) < N) → gap H N⁻¹ →
        (∀ p ∈ H, a * Real.sqrt p * Real.log p < (H.count p : ℝ) ∧
          logCap a (Real.log N) p < (H.count p : ℝ) / p) →
        (∑ p ∈ H.toFinset, Real.log p) ≤ D * (Real.log N) ^ 2 →
        mass H ≤ C * Real.log N) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
      stablePrimes A → K < mass A →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 := by
  have hInterval : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → True → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
        mass A ≤ C * Real.log N := by
    obtain ⟨D, hD, reduce⟩ := reduce_to_heavy_primes a ha
    obtain ⟨C, hC, bound⟩ := heavyBound D hD
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    intro N hN A hA _ hCut hGap
    obtain ⟨H, _, hStable, hCutH, hGapH, hHeavy, hLog, hMass⟩ := reduce N hN A hA hCut hGap
    exact hMass.trans (by rw [add_mul]; exact add_le_add (bound N hN H hStable hCutH hGapH hHeavy hLog) le_rfl)
  obtain ⟨c, hc, result⟩ := exponential_of_prime_interval_bound (fun ⦃_ _⦄ _ _ => True.intro) hInterval
  exact ⟨c, hc, fun K hK A hA hMass => result K hK A hA True.intro hMass⟩

end Erdos312WeightedPrime

end

section

open scoped BigOperators

namespace Erdos312WeightedPrime

open Erdos312Composite Erdos312FourierMoments

def retainedLargePrimeEstimate : Prop :=
  ∃ B C1 C2 : ℝ, 1 ≤ B ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
    ∀ (N L : ℝ), 2 < N → 1 ≤ L → L ≤ Real.log N → ∀ D : Multiset ℕ,
      (∀ n ∈ D, (n : ℝ) < N) → gap D N⁻¹ → ∀ (E : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ E, p ∈ D ∧ p.Prime ∧ 2 * (B * Real.log N) ≤ (p : ℝ) ∧
        (B * Real.log N)⁻¹ ≤ sample p (D.count p)) →
      (∀ p, 0 ≤ w p) → (∀ p ∈ E, w p ≤ 1 ∧ L ≤ Real.log p) →
      (∑ p ∈ E, w p) ≤ C1 * Real.log N +
        C2 * (Real.log N) ^ 2 * Real.sqrt (Real.log (Real.exp 1 + Real.log N)) / (L * Real.sqrt L)

def largePrimeIntervalEstimate : Prop :=
  ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
    ∀ (N L : ℝ), 2 < N → 1 ≤ L → L ≤ Real.log N → ∀ D : Multiset ℕ,
      stablePrimes D → (∀ p ∈ D, (p : ℝ) < N) → (∀ p ∈ D, L ≤ Real.log p) → gap D N⁻¹ →
      mass D ≤ C1 * Real.log N +
        C2 * (Real.log N) ^ 2 * Real.sqrt (Real.log (Real.exp 1 + Real.log N)) / (L * Real.sqrt L)

private theorem mass_as_count_sum (D : Multiset ℕ) : mass D = ∑ p ∈ D.toFinset, (D.count p : ℝ) / p := by
  simpa only [mass, nsmul_eq_mul, div_eq_mul_inv] using
    Finset.sum_multiset_map_count D (fun p : ℕ => (p : ℝ)⁻¹)

private theorem mass_split (D : Multiset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    mass D = mass (D.filter P) + mass (D.filter fun p => ¬P p) := by
  rw [← mass_add, Multiset.filter_add_not]

/-- Low-weight and small denominators absorb into the logarithmic term. -/
theorem large_prime_interval_estimate_of_retained (h : retainedLargePrimeEstimate) : largePrimeIntervalEstimate := by
  classical
  obtain ⟨B, C1, C2, hB, hC1, hC2, retained⟩ := h
  obtain ⟨CL, hCL, lightBound⟩ := prime_light_mass_bound
  refine ⟨CL + 2 * B + C1, C2, by positivity, hC2, ?_⟩
  intro N L hN hL hxL D hStable hCut hLarge hGap
  let x := Real.log N
  let ell := B * x
  let w := fun p : ℕ => (D.count p : ℝ) / p
  let light := fun p : ℕ => w p < ell⁻¹
  let small := fun p : ℕ => (p : ℝ) < 2 * ell
  let P := D.filter light
  let V := D.filter (fun p => ¬light p)
  let Q := V.filter small
  let R := V.filter (fun p => ¬small p)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hx : 0 < x := Real.log_pos (by linarith)
  have hell : 0 < ell := mul_pos hBpos hx
  have hxell : x ≤ ell := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB hx.le
  have hPD : P ≤ D := Multiset.filter_le _ _
  have hVD : V ≤ D := Multiset.filter_le _ _
  have hQD : Q ≤ D := (Multiset.filter_le _ _).trans hVD
  have hRD : R ≤ D := (Multiset.filter_le _ _).trans hVD
  have hPmass : mass P ≤ CL * x := by
    apply lightBound N hN P
    · intro p hp
      obtain ⟨hpD, hpLight⟩ := Multiset.mem_filter.mp hp
      obtain ⟨hpPrime, hpCount⟩ := stablePrimes_of_le hPD hStable p hp
      refine ⟨hpPrime, hCut p hpD, hpCount, ?_⟩
      change ((D.filter light).count p : ℝ) / p ≤ x⁻¹
      rw [Multiset.count_filter_of_pos (p := light) (a := p) hpLight]
      exact hpLight.le.trans (inv_anti₀ hx hxell)
    · exact fun S hSP hs => hGap S (hSP.trans hPD) hs
  have hQmass : mass Q ≤ 2 * ell := by
    have hSQ := stablePrimes_of_le hQD hStable
    have hsubset : Q.toFinset ⊆ Finset.Icc 1 ⌊2 * ell⌋₊ := by
      intro p hp
      have hpQ := Multiset.mem_toFinset.mp hp
      have hpSmall : (p : ℝ) < 2 * ell := (Multiset.mem_filter.mp hpQ).2
      exact Finset.mem_Icc.mpr ⟨(hSQ p hpQ).1.one_lt.le, Nat.le_floor hpSmall.le⟩
    calc
      _ = ∑ p ∈ Q.toFinset, (Q.count p : ℝ) / p := mass_as_count_sum Q
      _ ≤ ∑ _p ∈ Q.toFinset, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpPrime, hpCount⟩ := hSQ p (Multiset.mem_toFinset.mp hp)
        exact (div_le_one (by exact_mod_cast hpPrime.pos)).mpr (by exact_mod_cast hpCount.le)
      _ = (Q.toFinset.card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 ⌊2 * ell⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset
      _ = (⌊2 * ell⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ _ := Nat.floor_le (by positivity)
  have hRdata (p : ℕ) (hp : p ∈ R.toFinset) : p ∈ D ∧ p.Prime ∧ 2 * ell ≤ (p : ℝ) ∧
      ell⁻¹ ≤ sample p (D.count p) := by
    obtain ⟨hpV, hpNotSmall⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
    obtain ⟨hpD, hpNotLight⟩ := Multiset.mem_filter.mp hpV
    exact ⟨hpD, (hStable p hpD).1, le_of_not_gt hpNotSmall, le_of_not_gt hpNotLight⟩
  have hRmass : mass R = ∑ p ∈ R.toFinset, w p := by
    rw [mass_as_count_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpV, hpBig⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
    have hpHeavy := (Multiset.mem_filter.mp hpV).2
    change (((V.filter fun q => ¬small q).count p : ℝ) / p) = _
    rw [Multiset.count_filter_of_pos (p := fun q => ¬small q) (a := p) hpBig]
    change (((D.filter fun q => ¬light q).count p : ℝ) / p) = _
    rw [Multiset.count_filter_of_pos (p := fun q => ¬light q) (a := p) hpHeavy]
  have hRupper := retained N L hN hL hxL D hCut hGap R.toFinset w hRdata
    (fun p => by dsimp [w]; positivity) (fun p hp => by
      obtain ⟨hpD, hpPrime, _, _⟩ := hRdata p hp
      exact ⟨(div_le_one (by exact_mod_cast hpPrime.pos)).mpr (by exact_mod_cast (hStable p hpD).2.le), hLarge p hpD⟩)
  have hSplit : mass D = mass P + (mass Q + mass R) := by
    rw [mass_split D light, mass_split V small]
  rw [hSplit, hRmass]
  calc
    _ ≤ CL * x + (2 * ell + (C1 * x + C2 * x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) /
        (L * Real.sqrt L))) := add_le_add hPmass (add_le_add hQmass hRupper)
    _ = _ := by change _ = (CL + 2 * B + C1) * x + _; dsimp [ell]; ring

noncomputable def largePrimeCutoffLog (d K : ℝ) : ℝ :=
  max 1 (d * (K ^ 2 * Real.log (Real.exp 1 + K)) ^ (1 / 3 : ℝ))

noncomputable def largePrimePart (A : Multiset ℕ) (L : ℝ) : Multiset ℕ :=
  A.filter fun p => L ≤ Real.log p

private theorem cutoff_product_lower {d K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    (d * Real.sqrt d) * K * Real.sqrt (Real.log (Real.exp 1 + K)) ≤
      largePrimeCutoffLog d K * Real.sqrt (largePrimeCutoffLog d K) := by
  let z := Real.log (Real.exp 1 + K)
  let T := K ^ 2 * z
  let R := T ^ (1 / 3 : ℝ)
  have hlog : 0 < z := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (le_add_of_nonneg_right hK.le))
  have hT : 0 ≤ T := mul_nonneg (sq_nonneg K) hlog.le
  have hR : 0 ≤ R := Real.rpow_nonneg hT _
  have hcub : R ^ 3 = T := by
    change (T ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = T
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
    norm_num
  have hprod : R * Real.sqrt R = Real.sqrt T := by
    apply (sq_eq_sq₀ (mul_nonneg hR (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    calc
      _ = R ^ 3 := by rw [mul_pow, Real.sq_sqrt hR]; ring
      _ = T := hcub
      _ = _ := (Real.sq_sqrt hT).symm
  have hRle : d * R ≤ largePrimeCutoffLog d K := le_max_right _ _
  calc
    _ = (d * Real.sqrt d) * Real.sqrt T := by
      change (d * Real.sqrt d) * K * Real.sqrt z = _
      rw [show T = K ^ 2 * z by rfl, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
      ring
    _ = (d * R) * Real.sqrt (d * R) := by
      rw [← hprod, Real.sqrt_mul hd.le]
      ring
    _ ≤ _ := mul_le_mul hRle (Real.sqrt_le_sqrt hRle) (Real.sqrt_nonneg _) (zero_le_one.trans (le_max_left _ _))

private theorem normalized_tail_factor_le {d K x : ℝ} (hd : 0 < d) (hx : 0 < x) (hxK : x ≤ K) :
    x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) /
      (largePrimeCutoffLog d K * Real.sqrt (largePrimeCutoffLog d K)) ≤ x / (d * Real.sqrt d) := by
  let L := largePrimeCutoffLog d K
  let q := Real.sqrt (Real.log (Real.exp 1 + K))
  let D := d * Real.sqrt d
  have hK := hx.trans_le hxK
  have hD : 0 < D := mul_pos hd (Real.sqrt_pos.2 hd)
  have hq : 0 < q := by
    apply Real.sqrt_pos.mpr (Real.log_pos ?_)
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (le_add_of_nonneg_right hK.le)
  have hqle : Real.sqrt (Real.log (Real.exp 1 + x)) ≤ q :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (add_le_add le_rfl hxK))
  have hden : 0 < D * K * q := mul_pos (mul_pos hD hK) hq
  have hdenle : D * K * q ≤ L * Real.sqrt L := cutoff_product_lower hd hK
  calc
    _ ≤ x ^ 2 * q / (L * Real.sqrt L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqle (sq_nonneg _)) (hden.trans_le hdenle).le
    _ ≤ x ^ 2 * q / (D * K * q) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hq.le) hden hdenle
    _ = x ^ 2 / (D * K) := by field_simp [hD.ne', hK.ne', hq.ne']
    _ = (x ^ 2 / K) / D := by rw [div_div, mul_comm K]
    _ ≤ x / D := by
      apply div_le_div_of_nonneg_right _ hD.le
      apply (div_le_iff₀ hK).mpr
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hxK hx.le

/-- An input with a fixed positive mass share at the logarithmic cutoff has an exponential gap bound. -/
theorem exponential_of_large_prime_interval_estimate {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ)
    (h : largePrimeIntervalEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 2 / ρ ≤ K → ∀ A : Multiset ℕ,
      stablePrimes A → ρ * K ≤ mass (largePrimePart A (largePrimeCutoffLog d K)) →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 := by
  obtain ⟨C1, C2, hC1, hC2, tail⟩ := h
  let C := C1 + C2 / (d * Real.sqrt d)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let c := min 1 (ρ / (4 * (C + 1)))
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨c, hc, ?_⟩
  intro K hK A hA hMass
  let L := largePrimeCutoffLog d K
  let D := largePrimePart A L
  have hDA : D ≤ A := Multiset.filter_le _ _
  have hD := stablePrimes_of_le hDA hA
  have hL : 1 ≤ L := le_max_left _ _
  have hKpos : 0 < K := (by positivity : 0 < 2 / ρ).trans_le hK
  have hKMass : 2 ≤ ρ * K := by rw [mul_comm]; exact (div_le_iff₀ hρ).mp hK
  obtain ⟨S, hSD, hS, hMax⟩ := exists_maximal_subsum D
  refine ⟨S, hSD.trans hDA, ?_, hS⟩
  by_cases hExact : mass S = 1
  · linarith only [hExact, Real.exp_pos (-(c * K))]
  let δ := 1 - mass S
  let N := δ⁻¹
  let x := Real.log N
  let R := D - S
  have hδ : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hS hExact)
  have hRD : R ≤ D := Multiset.sub_le_self _ _
  have hStable := stablePrimes_of_le hRD hD
  have hAdd : mass R + mass S = mass D := by rw [← mass_add, Multiset.sub_add_cancel hSD]
  have hRne : R ≠ 0 := by
    intro heq
    rw [heq, mass_zero, zero_add] at hAdd
    change ρ * K ≤ mass D at hMass
    linarith only [hAdd, hS, hKMass, hMass]
  have hCut : ∀ p ∈ R, (p : ℝ) < N := prime_cutoff hSD hD hMax hδ
  have hLarge (p : ℕ) (hp : p ∈ R) : L ≤ Real.log p :=
    (Multiset.mem_filter.mp (Multiset.mem_of_le hRD hp)).2
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hRne
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hStable p hp).1.two_le
  have hN : 2 < N := hp2.trans_lt (hCut p hp)
  have hx : 0 < x := Real.log_pos (by linarith)
  have hxL : L ≤ x := (hLarge p hp).trans (Real.log_lt_log (by linarith) (hCut p hp)).le
  have hGap : gap R N⁻¹ := by
    intro T hTR ht
    simpa [N, δ] using hMax T (hTR.trans hRD) ht
  have hMargin : c * K < x := by
    by_contra! hle
    have hxK : x ≤ K := hle.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show c ≤ 1 from min_le_left _ _) hKpos.le)
    have hsmall : C * x ≤ ρ * K / 4 := by
      have hCsmall := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp
        (show c ≤ ρ / (4 * (C + 1)) from min_le_right _ _)
      have h4 : 4 * (C * c) ≤ ρ := by nlinarith only [hCsmall, hc.le]
      calc
        _ ≤ C * (c * K) := mul_le_mul_of_nonneg_left hle hC
        _ = (4 * (C * c) * K) / 4 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hKpos.le) (by norm_num)
    have hMupper : mass R ≤ C * x := by
      calc
        _ ≤ C1 * x + C2 * x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) / (L * Real.sqrt L) :=
          tail N L hN hL hxL R hStable hCut hLarge hGap
        _ = C1 * x + C2 * (x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) / (L * Real.sqrt L)) := by ring
        _ ≤ C1 * x + C2 * (x / (d * Real.sqrt d)) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (normalized_tail_factor_le hd hx hxK) hC2)
        _ = _ := by dsimp [C]; ring
    change ρ * K ≤ mass D at hMass
    linarith only [hMass, hMupper, hsmall, hAdd, hS, hKMass]
  have hExp := Real.exp_lt_exp.mpr (neg_lt_neg hMargin)
  change Real.exp (-Real.log δ⁻¹) < _ at hExp
  rw [Real.log_inv, neg_neg, Real.exp_log hδ] at hExp
  change 1 - mass S < _ at hExp
  linarith only [hExp]

end Erdos312WeightedPrime

end

section

open scoped BigOperators

namespace Erdos312WeightedPrime

open Erdos312Composite

private theorem cutoff_scale_bound {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) /
      (largePrimeCutoffLog d x * Real.sqrt (largePrimeCutoffLog d x)) ≤ x / (d * Real.sqrt d) := by
  let z := Real.log (Real.exp 1 + x)
  let T := x ^ 2 * z
  let R := T ^ (1 / 3 : ℝ)
  let L := largePrimeCutoffLog d x
  have hz : 0 < z := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (le_add_of_nonneg_right hx.le))
  have hT : 0 ≤ T := mul_nonneg (sq_nonneg x) hz.le
  have hR : 0 ≤ R := Real.rpow_nonneg hT _
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hRle : d * R ≤ L := le_max_right _ _
  have hcube : R ^ 3 = T := by
    change (T ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = T
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
    norm_num
  have hden : d * Real.sqrt d * x * Real.sqrt z ≤ L * Real.sqrt L := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg hL (Real.sqrt_nonneg _))).mp
    calc
      _ = d ^ 3 * T := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hz.le]
        dsimp [T]
        ring
      _ = (d * R) ^ 3 := by rw [mul_pow, hcube]
      _ ≤ L ^ 3 := pow_le_pow_left₀ (mul_nonneg hd.le hR) hRle 3
      _ = _ := by rw [mul_pow, Real.sq_sqrt hL]; ring
  have hdenPos : 0 < d * Real.sqrt d * x * Real.sqrt z := by positivity
  calc
    _ ≤ x ^ 2 * Real.sqrt z / (d * Real.sqrt d * x * Real.sqrt z) :=
      div_le_div_of_nonneg_left (by positivity) hdenPos hden
    _ = _ := by field_simp [hd.ne', (Real.sqrt_pos.mpr hd).ne', hx.ne', (Real.sqrt_pos.mpr hz).ne']

/-- Only the medium-sized part of the heavy prime support is needed for the remaining case. -/
theorem reduce_to_medium_heavy_primes (a d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (tailEstimate : largePrimeIntervalEstimate) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
      ∃ H ≤ A, stablePrimes H ∧ (∀ p ∈ H, (p : ℝ) < N) ∧ gap H N⁻¹ ∧
        (∀ p ∈ H, a * Real.sqrt p * Real.log p < (H.count p : ℝ) ∧
          logCap a (Real.log N) p < (H.count p : ℝ) / p ∧
          Real.log p < largePrimeCutoffLog d (Real.log N)) ∧
        (∑ p ∈ H.toFinset, Real.log p) ≤ D * (Real.log N) ^ 2 ∧
        mass A ≤ mass H + D * Real.log N := by
  classical
  obtain ⟨D₀, hD₀, heavy⟩ := reduce_to_heavy_primes a ha
  obtain ⟨C1, C2, hC1, hC2, tail⟩ := tailEstimate
  let C := C1 + C2 / (d * Real.sqrt d)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨D₀ + C, add_nonneg hD₀ hC, ?_⟩
  intro N hN A hA hCut hGap
  obtain ⟨H, hHA, hStable, hCutH, hGapH, hheavy, hLog, hMass⟩ := heavy N hN A hA hCut hGap
  let x := Real.log N
  let L := largePrimeCutoffLog d x
  let large := fun p : ℕ => L ≤ Real.log p
  let Q := H.filter large
  let R := H.filter (fun p => ¬large p)
  have hx : 0 < x := Real.log_pos (by linarith)
  have hL : 1 ≤ L := le_max_left _ _
  have hQH : Q ≤ H := Multiset.filter_le _ _
  have hRH : R ≤ H := Multiset.filter_le _ _
  have hQmass : mass Q ≤ C * x := by
    by_cases hQ : Q = 0
    · rw [hQ, mass_zero]
      exact mul_nonneg hC hx.le
    · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hQ
      have hpH := (Multiset.mem_filter.mp hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hStable p hpH).1.pos
      have hxL : L ≤ x := ((Multiset.mem_filter.mp hp).2).trans (Real.log_lt_log hp0 (hCutH p hpH)).le
      have hUpper := tail N L hN hL hxL Q (stablePrimes_of_le hQH hStable)
        (fun p hp => hCutH p (Multiset.mem_of_le hQH hp))
        (fun p hp => (Multiset.mem_filter.mp hp).2)
        (fun S hSQ hS => hGapH S (hSQ.trans hQH) hS)
      calc
        _ ≤ C1 * x + C2 * x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) / (L * Real.sqrt L) := hUpper
        _ = C1 * x + C2 * (x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) / (L * Real.sqrt L)) := by ring
        _ ≤ C1 * x + C2 * (x / (d * Real.sqrt d)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (cutoff_scale_bound hd hx) hC2)
        _ = _ := by dsimp [C]; ring
  have hLocal (p : ℕ) (hp : p ∈ R) : a * Real.sqrt p * Real.log p < (R.count p : ℝ) ∧
      logCap a x p < (R.count p : ℝ) / p ∧ Real.log p < L := by
    obtain ⟨hpH, hpNotLarge⟩ := Multiset.mem_filter.mp hp
    have hCount : R.count p = H.count p := Multiset.count_filter_of_pos hpNotLarge
    rw [hCount]
    exact ⟨(hheavy p hpH).1, (hheavy p hpH).2, lt_of_not_ge hpNotLarge⟩
  refine ⟨R, hRH.trans hHA, stablePrimes_of_le hRH hStable,
    fun p hp => hCutH p (Multiset.mem_of_le hRH hp),
    fun S hSR hS => hGapH S (hSR.trans hRH) hS, hLocal, ?_, ?_⟩
  · have hSupp : R.toFinset ⊆ H.toFinset := fun p hp =>
      Multiset.mem_toFinset.mpr (Multiset.mem_of_le hRH (Multiset.mem_toFinset.mp hp))
    calc
      _ ≤ ∑ p ∈ H.toFinset, Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg hSupp (fun p _ _ => Real.log_natCast_nonneg p)
      _ ≤ D₀ * x ^ 2 := hLog
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (sq_nonneg x)
  · have hSplit : mass Q + mass R = mass H := by rw [← mass_add, Multiset.filter_add_not]
    change _ ≤ mass R + (D₀ + C) * x
    rw [add_mul]
    linarith only [hMass, hSplit, hQmass]

/-- Controlling the remaining medium heavy primes suffices for all stable prime denominators. -/
theorem exponent_of_medium_heavy_prime_bound (a d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (tailEstimate : largePrimeIntervalEstimate)
    (mediumHeavyBound : ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℝ, 2 < N → ∀ H : Multiset ℕ,
        stablePrimes H → (∀ p ∈ H, (p : ℝ) < N) → gap H N⁻¹ →
        (∀ p ∈ H, a * Real.sqrt p * Real.log p < (H.count p : ℝ) ∧
          logCap a (Real.log N) p < (H.count p : ℝ) / p ∧
          Real.log p < largePrimeCutoffLog d (Real.log N)) →
        (∑ p ∈ H.toFinset, Real.log p) ≤ D * (Real.log N) ^ 2 → mass H ≤ C * Real.log N) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
      stablePrimes A → K < mass A →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 := by
  have hInterval : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → True → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
        mass A ≤ C * Real.log N := by
    obtain ⟨D, hD, reduce⟩ := reduce_to_medium_heavy_primes a d ha hd tailEstimate
    obtain ⟨C, hC, bound⟩ := mediumHeavyBound D hD
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    intro N hN A hA _ hCut hGap
    obtain ⟨H, _, hStable, hCutH, hGapH, hHeavy, hLog, hMass⟩ := reduce N hN A hA hCut hGap
    exact hMass.trans (by rw [add_mul]; exact add_le_add (bound N hN H hStable hCutH hGapH hHeavy hLog) le_rfl)
  obtain ⟨c, hc, result⟩ := exponential_of_prime_interval_bound (fun ⦃_ _⦄ _ _ => True.intro) hInterval
  exact ⟨c, hc, fun K hK A hA hMass => result K hK A hA True.intro hMass⟩

end Erdos312WeightedPrime

end

section

/-! The height, rounded radius, and sampling bounds for the rare-frequency estimate. -/

namespace Erdos312RareFrequencyScales

noncomputable def heightBound (N : ℝ) : ℕ := ⌈N ^ 3⌉₊

noncomputable def roundedRadius (R : ℝ) : ℕ := ⌈R + 1⌉₊

noncomputable def sampleSize (x L : ℝ) : ℕ := ⌈(3 * x + Real.log 2) / L⌉₊

theorem height_pos (N : ℝ) (hN : 0 < N) : 0 < heightBound N :=
  Nat.one_le_ceil_iff.mpr (pow_pos hN 3)

theorem radius_add_one_le_roundedRadius (R : ℝ) : R + 1 ≤ (roundedRadius R : ℝ) :=
  Nat.le_ceil _

theorem sampleSize_pos (x L : ℝ) (hx : 0 ≤ x) (hL : 0 < L) : 0 < sampleSize x L :=
  Nat.one_le_ceil_iff.mpr (div_pos (add_pos_of_nonneg_of_pos (by positivity)
    (Real.log_pos (by norm_num))) hL)

theorem log_height_lt_sampleSize_mul (N L : ℝ) (hN : 0 < N)
    (hx : Real.log 2 ≤ Real.log N) (hL : 0 < L) :
    Real.log (heightBound N : ℝ) < (sampleSize (Real.log N) L : ℝ) * L := by
  have hN₂ : (2 : ℝ) ≤ N := (Real.log_le_log_iff (by norm_num) hN).mp hx
  have hcube : (2 : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ (by norm_num) hN₂ 3
  have hceil : (heightBound N : ℝ) < N ^ 3 + 1 := Nat.ceil_lt_add_one (pow_nonneg hN.le 3)
  have hlt : (heightBound N : ℝ) < 2 * N ^ 3 := by linarith only [hceil, hcube]
  have hH : 0 < (heightBound N : ℝ) := by exact_mod_cast height_pos N hN
  have hlog := Real.log_lt_log hH hlt
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hN.ne'), Real.log_pow] at hlog
  norm_num at hlog
  have hsample : 3 * Real.log N + Real.log 2 ≤ (sampleSize (Real.log N) L : ℝ) * L :=
    (div_le_iff₀ hL).mp (Nat.le_ceil _)
  linarith only [hlog, hsample]

theorem sampleSize_le (x L : ℝ) (hx : Real.log 2 ≤ x) (hL : 0 < L) (hLx : L ≤ x) :
    (sampleSize x L : ℝ) ≤ 5 * x / L := by
  have hx₀ : 0 ≤ x := (Real.log_nonneg (by norm_num)).trans hx
  have hceil : (sampleSize x L : ℝ) < (3 * x + Real.log 2) / L + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (add_nonneg (by positivity) (Real.log_nonneg (by norm_num))) hL.le)
  have hone : 1 ≤ x / L := (le_div_iff₀ hL).mpr (by simpa only [one_mul] using hLx)
  calc
    _ ≤ (3 * x + Real.log 2) / L + 1 := hceil.le
    _ ≤ 4 * x / L + x / L := add_le_add
      (div_le_div_of_nonneg_right (by linarith only [hx]) hL.le) hone
    _ = _ := by ring

theorem floor_frequency_bounds (N t : ℝ) (ht : |t| ≤ N ^ 3) :
    0 ≤ ⌊|t| / (2 * Real.pi)⌋ ∧ ⌊|t| / (2 * Real.pi)⌋ ≤ (heightBound N : ℤ) := by
  have hperiod : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨Int.floor_nonneg.mpr (by positivity), ?_⟩
  have hfloor := Int.floor_le (|t| / (2 * Real.pi))
  have hphase := div_le_self (abs_nonneg t) hperiod
  exact_mod_cast hfloor.trans (hphase.trans (ht.trans (Nat.le_ceil (N ^ 3))))

theorem exists_prefactor_bound (B κ : ℝ) (hB : 1 ≤ B) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x L : ℝ, Real.log 2 ≤ x → 1 ≤ L → L ≤ x →
      16 * (4 * Real.pi) * (4 * (2 * (roundedRadius (κ * B * x) : ℝ) + 1)) ^ sampleSize x L ≤
        Real.exp (C * x * Real.log (Real.exp 1 + x) / L) := by
  let A := 8 * κ * B + 20
  let P := 16 * (4 * Real.pi)
  let C := Real.log P + 5 * (Real.log A + 1)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hA₁ : 1 ≤ A := by
    dsimp only [A]
    nlinarith only [mul_nonneg hκ.le hB₀]
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA₁
  have hP₁ : 1 < P := by
    dsimp only [P]
    linarith only [Real.pi_gt_three]
  have hP : 0 < P := zero_lt_one.trans hP₁
  have hlogP : 0 < Real.log P := Real.log_pos hP₁
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C]
    linarith only [hlogP, hlogA]
  intro x L hx hL₁ hLx
  let y := Real.log (Real.exp 1 + x)
  let q := x / L
  let d := roundedRadius (κ * B * x)
  let b : ℝ := 4 * (2 * (d : ℝ) + 1)
  let k := sampleSize x L
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hx₁ : 1 ≤ x := hL₁.trans hLx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hq : 1 ≤ q := (le_div_iff₀ hL).mpr (by simpa only [one_mul] using hLx)
  have hy : 1 ≤ y := calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ y := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hx₀.le)
  have hqy : 1 ≤ q * y := hy.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (zero_le_one.trans hy))
  have hd : (d : ℝ) < κ * B * x + 2 := by
    have hD := Nat.ceil_lt_add_one (by positivity : 0 ≤ κ * B * x + 1)
    dsimp only [d, roundedRadius]
    linarith only [hD]
  have hb₁ : 1 ≤ b := by
    dsimp only [b]
    linarith only [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  have hlogb : Real.log b ≤ (Real.log A + 1) * y := calc
    _ ≤ Real.log (A * x) := Real.log_le_log hb (by dsimp only [b, A]; nlinarith only [hd, hx₁])
    _ = Real.log A + Real.log x := Real.log_mul hA.ne' hx₀.ne'
    _ ≤ Real.log A + y := add_le_add le_rfl
      (Real.log_le_log hx₀ (le_add_of_nonneg_left (Real.exp_pos 1).le))
    _ ≤ _ := by nlinarith only [mul_nonneg hlogA (sub_nonneg.mpr hy)]
  have hfirst : Real.log P ≤ Real.log P * (q * y) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hqy hlogP.le
  have hsecond : (k : ℝ) * Real.log b ≤ (5 * q) * ((Real.log A + 1) * y) := by
    have hk : (k : ℝ) ≤ 5 * q := by
      simpa only [q, mul_div_assoc] using sampleSize_le x L hx hL hLx
    exact mul_le_mul hk hlogb (Real.log_nonneg hb₁) (by positivity)
  change P * b ^ k ≤ _
  calc
    _ = Real.exp (Real.log P + (k : ℝ) * Real.log b) := by
      rw [Real.exp_add, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hb]
    _ ≤ Real.exp (Real.log P * (q * y) + (5 * q) * ((Real.log A + 1) * y)) :=
      Real.exp_le_exp.mpr (add_le_add hfirst hsecond)
    _ = _ := by
      congr 1
      dsimp only [C, q, y]
      ring

end Erdos312RareFrequencyScales

end

section

open MeasureTheory

namespace Erdos312FourierError

theorem integrableOn_exception_of_bound {f : ℝ → ℂ} {U : Set ℝ} {b : ℝ}
    (hU : MeasurableSet U) (hfinite : volume U < ⊤)
    (hmeas : AEStronglyMeasurable f (volume.restrict U)) (hbound : ∀ t ∈ U, ‖f t‖ ≤ b) :
    IntegrableOn f U volume := by
  have hconst : IntegrableOn (fun _ : ℝ => b) U volume := integrableOn_const hfinite.ne
  apply Integrable.mono hconst hmeas
  rw [ae_restrict_iff' hU]
  exact ae_of_all _ fun t ht => (hbound t ht).trans (by simpa only [Real.norm_eq_abs] using le_abs_self b)

/-- A bounded correction on an exceptional set adds its norm bound times its measure. -/
theorem integral_frequency_error_bound_with_exception (F ψ : ℝ → ℂ) {N ℓ v η b : ℝ}
    (NBig : 1 ≤ N) (ℓBig : 1 ≤ ℓ) (ηPos : 0 < η) (vBound : (16 * ℓ)⁻¹ ≤ v)
    (FBound : ∀ u : ℝ, ‖F u‖ ≤ 16 / (1 + u ^ 2))
    (ψBound : ∀ t : ℝ, ‖ψ t‖ ≤ 1)
    (low : ∀ t : ℝ, |t| ≤ η * ℓ → ‖ψ t - gaussian v t‖ ≤ envelope ℓ v t)
    (U : Set ℝ) (hU : MeasurableSet U) (hfinite : volume U < ⊤)
    (hUhigh : ∀ t ∈ U, η * ℓ < |t|)
    (middle : ∀ t : ℝ, η * ℓ < |t| → |t| ≤ N ^ 3 → t ∉ U → ‖ψ t‖ ≤ (N ^ 2)⁻¹)
    (hbound : ∀ t ∈ U, ‖F (t / N) * ψ t‖ ≤ b)
    (hintU : IntegrableOn (fun t : ℝ => F (t / N) * ψ t) U volume)
    (hint : Integrable (fun t : ℝ => F (t / N) * (ψ t - gaussian v t))) :
    ‖∫ t : ℝ, F (t / N) * (ψ t - gaussian v t)‖ ≤
      (8192 * Real.exp 1 + 1056 / η + 32) + b * volume.real U := by
  classical
  let ψ₀ := Uᶜ.indicator ψ
  let f : ℝ → ℂ := fun t => F (t / N) * (ψ t - gaussian v t)
  let f₀ : ℝ → ℂ := fun t => F (t / N) * (ψ₀ t - gaussian v t)
  let correction := U.indicator (fun t : ℝ => F (t / N) * ψ t)
  have hψin (t : ℝ) (ht : t ∈ U) : ψ₀ t = 0 :=
    Set.indicator_of_notMem (by simpa only [Set.mem_compl_iff, not_not] using ht) _
  have hψout (t : ℝ) (ht : t ∉ U) : ψ₀ t = ψ t := Set.indicator_of_mem ht _
  have hcorr : Integrable correction := (integrable_indicator_iff hU).2 hintU
  have hEq (t : ℝ) : f₀ t + correction t = f t := by
    by_cases ht : t ∈ U
    · simp only [f₀, hψin t ht, zero_sub, correction, Set.indicator_of_mem ht, f]
      ring
    · simp only [f₀, hψout t ht, correction, Set.indicator_of_notMem ht, add_zero, f]
  have hInt₀ : Integrable f₀ := by
    apply (hint.sub hcorr).congr
    exact ae_of_all _ fun t => (eq_sub_of_add_eq (hEq t)).symm
  have hψ₀ (t : ℝ) : ‖ψ₀ t‖ ≤ 1 := by
    by_cases ht : t ∈ U
    · rw [hψin t ht, norm_zero]
      exact zero_le_one
    · rw [hψout t ht]
      exact ψBound t
  have hlow (t : ℝ) (ht : |t| ≤ η * ℓ) : ‖ψ₀ t - gaussian v t‖ ≤ envelope ℓ v t := by
    have hnot : t ∉ U := fun hin => (not_lt_of_ge ht) (hUhigh t hin)
    rw [hψout t hnot]
    exact low t ht
  have hmiddle (t : ℝ) (ht : η * ℓ < |t|) (htN : |t| ≤ N ^ 3) : ‖ψ₀ t‖ ≤ (N ^ 2)⁻¹ := by
    by_cases hin : t ∈ U
    · rw [hψin t hin, norm_zero]
      positivity
    · rw [hψout t hin]
      exact middle t ht htN hin
  have hmain := integral_frequency_error_bound F ψ₀ NBig ℓBig ηPos vBound FBound hψ₀ hlow hmiddle hInt₀
  have hcorrbound : ‖∫ t, correction t‖ ≤ b * volume.real U := by
    change ‖∫ t, U.indicator (fun t : ℝ => F (t / N) * ψ t) t‖ ≤ _
    rw [integral_indicator hU]
    exact norm_setIntegral_le_of_norm_le_const hfinite hbound
  have hsplit : (∫ t, f t) = (∫ t, f₀ t) + ∫ t, correction t := by
    rw [← integral_add hInt₀ hcorr]
    exact integral_congr_ae (ae_of_all _ fun t => (hEq t).symm)
  change ‖∫ t, f t‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hmain hcorrbound)

theorem integral_frequency_error_bound_exception_add_one (F ψ : ℝ → ℂ) {N ℓ v η b : ℝ}
    (NBig : 1 ≤ N) (ℓBig : 1 ≤ ℓ) (ηPos : 0 < η) (vBound : (16 * ℓ)⁻¹ ≤ v)
    (FBound : ∀ u : ℝ, ‖F u‖ ≤ 16 / (1 + u ^ 2))
    (ψBound : ∀ t : ℝ, ‖ψ t‖ ≤ 1)
    (low : ∀ t : ℝ, |t| ≤ η * ℓ → ‖ψ t - gaussian v t‖ ≤ envelope ℓ v t)
    (U : Set ℝ) (hU : MeasurableSet U) (hfinite : volume U < ⊤)
    (hUhigh : ∀ t ∈ U, η * ℓ < |t|)
    (middle : ∀ t : ℝ, η * ℓ < |t| → |t| ≤ N ^ 3 → t ∉ U → ‖ψ t‖ ≤ (N ^ 2)⁻¹)
    (hbound : ∀ t ∈ U, ‖F (t / N) * ψ t‖ ≤ b) (hsmall : b * volume.real U ≤ 1)
    (hintU : IntegrableOn (fun t : ℝ => F (t / N) * ψ t) U volume)
    (hint : Integrable (fun t : ℝ => F (t / N) * (ψ t - gaussian v t))) :
    ‖∫ t : ℝ, F (t / N) * (ψ t - gaussian v t)‖ ≤
      8192 * Real.exp 1 + 1056 / η + 33 := by
  have h := integral_frequency_error_bound_with_exception F ψ NBig ℓBig ηPos vBound FBound ψBound
    low U hU hfinite hUhigh middle hbound hintU hint
  linarith only [h, hsmall]

end Erdos312FourierError

end

section

open scoped BigOperators NNReal

namespace Erdos312WeightedPrime

open Erdos312Composite Erdos312FourierMoments Erdos312FourierBump Erdos312FourierError
open MeasureTheory ProbabilityTheory Erdos312FourierWindow

noncomputable def retainedFactorProduct (E : Finset ℕ) (w : ℕ → ℝ) (ell t : ℝ) : ℂ :=
  ∏ p ∈ E, factor (copyLimit ell p)
    (activation E w (fun n => (copyLimit ell n : ℝ) / n) p) (t / (p : ℝ))

/-- An integrably small exceptional set suffices for the one-sided Fourier contradiction. -/
theorem retained_gap_contradiction :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (N ell : ℝ), 2 < N → L₀ ≤ ell → 2 * ell < N →
    ∀ (D : Multiset ℕ), gap D N⁻¹ → ∀ (E : Finset ℕ) (w : ℕ → ℝ),
    (∀ p ∈ E, p ∈ D ∧ 0 < p ∧ 2 * ell ≤ (p : ℝ) ∧
      ell⁻¹ ≤ sample p (D.count p)) →
    (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) → 8 * ell ≤ ∑ p ∈ E, w p →
    ∀ (U : Set ℝ) (b : ℝ), MeasurableSet U → volume U ≠ ⊤ →
    (∀ t ∈ U, ell / 4 < |t|) →
    (∀ t : ℝ, ell / 4 < |t| → |t| ≤ N ^ 3 → t ∉ U →
      ‖retainedFactorProduct E w ell t‖ ≤ (N ^ 2)⁻¹) →
    (∀ t ∈ U, 16 * ‖retainedFactorProduct E w ell t‖ ≤ b) →
    b * volume.real U ≤ 1 → False := by
  let η : ℝ := 1 / 4
  let err : ℝ := 8192 * Real.exp 1 + 1056 / η + 33
  obtain ⟨L₀, hL₀, positive⟩ := positive_bump_expectation_of_gaussian_error
    (a := 1 / 16) (b := 4) (by norm_num) (by norm_num) err
  refine ⟨L₀, hL₀, ?_⟩
  intro N ell hN hellBig hellN D nogap E w hE hw hM U b hU hFinite hUHigh hMiddle hBound hSmall
  have hN₀ : 0 < N := by linarith
  have hellOne : 1 ≤ ell := hL₀.trans hellBig
  have hell : 0 < ell := zero_lt_one.trans_le hellOne
  let r := copyLimit ell
  let θ := activation E w (fun n => (r n : ℝ) / n)
  have hn (n : ℕ) (hnE : n ∈ E) : 2 * ell ≤ (n : ℝ) := (hE n hnE).2.2.1
  have hnp (n : ℕ) (hnE : n ∈ E) : 0 < n := (hE n hnE).2.1
  have hm (n : ℕ) (hnE : n ∈ E) : ell⁻¹ ≤ sample n (D.count n) := (hE n hnE).2.2.2
  have hwidth (n : ℕ) (hnE : n ∈ E) : (2 * ell)⁻¹ ≤ sample n (r n) ∧ sample n (r n) ≤ ell⁻¹ :=
    (copyLimit_width_bounds hell (hn n hnE)).2
  have hwidth' (n : ℕ) (hnE : n ∈ E) : 1 / (2 * ell) ≤ (r n : ℝ) / n ∧ (r n : ℝ) / n ≤ 1 / ell := by
    simpa only [one_div, sample] using hwidth n hnE
  have hact := activation_bounds E w (fun n => (r n : ℝ) / n) hell
    hw hwidth' hM
  have hθ (n : ℕ) (hnE : n ∈ E) : 0 ≤ θ n ∧ θ n ≤ 1 / 2 := hact.1 n hnE
  have hθone (n : ℕ) (hnE : n ∈ E) : 0 ≤ θ n ∧ θ n ≤ 1 :=
    ⟨(hθ n hnE).1, (hθ n hnE).2.trans (by norm_num)⟩
  have hmean : ∑ n ∈ E, center n (r n) (θ n) = 1 := by
    simp only [center, sample, ← Finset.sum_div]
    exact hact.2.1
  let μ := variableSamplingMeasure E ell θ
  let _ : IsProbabilityMeasure μ := variableSamplingMeasure_isProbability E ell θ hθone
  let V := ∑ n ∈ E, variance n (r n) (θ n)
  obtain ⟨VLow, VHigh⟩ := variable_total_variance E r θ hell hnp hθ hwidth hact.2.2.1 hact.2.2.2.1
  have VPos : 0 < V := (inv_pos.mpr (by positivity : 0 < 16 * ell)).trans_le VLow
  let v : ℝ≥0 := ⟨V, VPos.le⟩
  have hNorm (t : ℝ) : ‖centeredChar μ t‖ = ‖retainedFactorProduct E w ell t‖ := by
    exact variable_centeredChar_norm_eq_product E ell θ hθone hmean t
  have middle (t : ℝ) (ht : η * ell < |t|) (htN : |t| ≤ N ^ 3) (htU : t ∉ U) :
      ‖centeredChar μ t‖ ≤ (N ^ 2)⁻¹ := by
    rw [hNorm]
    exact hMiddle t (by simpa only [η, div_eq_mul_inv, one_mul, mul_comm] using ht) htN htU
  have hHigh (t : ℝ) (ht : t ∈ U) : η * ell < |t| := by
    simpa only [η, div_eq_mul_inv, one_mul, mul_comm] using hUHigh t ht
  have hBound' (t : ℝ) (ht : t ∈ U) : ‖bumpFourier (t / N) * centeredChar μ t‖ ≤ b := by
    have hFourier : ‖bumpFourier (t / N)‖ ≤ 16 :=
      (norm_bumpFourier_le (t / N)).trans (div_le_self (by norm_num) (by nlinarith [sq_nonneg (t / N)]))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hFourier (norm_nonneg _)).trans (by rw [hNorm]; exact hBound t ht)
  have low (t : ℝ) (ht : |t| ≤ η * ell) : ‖centeredChar μ t - gaussian V t‖ ≤ envelope ell V t := by
    change ‖centeredChar (variableSamplingMeasure E ell θ) t - gaussian V t‖ ≤ _
    rw [variable_centeredChar_sampling_factorization E ell θ hθone hmean]
    have hsmall : |t| ≤ ell / 4 := by dsimp [η] at ht; linarith only [ht]
    have hh := variable_gaussian_product_error E r θ hell hnp hθ (fun n hnE => (hwidth n hnE).2) hsmall
    have hG : -(t ^ 2 * V) / 2 = -(V * t ^ 2 / 2) := by ring
    have hExp : -(V * t ^ 2) / 4 = -(V / 4) * t ^ 2 := by ring
    have hEnv : 2 * Real.exp 1 * |t| ^ 3 * V / ell * Real.exp (-(V * t ^ 2) / 4) = envelope ell V t := by
      unfold envelope
      rw [hExp]
      ring
    change ‖(_ : ℂ) - ((Real.exp (-(t ^ 2 * V) / 2) : ℝ) : ℂ)‖ ≤
      2 * Real.exp 1 * |t| ^ 3 * V / ell * Real.exp (-(V * t ^ 2) / 4) at hh
    rw [hG, hEnv] at hh
    exact hh
  have gaussianEq (t : ℝ) : gaussian V t = (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) := by
    unfold gaussian
    congr 2
    change -(V * t ^ 2 / 2) = -V * t ^ 2 / 2
    ring
  have integrable : Integrable (fun t : ℝ => bumpFourier (t / N) * (centeredChar μ t - gaussian V t)) := by
    have hμ := integrable_fourier_expectation_integrand hN₀ μ
    have hg := integrable_fourier_expectation_integrand hN₀ (gaussianReal 1 v)
    apply (hμ.sub hg).congr
    filter_upwards [] with t
    change bumpFourier (t / N) * centeredChar μ t - bumpFourier (t / N) * centeredChar (gaussianReal 1 v) t =
      bumpFourier (t / N) * (centeredChar μ t - gaussian V t)
    rw [centeredChar_gaussianReal_one, gaussianEq, mul_sub]
  have estimate := integral_frequency_error_bound_exception_add_one bumpFourier (centeredChar μ)
    (by linarith : 1 ≤ N) hellOne (by norm_num [η]) VLow norm_bumpFourier_le
    (norm_centeredChar_le_one μ) low U hU (lt_top_iff_ne_top.mpr hFinite) hHigh middle hBound' hSmall
    (integrable_fourier_expectation_integrand hN₀ μ).integrableOn integrable
  have VLow' : (1 / 16 : ℝ) / ell ≤ (v : ℝ) := by
    change (1 / 16 : ℝ) / ell ≤ V
    convert VLow using 1
    field_simp [hell.ne']
  have hpos : 0 < ∫ z, bump (N * (z - 1)) ∂μ := positive ell N hellBig hellN μ v VLow' VHigh (by
    change ‖∫ t : ℝ, bumpFourier (t / N) * (centeredChar μ t - gaussian V t)‖ ≤ err at estimate
    simpa only [gaussianEq] using estimate)
  obtain ⟨S, hSD, hwin, hone⟩ := variable_exists_subsum_of_positive_bump D E hell hN₀ hn hm θ hθone hpos
  exact (not_le_of_gt hwin) (nogap S hSD hone.le)

end Erdos312WeightedPrime

end

section

namespace Erdos312WeightedPrime

open Finset Erdos312FourierMoments Erdos312FourierWindow

theorem retained_product_decay (E : Finset ℕ) (w : ℕ → ℝ) {ell R t : ℝ}
    (hell : 0 < ell) (hR : 0 ≤ R) (hRell : R ≤ ell)
    (hp : ∀ p ∈ E, 0 < p) (hSize : ∀ p ∈ E, 2 * ell ≤ (p : ℝ))
    (hw₀ : ∀ p, 0 ≤ w p) (hw₁ : ∀ p ∈ E, w p ≤ 1) (hM : 8 * ell ≤ ∑ p ∈ E, w p)
    (hNear : (∑ p ∈ nearDenominators E (|t| / (2 * Real.pi)) R, w p) ≤ (∑ p ∈ E, w p) / 2) :
    ‖retainedFactorProduct E w ell t‖ ≤ Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ell)) := by
  have hr (p : ℕ) (hpE : p ∈ E) : 1 ≤ copyLimit ell p :=
    (copyLimit_width_bounds hell (hSize p hpE)).1
  have hWidth (p : ℕ) (hpE : p ∈ E) :
      1 / (2 * ell) ≤ (copyLimit ell p : ℝ) / p ∧ (copyLimit ell p : ℝ) / p ≤ 1 / ell := by
    simpa only [one_div, sample] using (copyLimit_width_bounds hell (hSize p hpE)).2
  exact weighted_factor_decay_of_near_mass E (copyLimit ell) w hell hR hRell hp hr hw₀ hw₁ hWidth hM hNear

theorem decay_le_inv_sq {N ell R : ℝ} (hN : 0 < N) (hell : 0 < ell)
    (hRate : 324 * Real.pi ^ 2 * Real.log N * ell ≤ R ^ 2) :
    Real.exp (-R ^ 2 / (162 * Real.pi ^ 2 * ell)) ≤ (N ^ 2)⁻¹ := by
  calc
    _ ≤ Real.exp (-(2 * Real.log N)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      apply neg_le_neg
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hRate]
    _ = _ := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hN, pow_two]

theorem middle_frequency_window {N ell R t : ℝ} (hN : 1 ≤ N) (hRell : R ≤ ell)
    (hn : 2 * ell < N) (hR : 2 * Real.pi * R < ell / 4)
    (ht : ell / 4 < |t|) (htN : |t| ≤ N ^ 3) :
    0 < |t| / (2 * Real.pi) - R ∧ |t| / (2 * Real.pi) + R ≤ N ^ 3 := by
  constructor
  · apply sub_pos.mpr
    apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    linarith only [hR, ht]
  · have htHalf : |t| / (2 * Real.pi) ≤ N ^ 3 / 2 :=
      (div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num : 0 < (2 : ℝ))
        (by linarith [Real.pi_gt_three])).trans (div_le_div_of_nonneg_right htN (by norm_num))
    have hN2 : (1 : ℝ) ≤ N ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hN 2
    have hNcube : N ≤ N ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hN2 (zero_le_one.trans hN)]
    linarith only [htHalf, hRell, hn, hNcube]

theorem retained_adaptive_decay (E : Finset ℕ) (w : ℕ → ℝ) {N ell R t L : ℝ}
    (hN : 1 < N) (hell : 0 < ell) (hR : 0 ≤ R) (hRell : R ≤ ell)
    (hWin : 0 < |t| / (2 * Real.pi) - R ∧ |t| / (2 * Real.pi) + R ≤ N ^ 3)
    (hL : 1 ≤ L) (hp : ∀ p ∈ E, p.Prime) (hSize : ∀ p ∈ E, 2 * ell ≤ (p : ℝ))
    (hw₀ : ∀ p, 0 ≤ w p) (hw₁ : ∀ p ∈ E, w p ≤ 1) (hLog : ∀ p ∈ E, L ≤ Real.log p)
    (hM : 8 * ell ≤ ∑ p ∈ E, w p) (hMass : 24 * Real.log N ≤ ∑ p ∈ E, w p) :
    ‖retainedFactorProduct E w ell t‖ ≤ Real.exp
      (-(min R ((∑ p ∈ E, w p) * L / (48 * Real.log N))) ^ 2 / (162 * Real.pi ^ 2 * ell)) := by
  let x := Real.log N
  let M := ∑ p ∈ E, w p
  let r := min R (M * L / (48 * x))
  have hx : 0 < x := Real.log_pos hN
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hMPos : 0 < M := (by positivity : 0 < 24 * x).trans_le hMass
  have hr : 0 ≤ r := le_min hR (by dsimp [x]; positivity)
  have hrR : r ≤ R := min_le_left _ _
  have hNear : (∑ p ∈ nearDenominators E (|t| / (2 * Real.pi)) r, w p) ≤ M / 2 := by
    calc
      _ ≤ (2 * r + 1) * (3 * x / L) := near_weight_le_of_log_lower E w hN hLPos hr
        (hWin.1.trans_le (sub_le_sub_left hrR _)) ((add_le_add_right hrR _).trans hWin.2) hp hw₁ hLog
      _ ≤ (2 * (M * L / (48 * x)) + 1) * (3 * x / L) := by
        exact mul_le_mul_of_nonneg_right (by linarith only [show r ≤ M * L / (48 * x) from min_le_right _ _]) (by positivity)
      _ = M / 8 + 3 * x / L := by field_simp; ring
      _ ≤ M / 2 := by
        have hLog := div_le_self (by positivity : 0 ≤ 3 * x) hL
        linarith only [hMass, hLog, hMPos.le]
  exact retained_product_decay E w hell hr (hrR.trans hRell) (fun p h => (hp p h).pos) hSize hw₀ hw₁ hM hNear

end Erdos312WeightedPrime

end

section

namespace Erdos312WeightedPrime

theorem adaptive_radius_damping_ge (B x L M C : ℝ) (hB : 0 < B) (hx : 0 < x)
    (hL : 0 < L) (hC : 0 < C)
    (hM : (48 * Real.sqrt (162 * Real.pi ^ 2 * B * C)) * x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) /
      (L * Real.sqrt L) ≤ M) :
    C * x * Real.log (Real.exp 1 + x) / L ≤ (M * L / (48 * x)) ^ 2 / (162 * Real.pi ^ 2 * (B * x)) := by
  let U := Real.log (Real.exp 1 + x)
  let D := 162 * Real.pi ^ 2 * B
  have hU : 0 ≤ U := Real.log_nonneg (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)])
  have hD : 0 < D := by dsimp [D]; positivity
  have hSqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hLinear : 48 * Real.sqrt (D * C) * x ^ 2 * Real.sqrt U ≤ M * (L * Real.sqrt L) :=
    (div_le_iff₀ (mul_pos hL hSqrt)).mp hM
  have hNonneg : 0 ≤ 48 * Real.sqrt (D * C) * x ^ 2 * Real.sqrt U := by positivity
  have hSquare := (sq_le_sq₀ hNonneg (hNonneg.trans hLinear)).mpr hLinear
  simp only [mul_pow, Real.sq_sqrt (mul_pos hD hC).le, Real.sq_sqrt hU, Real.sq_sqrt hL.le] at hSquare
  change C * x * U / L ≤ (M * L / (48 * x)) ^ 2 / (162 * Real.pi ^ 2 * (B * x))
  rw [div_pow, div_div]
  apply (div_le_div_iff₀ hL (by positivity)).mpr
  dsimp [D] at hSquare
  convert hSquare using 1 <;> ring

end Erdos312WeightedPrime

end

section

namespace Erdos312PrimeCRTWindow

open Finset

/-- On an integer interval shorter than the product of the primes, the residue
vector is injective. Each coordinate can have a restricted set of values. -/
theorem card_of_prime_residue_constraints (T : Finset ℤ) (P : Finset ℕ)
    (residues : ℕ → Finset ℤ) (H : ℕ) (hH : H < ∏ p ∈ P, p)
    (hprime : ∀ p ∈ P, p.Prime) (hT : ∀ n ∈ T, 0 ≤ n ∧ n ≤ H)
    (hres : ∀ n ∈ T, ∀ p ∈ P, n % (p : ℤ) ∈ residues p) :
    T.card ≤ ∏ p ∈ P, (residues p).card := by
  classical
  let f (n : T) (p : P) : residues p := ⟨(n : ℤ) % (p : ℕ), hres n n.property p p.property⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hmods (p : ℕ) (hp : p ∈ P) : (a : ℤ) ≡ (b : ℤ) [ZMOD (p : ℤ)] :=
      congrArg Subtype.val (congrFun hab ⟨p, hp⟩)
    have hcoprime : (P : Set ℕ).Pairwise (fun p q : ℕ => IsCoprime (p : ℤ) (q : ℤ)) := by
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq).isCoprime
    have hd : (∏ p ∈ P, (p : ℤ)) ∣ (b : ℤ) - a :=
      Finset.prod_dvd_of_coprime hcoprime fun p hp => (hmods p hp).dvd
    have hdAbs : (∏ p ∈ P, p) ∣ ((b : ℤ) - a).natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.cast_prod]
      exact hd
    have habH : ((b : ℤ) - a).natAbs ≤ H := by
      obtain ⟨ha₀, haH⟩ := hT a a.property
      obtain ⟨hb₀, hbH⟩ := hT b b.property
      omega
    have hzero := Nat.eq_zero_of_dvd_of_lt hdAbs (habH.trans_lt hH)
    omega
  have hCard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe, Fintype.card_pi] at hCard
  exact hCard.trans_eq (Finset.prod_coe_sort P fun p => (residues p).card)

/-- A prime resonant within an integer window of radius `R` has at most `2R+1`
possible residues for the centre. -/
theorem card_of_near_prime_multiples (T : Finset ℤ) (P : Finset ℕ) (H R : ℕ)
    (hH : H < ∏ p ∈ P, p) (hprime : ∀ p ∈ P, p.Prime)
    (hT : ∀ n ∈ T, 0 ≤ n ∧ n ≤ H)
    (hNear : ∀ n ∈ T, ∀ p ∈ P, ∃ q : ℤ, (p : ℤ) ∣ q ∧ -(R : ℤ) ≤ n - q ∧ n - q ≤ R) :
    T.card ≤ (2 * R + 1) ^ P.card := by
  let offsets := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let residues (p : ℕ) := offsets.image fun d => d % (p : ℤ)
  have hRes (n : ℤ) (hn : n ∈ T) (p : ℕ) (hp : p ∈ P) : n % (p : ℤ) ∈ residues p := by
    obtain ⟨q, hq, hLow, hHigh⟩ := hNear n hn p hp
    have hEq : n - q ≡ n [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa only [sub_sub_cancel] using hq)
    exact Finset.mem_image.mpr ⟨n - q, Finset.mem_Icc.mpr ⟨hLow, hHigh⟩, hEq⟩
  have hOffset : offsets.card = 2 * R + 1 := by
    rw [show offsets = Finset.Icc (-(R : ℤ)) (R : ℤ) from rfl, Int.card_Icc]
    omega
  calc
    _ ≤ ∏ p ∈ P, (residues p).card := card_of_prime_residue_constraints T P residues H hH hprime hT hRes
    _ ≤ ∏ _p ∈ P, (2 * R + 1) := Finset.prod_le_prod' fun _ _ =>
      (Finset.card_image_le : (_ : Finset ℤ).card ≤ offsets.card).trans_eq hOffset
    _ = _ := Finset.prod_const _

theorem product_exceeds_of_log_bound (P : Finset ℕ) (H : ℕ) {L : ℝ} (hH : 0 < H)
    (hprime : ∀ p ∈ P, p.Prime) (hlog : ∀ p ∈ P, L ≤ Real.log p)
    (hcut : Real.log H < P.card * L) : H < ∏ p ∈ P, p := by
  have hpos (p : ℕ) (hp : p ∈ P) : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
  have hsum : (P.card : ℝ) * L ≤ ∑ p ∈ P, Real.log p := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := P) (f := fun _ => L) hlog
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')] at hsum
  have hProd := (Real.log_lt_log_iff (by exact_mod_cast hH) (Finset.prod_pos hpos)).mp (hcut.trans_le hsum)
  rw [← Nat.cast_prod] at hProd
  exact_mod_cast hProd

end Erdos312PrimeCRTWindow

end

section

open scoped BigOperators

namespace Erdos312WeightedPrime

/-- Ordered samples without replacement from a finite set. -/
def orderedLists {α : Type*} [DecidableEq α] : Finset α → ℕ → Finset (List α)
  | _, 0 => {[]}
  | S, k + 1 => S.biUnion fun p => (orderedLists (S.erase p) k).image (List.cons p)

theorem mem_orderedLists {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ} {l : List α} :
    l ∈ orderedLists S k ↔ l.length = k ∧ l.Nodup ∧ ∀ p ∈ l, p ∈ S := by
  induction k generalizing S l with
  | zero => cases l <;> simp [orderedLists]
  | succ k ih =>
    rw [orderedLists]
    constructor
    · intro h
      obtain ⟨p, hp, hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨tail, ht, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hl, hn, hs⟩ := ih.mp ht
      have hn' : p ∉ tail := fun hpt => (Finset.mem_erase.mp (hs p hpt)).1 rfl
      refine ⟨by simp only [List.length_cons, hl], List.nodup_cons.mpr ⟨hn', hn⟩, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with he | hqt
      · exact he ▸ hp
      · exact (Finset.mem_erase.mp (hs q hqt)).2
    · rintro ⟨hl, hn, hs⟩
      cases l with
      | nil => simp at hl
      | cons p tail =>
        apply Finset.mem_biUnion.mpr
        refine ⟨p, hs p (List.mem_cons_self), Finset.mem_image.mpr ⟨tail, ?_, rfl⟩⟩
        refine ih.mpr ⟨Nat.succ.inj hl, (List.nodup_cons.mp hn).2, ?_⟩
        intro q hq
        exact Finset.mem_erase.mpr ⟨fun he => (List.nodup_cons.mp hn).1 (he ▸ hq), hs q (List.mem_cons_of_mem p hq)⟩

noncomputable def orderedTupleWeight {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ orderedLists S k, (l.map w).prod

theorem orderedTupleWeight_succ {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ) (k : ℕ) :
    orderedTupleWeight S w (k + 1) = ∑ p ∈ S, w p * orderedTupleWeight (S.erase p) w k := by
  classical
  let T := fun p => (orderedLists (S.erase p) k).image (List.cons p)
  have hdis : Set.PairwiseDisjoint (↑S : Set α) T := by
    intro p _ q _ hne
    apply Finset.disjoint_left.mpr
    intro l hl hr
    obtain ⟨u, _, hlu⟩ := Finset.mem_image.mp hl
    obtain ⟨v, _, hlv⟩ := Finset.mem_image.mp hr
    exact hne (List.cons.inj (hlu.trans hlv.symm)).1
  unfold orderedTupleWeight
  change (∑ l ∈ S.biUnion T, (l.map w).prod) = _
  rw [Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [T]
  rw [Finset.sum_image (List.cons_injective.injOn), Finset.mul_sum]
  simp only [List.map_cons, List.prod_cons]

theorem orderedTupleWeight_lower {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ) (k : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (hm : a + (k : ℝ) ≤ ∑ p ∈ S, w p) : a ^ k ≤ orderedTupleWeight S w k := by
  induction k generalizing S with
  | zero => simp [orderedTupleWeight, orderedLists]
  | succ k ih =>
    rw [orderedTupleWeight_succ, pow_succ']
    have haS : a ≤ ∑ p ∈ S, w p := by
      have hk : (0 : ℝ) ≤ (k.succ : ℕ) := Nat.cast_nonneg _
      linarith only [hm, hk]
    calc
      _ ≤ (∑ p ∈ S, w p) * a ^ k := mul_le_mul_of_nonneg_right haS (pow_nonneg ha k)
      _ = ∑ p ∈ S, w p * a ^ k := Finset.sum_mul _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hmass : (∑ q ∈ S.erase p, w q) + w p = ∑ q ∈ S, w q := S.sum_erase_add w hp
        have hm' : a + (k : ℝ) ≤ ∑ q ∈ S.erase p, w q := by
          rw [Nat.cast_succ] at hm
          linarith only [hmass, hm, (hw p hp).2]
        exact mul_le_mul_of_nonneg_left
          (ih (S.erase p) (fun q hq => hw q (Finset.mem_erase.mp hq).2) hm') (hw p hp).1

theorem orderedTupleWeight_upper {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ) (k : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) : orderedTupleWeight S w k ≤ (∑ p ∈ S, w p) ^ k := by
  induction k generalizing S with
  | zero => simp [orderedTupleWeight, orderedLists]
  | succ k ih =>
    rw [orderedTupleWeight_succ, pow_succ', Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have hrestrict (q : α) (hq : q ∈ S.erase p) : 0 ≤ w q := hw q (Finset.mem_erase.mp hq).2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p S) (fun q hq _ => hw q hq)
    exact mul_le_mul_of_nonneg_left
      ((ih (S.erase p) hrestrict).trans (pow_le_pow_left₀ (Finset.sum_nonneg hrestrict) hle k)) (hw p hp)

theorem orderedLists_mono {α : Type*} [DecidableEq α] {S T : Finset α} (hST : S ⊆ T) (k : ℕ) :
    orderedLists S k ⊆ orderedLists T k := by
  intro l hl
  obtain ⟨hlen, hn, hs⟩ := mem_orderedLists.mp hl
  exact mem_orderedLists.mpr ⟨hlen, hn, fun p hp => hST (hs p hp)⟩

/-- The weighted factorial moment bounds the number of rows having large total weight. -/
theorem weighted_row_card_mul_pow_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (F : Finset β) (B : β → Finset α) (w : α → ℝ) (k : ℕ) {a C : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (hsub : ∀ b ∈ F, B b ⊆ S) (hmass : ∀ b ∈ F, a + (k : ℝ) ≤ ∑ p ∈ B b, w p)
    (hcount : ∀ l ∈ orderedLists S k, ((F.filter fun b => l ∈ orderedLists (B b) k).card : ℝ) ≤ C) :
    (F.card : ℝ) * a ^ k ≤ C * (∑ p ∈ S, w p) ^ k := by
  classical
  let T := orderedLists S k
  let z : List α → ℝ := fun l => (l.map w).prod
  have hz₀ (l : List α) (hl : l ∈ T) : 0 ≤ z l := by
    apply List.prod_nonneg
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (hw p ((mem_orderedLists.mp hl).2.2 p hp)).1
  calc
    (F.card : ℝ) * a ^ k = ∑ _b ∈ F, a ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ F, orderedTupleWeight (B b) w k :=
      Finset.sum_le_sum fun b hb => orderedTupleWeight_lower (B b) w k ha
        (fun p hp => hw p (hsub b hb hp)) (hmass b hb)
    _ = ∑ b ∈ F, ∑ l ∈ T, if l ∈ orderedLists (B b) k then z l else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      have hh : T.filter (fun l => l ∈ orderedLists (B b) k) = orderedLists (B b) k := by
        ext l
        exact ⟨fun hl => (Finset.mem_filter.mp hl).2, fun hl =>
          Finset.mem_filter.mpr ⟨orderedLists_mono (hsub b hb) k hl, hl⟩⟩
      rw [← Finset.sum_filter, hh]
      rfl
    _ = ∑ l ∈ T, ((F.filter fun b => l ∈ orderedLists (B b) k).card : ℝ) * z l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ T, C * z l :=
      Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hcount l hl) (hz₀ l hl)
    _ = C * orderedTupleWeight S w k := by rw [← Finset.mul_sum]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (orderedTupleWeight_upper S w k fun p hp => (hw p hp).1) hC

theorem weighted_half_row_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (F : Finset β) (B : β → Finset α) (w : α → ℝ) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (hsub : ∀ b ∈ F, B b ⊆ S) (hpos : 0 < ∑ p ∈ S, w p)
    (hk : (k : ℝ) ≤ (∑ p ∈ S, w p) / 4)
    (hmass : ∀ b ∈ F, (∑ p ∈ S, w p) / 2 ≤ ∑ p ∈ B b, w p)
    (hcount : ∀ l ∈ orderedLists S k, ((F.filter fun b => l ∈ orderedLists (B b) k).card : ℝ) ≤ C) :
    (F.card : ℝ) ≤ C * (4 : ℝ) ^ k := by
  let M : ℝ := ∑ p ∈ S, w p
  have ha : 0 < M / 4 := div_pos hpos (by norm_num)
  have hm (b : β) (hb : b ∈ F) : M / 4 + (k : ℝ) ≤ ∑ p ∈ B b, w p := by
    change (k : ℝ) ≤ M / 4 at hk
    have h := hmass b hb
    change M / 2 ≤ ∑ p ∈ B b, w p at h
    linarith only [hk, h]
  have hc := weighted_row_card_mul_pow_le S F B w k ha.le hC hw hsub hm hcount
  calc
    (F.card : ℝ) ≤ C * M ^ k / (M / 4) ^ k := (le_div_iff₀ (pow_pos ha k)).mpr hc
    _ = C * (M / (M / 4)) ^ k := by rw [mul_div_assoc, ← div_pow]
    _ = _ := by rw [show M / (M / 4) = 4 by field_simp [ne_of_gt (show 0 < M from hpos)]]

end Erdos312WeightedPrime

end

section

namespace Erdos312PrimeCRTWindow

open Finset Erdos312WeightedPrime

noncomputable def nearPrimes (E : Finset ℕ) (R : ℕ) (n : ℤ) : Finset ℕ := by
  classical
  exact E.filter fun p => ∃ q : ℤ, (p : ℤ) ∣ q ∧ -(R : ℤ) ≤ n - q ∧ n - q ≤ R

/-- Weighted exceptional centres are controlled by the number of residues per prime,
provided every `k`-element product exceeds the full interval length. -/
theorem card_of_many_near_primes (F : Finset ℤ) (E : Finset ℕ) (w : ℕ → ℝ)
    (H R k : ℕ) {L : ℝ} (hH : 0 < H) (hCut : Real.log H < (k : ℝ) * L)
    (hF : ∀ n ∈ F, 0 ≤ n ∧ n ≤ H)
    (hp : ∀ p ∈ E, p.Prime) (hL : ∀ p ∈ E, L ≤ Real.log p)
    (hw : ∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1)
    (hM : 0 < ∑ p ∈ E, w p) (hk : (k : ℝ) ≤ (∑ p ∈ E, w p) / 4)
    (hNear : ∀ n ∈ F, (∑ p ∈ E, w p) / 2 ≤ ∑ p ∈ nearPrimes E R n, w p) :
    (F.card : ℝ) ≤ (4 * (2 * (R : ℝ) + 1)) ^ k := by
  classical
  let D : ℝ := 2 * (R : ℝ) + 1
  have hCount (l : List ℕ) (hl : l ∈ orderedLists E k) :
      ((F.filter fun n => l ∈ orderedLists (nearPrimes E R n) k).card : ℝ) ≤ D ^ k := by
    obtain ⟨hLen, hDistinct, hMem⟩ := mem_orderedLists.mp hl
    let P := l.toFinset
    let T := F.filter fun n => l ∈ orderedLists (nearPrimes E R n) k
    have hPcard : P.card = k := (List.toFinset_card_of_nodup hDistinct).trans hLen
    have hPE (p : ℕ) (hpP : p ∈ P) : p ∈ E := hMem p (List.mem_toFinset.mp hpP)
    have hproduct : H < ∏ p ∈ P, p := product_exceeds_of_log_bound P H hH
      (fun p hpP => hp p (hPE p hpP)) (fun p hpP => hL p (hPE p hpP)) (by rwa [hPcard])
    have hwindow (n : ℤ) (hn : n ∈ T) (p : ℕ) (hpP : p ∈ P) :
        ∃ q : ℤ, (p : ℤ) ∣ q ∧ -(R : ℤ) ≤ n - q ∧ n - q ≤ R := by
      have hlNear := (Finset.mem_filter.mp hn).2
      have hpNear := (mem_orderedLists.mp hlNear).2.2 p (List.mem_toFinset.mp hpP)
      exact (Finset.mem_filter.mp hpNear).2
    have hNat := card_of_near_prime_multiples T P H R hproduct (fun p hpP => hp p (hPE p hpP))
      (fun n hn => hF n (Finset.mem_filter.mp hn).1) hwindow
    rw [hPcard] at hNat
    simpa only [T, D, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (Nat.cast_le.mpr hNat : (T.card : ℝ) ≤ (((2 * R + 1) ^ k : ℕ) : ℝ))
  calc
    _ ≤ D ^ k * (4 : ℝ) ^ k := weighted_half_row_card_le E F (nearPrimes E R) w k
      (by dsimp [D]; positivity) hw (fun _ _ => Finset.filter_subset _ _) hM hk hNear hCount
    _ = _ := by rw [← mul_pow, mul_comm D]

end Erdos312PrimeCRTWindow

end

section

/-! Measurable windows for rounded frequencies in the Erdős 312 Fourier argument. -/

namespace Erdos312RoundedFrequencyWindows

open MeasureTheory Set
open scoped BigOperators

/-- The closed interval for a frequency centre, together with its reflection. -/
noncomputable def window (b : ℤ) : Set ℝ :=
  Icc (2 * Real.pi * (b : ℝ)) (2 * Real.pi * ((b : ℝ) + 1)) ∪
    Icc (-(2 * Real.pi * ((b : ℝ) + 1))) (-(2 * Real.pi * (b : ℝ)))

noncomputable def cover (F : Finset ℤ) : Set ℝ := ⋃ b ∈ F, window b

theorem measurableSet_window (b : ℤ) : MeasurableSet (window b) :=
  measurableSet_Icc.union measurableSet_Icc

theorem measurableSet_cover (F : Finset ℤ) : MeasurableSet (cover F) :=
  Finset.measurableSet_biUnion F (fun b _ => measurableSet_window b)

theorem mem_cover {F : Finset ℤ} {t : ℝ} : t ∈ cover F ↔ ∃ b ∈ F, t ∈ window b := by
  simp only [cover, Set.mem_iUnion, exists_prop]

theorem mem_window_of_floor_eq {t : ℝ} {b : ℤ} (hb : ⌊|t| / (2 * Real.pi)⌋ = b) :
    t ∈ window b := by
  have hperiod : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : (b : ℝ) ≤ |t| / (2 * Real.pi) := by rw [← hb]; exact Int.floor_le _
  have hhi : |t| / (2 * Real.pi) ≤ (b : ℝ) + 1 := by
    rw [← hb]
    exact (Int.lt_floor_add_one _).le
  have hleft : 2 * Real.pi * (b : ℝ) ≤ |t| := by
    simpa only [mul_comm] using (le_div_iff₀ hperiod).mp hlo
  have hright : |t| ≤ 2 * Real.pi * ((b : ℝ) + 1) := by
    simpa only [mul_comm] using (div_le_iff₀ hperiod).mp hhi
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hleft hright
    exact Or.inl ⟨hleft, hright⟩
  · rw [abs_of_neg ht] at hleft hright
    exact Or.inr ⟨by linarith, by linarith⟩

theorem mem_cover_of_floor_mem {F : Finset ℤ} {t : ℝ} (h : ⌊|t| / (2 * Real.pi)⌋ ∈ F) :
    t ∈ cover F := mem_cover.mpr ⟨_, h, mem_window_of_floor_eq rfl⟩

theorem volume_window_le (b : ℤ) : volume (window b) ≤ ENNReal.ofReal (4 * Real.pi) := by
  unfold window
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc]
  have hpositive : 2 * Real.pi * ((b : ℝ) + 1) - 2 * Real.pi * (b : ℝ) = 2 * Real.pi := by ring
  have hnegative : -(2 * Real.pi * (b : ℝ)) - -(2 * Real.pi * ((b : ℝ) + 1)) =
      2 * Real.pi := by ring
  rw [hpositive, hnegative, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem volume_cover_le (F : Finset ℤ) : volume (cover F) ≤
    ENNReal.ofReal (4 * Real.pi * (F.card : ℝ)) := by
  calc
    volume (cover F) ≤ ∑ b ∈ F, volume (window b) := measure_biUnion_finset_le F window
    _ ≤ ∑ _ ∈ F, ENNReal.ofReal (4 * Real.pi) := Finset.sum_le_sum fun b _ => volume_window_le b
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
        ENNReal.ofReal_natCast, mul_comm (F.card : ENNReal)]

theorem volume_cover_lt_top (F : Finset ℤ) : volume (cover F) < ⊤ :=
  (volume_cover_le F).trans_lt ENNReal.ofReal_lt_top

theorem isFiniteMeasure_restrict_cover (F : Finset ℤ) : IsFiniteMeasure (volume.restrict (cover F)) :=
  isFiniteMeasure_restrict.mpr (volume_cover_lt_top F).ne

theorem volume_cover_toReal_le (F : Finset ℤ) : (volume (cover F)).toReal ≤
    4 * Real.pi * (F.card : ℝ) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_cover_le F)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi * (F.card : ℝ))] using h

theorem abs_floor_sub_le_ceil_add_one (a R : ℝ) (q : ℤ) (h : |a - (q : ℝ)| ≤ R) :
    |⌊a⌋ - q| ≤ ⌈R + 1⌉ := by
  have hFloor : |((⌊a⌋ : ℤ) : ℝ) - a| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le a))]
    linarith [Int.lt_floor_add_one a]
  have habs : |((⌊a⌋ : ℤ) : ℝ) - (q : ℝ)| ≤ R + 1 := by
    calc
      _ = |(((⌊a⌋ : ℤ) : ℝ) - a) + (a - (q : ℝ))| := by congr 1; ring
      _ ≤ |((⌊a⌋ : ℤ) : ℝ) - a| + |a - (q : ℝ)| := abs_add_le _ _
      _ ≤ _ := by linarith
  exact_mod_cast habs.trans (Int.le_ceil (R + 1))

end Erdos312RoundedFrequencyWindows

end

section

namespace Erdos312PrimeCRTWindow

open Finset Erdos312FourierWindow Erdos312RoundedFrequencyWindows MeasureTheory

noncomputable def exceptionalCenters (E : Finset ℕ) (w : ℕ → ℝ) (H D : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (0 : ℤ) (H : ℤ)).filter fun b =>
    (∑ p ∈ E, w p) / 2 < ∑ p ∈ nearPrimes E D b, w p

theorem nearDenominators_subset_rounded (E : Finset ℕ) {u R : ℝ} {D : ℕ}
    (hu : 0 < u - R) (hD : R + 1 ≤ (D : ℝ)) (hp : ∀ p ∈ E, 0 < p) :
    nearDenominators E u R ⊆ nearPrimes E D ⌊u⌋ := by
  classical
  intro p hpNear
  obtain ⟨hpE, hDist⟩ := Finset.mem_filter.mp hpNear
  obtain ⟨q, _, hDiv, hLo, hHi⟩ := exists_natMultiple_in_window u R p (hp p hpE) hu hDist
  have hFloor := Int.floor_le u
  have hRound := Int.lt_floor_add_one u
  have hLower : -(D : ℝ) ≤ (⌊u⌋ : ℤ) - (q : ℝ) := by linarith
  have hUpper : ((⌊u⌋ : ℤ) : ℝ) - q ≤ D := by linarith
  refine Finset.mem_filter.mpr ⟨hpE, (q : ℤ), ?_, ?_, ?_⟩
  · exact_mod_cast hDiv
  · exact_mod_cast hLower
  · exact_mod_cast hUpper

theorem floor_mem_exceptionalCenters (E : Finset ℕ) (w : ℕ → ℝ) {H D : ℕ} {u R : ℝ}
    (hu₀ : 0 ≤ u) (hu : 0 < u - R) (huH : u ≤ H) (hD : R + 1 ≤ (D : ℝ))
    (hp : ∀ p ∈ E, 0 < p) (hw : ∀ p ∈ E, 0 ≤ w p)
    (hNear : (∑ p ∈ E, w p) / 2 < ∑ p ∈ nearDenominators E u R, w p) :
    ⌊u⌋ ∈ exceptionalCenters E w H D := by
  classical
  have hlower : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu₀
  have hupper : ⌊u⌋ ≤ (H : ℤ) := by exact_mod_cast (Int.floor_le u).trans huH
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlower, hupper⟩, hNear.trans_le ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (nearDenominators_subset_rounded E hu hD hp)
    (fun p hpNear _ => hw p (Finset.mem_filter.mp hpNear).1)

theorem exceptionalCenters_card (E : Finset ℕ) (w : ℕ → ℝ) (H D k : ℕ)
    {L : ℝ} (hH : 0 < H) (hCut : Real.log H < (k : ℝ) * L)
    (hp : ∀ p ∈ E, p.Prime) (hL : ∀ p ∈ E, L ≤ Real.log p)
    (hw : ∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1)
    (hM : 0 < ∑ p ∈ E, w p) (hk : (k : ℝ) ≤ (∑ p ∈ E, w p) / 4) :
    ((exceptionalCenters E w H D).card : ℝ) ≤ (4 * (2 * (D : ℝ) + 1)) ^ k := by
  apply card_of_many_near_primes (exceptionalCenters E w H D) E w H D k hH hCut _ hp hL hw hM hk
  · intro b hb
    exact (Finset.mem_filter.mp hb).2.le
  · intro b hb
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1

noncomputable def exceptionalFrequencySet (E : Finset ℕ) (w : ℕ → ℝ) (H D : ℕ)
    (lower upper : ℝ) : Set ℝ :=
  cover (exceptionalCenters E w H D) ∩ {t : ℝ | lower < |t| ∧ |t| ≤ upper}

theorem exceptionalFrequencySet_bounds (E : Finset ℕ) (w : ℕ → ℝ) (H D k : ℕ)
    {L lower upper : ℝ} (hH : 0 < H) (hCut : Real.log H < (k : ℝ) * L)
    (hp : ∀ p ∈ E, p.Prime) (hL : ∀ p ∈ E, L ≤ Real.log p)
    (hw : ∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1)
    (hM : 0 < ∑ p ∈ E, w p) (hk : (k : ℝ) ≤ (∑ p ∈ E, w p) / 4) :
    MeasurableSet (exceptionalFrequencySet E w H D lower upper) ∧
      volume (exceptionalFrequencySet E w H D lower upper) < ⊤ ∧
      volume.real (exceptionalFrequencySet E w H D lower upper) ≤
        (4 * Real.pi) * (4 * (2 * (D : ℝ) + 1)) ^ k := by
  let F := exceptionalCenters E w H D
  let U := exceptionalFrequencySet E w H D lower upper
  have hMeas : MeasurableSet U := (measurableSet_cover F).inter
    ((measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const))
  have hvol : volume U ≤ volume (cover F) := measure_mono Set.inter_subset_left
  have hfinite := volume_cover_lt_top F
  refine ⟨hMeas, hvol.trans_lt hfinite, ?_⟩
  calc
    volume.real U ≤ volume.real (cover F) := ENNReal.toReal_mono hfinite.ne hvol
    _ ≤ 4 * Real.pi * (F.card : ℝ) := volume_cover_toReal_le F
    _ ≤ _ := mul_le_mul_of_nonneg_left (exceptionalCenters_card E w H D k hH hCut hp hL hw hM hk) (by positivity)

theorem near_weight_le_half_off_exception (E : Finset ℕ) (w : ℕ → ℝ) {H D : ℕ}
    {lower upper R t : ℝ} (htL : lower < |t|) (htU : |t| ≤ upper)
    (hu : 0 < |t| / (2 * Real.pi) - R) (huH : |t| / (2 * Real.pi) ≤ H) (hD : R + 1 ≤ (D : ℝ))
    (hp : ∀ p ∈ E, 0 < p) (hw : ∀ p ∈ E, 0 ≤ w p)
    (ht : t ∉ exceptionalFrequencySet E w H D lower upper) :
    ∑ p ∈ nearDenominators E (|t| / (2 * Real.pi)) R, w p ≤ (∑ p ∈ E, w p) / 2 := by
  by_contra! hNear
  have hFloor := floor_mem_exceptionalCenters E w (by positivity) hu huH hD hp hw hNear
  exact ht ⟨mem_cover_of_floor_mem hFloor, htL, htU⟩

end Erdos312PrimeCRTWindow

end

section

namespace Erdos312WeightedPrime

open Finset MeasureTheory Erdos312Composite Erdos312PrimeCRTWindow Erdos312RareFrequencyScales

/-- The retained mass bound from a small resonance window and a CRT estimate
for the exceptional frequencies of a larger window. -/
theorem retained_large_prime_estimate : retainedLargePrimeEstimate := by
  classical
  obtain ⟨L₀, hL₀, contradiction⟩ := retained_gap_contradiction
  let κ : ℝ := 1 / (16 * Real.pi)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκOne : κ ≤ 1 := (div_le_one (by positivity : 0 < 16 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hκSmall : 2 * Real.pi * κ < 1 / 4 := by
    dsimp [κ]
    field_simp [Real.pi_pos.ne']
    linarith [Real.pi_pos]
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := max 1 (max (L₀ / Real.log 2) (324 * Real.pi ^ 2 / κ ^ 2))
  have hBOne : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hBOne
  have hBRate : 324 * Real.pi ^ 2 ≤ κ ^ 2 * B := by
    have h : 324 * Real.pi ^ 2 / κ ^ 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    simpa only [mul_comm B (κ ^ 2)] using (div_le_iff₀ (by positivity : 0 < κ ^ 2)).mp h
  obtain ⟨C, hC, prefactor⟩ := exists_prefactor_bound B κ hBOne hκ
  let C₁ : ℝ := max (8 * B) 24
  let C₂ : ℝ := 48 * Real.sqrt (162 * Real.pi ^ 2 * B * C)
  have hC₁ : 0 ≤ C₁ := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_right _ _)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨B, C₁, C₂, hBOne, hC₁, hC₂, ?_⟩
  intro N L hN hL hLx T hCut hGap E w hE hw₀ hw
  let x := Real.log N
  let ell := B * x
  let R := κ * B * x
  let M := ∑ p ∈ E, w p
  let r₀ := M * L / (48 * x)
  let estimate := C₂ * x ^ 2 * Real.sqrt (Real.log (Real.exp 1 + x)) / (L * Real.sqrt L)
  change M ≤ C₁ * x + estimate
  by_contra! hLarge
  have hN₀ : 0 < N := by linarith
  have hN₁ : 1 < N := by linarith
  have hLog2x : Real.log 2 ≤ x := Real.log_le_log (by norm_num) hN.le
  have hx : 0 < x := hLog2.trans_le hLog2x
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hell : 0 < ell := mul_pos hB hx
  have hEllLarge : L₀ ≤ ell := by
    calc
      L₀ = (L₀ / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hLog2.ne').symm
      _ ≤ B * Real.log 2 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hLog2.le
      _ ≤ ell := mul_le_mul_of_nonneg_left hLog2x hB.le
  have hEst : 0 ≤ estimate := by dsimp [estimate]; positivity
  have hC₁M : C₁ * x ≤ M := by linarith only [hLarge, hEst]
  have hEstM : estimate ≤ M := by nlinarith only [hLarge, mul_nonneg hC₁ hx.le]
  have h24 : 24 * x ≤ M := (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le).trans hC₁M
  have hMass : 8 * ell ≤ M := by
    calc
      _ = (8 * B) * x := by dsimp [ell]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le).trans hC₁M
  have hM : 0 < M := (by positivity : 0 < 8 * ell).trans_le hMass
  have hp (p : ℕ) (hpE : p ∈ E) : p.Prime := (hE p hpE).2.1
  have hS (p : ℕ) (hpE : p ∈ E) : 2 * ell ≤ (p : ℝ) := (hE p hpE).2.2.1
  have hEllN : 2 * ell < N := by
    have he : E.Nonempty := by
      by_contra he
      rw [show M = 0 by simp [M, Finset.not_nonempty_iff_eq_empty.mp he]] at hM
      exact (lt_irrefl 0) hM
    obtain ⟨p, hpE⟩ := he
    exact (hS p hpE).trans_lt (hCut p (hE p hpE).1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hREq : R = κ * ell := by dsimp [R, ell]; ring
  have hRell : R ≤ ell := by rw [hREq]; exact mul_le_of_le_one_left hell.le hκOne
  have hRCut : 2 * Real.pi * R < ell / 4 := by
    rw [hREq, ← mul_assoc, div_eq_mul_inv, mul_comm ell]
    exact mul_lt_mul_of_pos_right (by simpa only [one_div] using hκSmall) hell
  have hRate : 324 * Real.pi ^ 2 * Real.log N * ell ≤ R ^ 2 := by
    calc
      _ ≤ (κ ^ 2 * B) * x * ell :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBRate hx.le) hell.le
      _ = _ := by dsimp [R, ell]; ring
  have hWin (t : ℝ) (ht : ell / 4 < |t|) (htN : |t| ≤ N ^ 3) :
      0 < |t| / (2 * Real.pi) - R ∧ |t| / (2 * Real.pi) + R ≤ N ^ 3 :=
    middle_frequency_window hN₁.le hRell hEllN hRCut ht htN
  have hAdaptive (t : ℝ) (ht : ell / 4 < |t|) (htN : |t| ≤ N ^ 3) :
      ‖retainedFactorProduct E w ell t‖ ≤ Real.exp (-(min R r₀) ^ 2 / (162 * Real.pi ^ 2 * ell)) :=
    retained_adaptive_decay E w hN₁ hell hR hRell (hWin t ht htN) hL hp hS hw₀
      (fun p h => (hw p h).1) (fun p h => (hw p h).2) hMass h24
  have hContr := contradiction N ell hN hEllLarge hEllN T hGap E w
    (fun p hpE => ⟨(hE p hpE).1, (hp p hpE).pos, hS p hpE, (hE p hpE).2.2.2⟩)
    (fun p hpE => ⟨hw₀ p, (hw p hpE).1⟩) hMass
  by_cases hSmall : R ≤ r₀
  · apply hContr ∅ 0 MeasurableSet.empty (by simp)
    · simp
    · intro t ht htN _
      exact ((hAdaptive t ht htN).trans_eq (by rw [min_eq_left hSmall])).trans (decay_le_inv_sq hN₀ hell hRate)
    · simp
    · simp
  · let H := heightBound N
    let D := roundedRadius R
    let k := sampleSize x L
    let U := exceptionalFrequencySet E w H D (ell / 4) (N ^ 3)
    let G := r₀ ^ 2 / (162 * Real.pi ^ 2 * ell)
    let b := 16 * Real.exp (-G)
    let rate := C * x * Real.log (Real.exp 1 + x) / L
    have hK : (k : ℝ) ≤ M / 4 := by
      have h₁ := sampleSize_le x L hLog2x hL₀ hLx
      have h₂ := div_le_self (by positivity : 0 ≤ 5 * x) hL
      change (k : ℝ) ≤ 5 * x / L at h₁
      linarith only [h₁, h₂, h24, hx.le]
    have hOrd : Real.log (H : ℝ) < (k : ℝ) * L := log_height_lt_sampleSize_mul N L hN₀ hLog2x hL₀
    obtain ⟨hU, hUFinite, hVolume⟩ := exceptionalFrequencySet_bounds E w H D k
      (height_pos N hN₀) hOrd hp (fun p hpE => (hw p hpE).2) (fun p hpE => ⟨hw₀ p, (hw p hpE).1⟩) hM hK
    apply hContr U b hU hUFinite.ne
    · exact fun _ ht => ht.2.1
    · intro t ht htN htU
      have hUH : |t| / (2 * Real.pi) ≤ (H : ℝ) := (div_le_self (abs_nonneg t)
        (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)).trans (htN.trans (Nat.le_ceil _))
      have hNear := near_weight_le_half_off_exception E w ht htN (hWin t ht htN).1 hUH
        (radius_add_one_le_roundedRadius R) (fun p hpE => (hp p hpE).pos) (fun p _ => hw₀ p) htU
      exact (retained_product_decay E w hell hR hRell (fun p hpE => (hp p hpE).pos) hS hw₀
        (fun p hpE => (hw p hpE).1) hMass hNear).trans (decay_le_inv_sq hN₀ hell hRate)
    · intro t ht
      have hNorm := hAdaptive t ht.2.1 ht.2.2
      rw [min_eq_right (le_of_not_ge hSmall)] at hNorm
      have h := mul_le_mul_of_nonneg_left hNorm (by norm_num : (0 : ℝ) ≤ 16)
      simpa only [b, G, neg_div] using h
    · have hBal : rate ≤ G := adaptive_radius_damping_ge B x L M C hB hx hL₀ hC hEstM
      have hPref : 16 * (4 * Real.pi) * (4 * (2 * (D : ℝ) + 1)) ^ k ≤ Real.exp rate :=
        prefactor x L hLog2x hL hLx
      calc
        _ ≤ b * ((4 * Real.pi) * (4 * (2 * (D : ℝ) + 1)) ^ k) := mul_le_mul_of_nonneg_left hVolume (by dsimp [b]; positivity)
        _ = Real.exp (-G) * (16 * (4 * Real.pi) * (4 * (2 * (D : ℝ) + 1)) ^ k) := by dsimp [b]; ring
        _ ≤ Real.exp (-G) * Real.exp rate := mul_le_mul_of_nonneg_left hPref (by positivity)
        _ = Real.exp (rate - G) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (sub_nonpos.mpr hBal)

theorem large_prime_interval_estimate : largePrimeIntervalEstimate :=
  large_prime_interval_estimate_of_retained retained_large_prime_estimate

/-- Linear reciprocal mass from primes above the cutoff forces a strict exponential gap. -/
theorem stable_prime_large_tail_exponential {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 2 / ρ ≤ K → ∀ A : Multiset ℕ,
      stablePrimes A → ρ * K ≤ mass (largePrimePart A (largePrimeCutoffLog d K)) →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 :=
  exponential_of_large_prime_interval_estimate hd hρ large_prime_interval_estimate

end Erdos312WeightedPrime

end

section

/-! The Chebyshev estimate at the small-prime cutoff used for Erdős 312. -/

namespace Erdos312SmallPrimeSupport

open scoped BigOperators

theorem card_le_mul (E : Finset ℕ) (x : ℝ) (hx : 0 < x)
    (hE : ∀ p ∈ E, p.Prime ∧ (p : ℝ) ≤ x * Real.log x) :
    (E.card : ℝ) ≤ (2 * Real.log 4 + 1) * x := by
  have hlog₄ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases hlarge : Real.exp 1 ≤ x
  · let Y := x * Real.log x
    have hlog₁ : 1 ≤ Real.log x := calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hlarge
    have hxY : x ≤ Y := by
      exact le_mul_of_one_le_right hx.le hlog₁
    have hx₁ : 1 < x := by
      have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
      rw [Real.exp_zero] at h
      exact h.trans_le hlarge
    have hY : 1 < Y := hx₁.trans_le hxY
    have hY₀ : 0 ≤ Y := hx.le.trans hxY
    have hsub : E ⊆ Nat.primesLE ⌊Y⌋₊ := by
      intro p hp
      obtain ⟨hprime, hcut⟩ := hE p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hY₀).mpr hcut, hprime⟩
    have hcard : E.card ≤ Nat.primeCounting ⌊Y⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card hsub
    have hlogs : Real.log x / 2 ≤ Real.log (Real.sqrt Y) := by
      rw [Real.log_sqrt hY₀]
      exact div_le_div_of_nonneg_right (Real.log_le_log hx hxY) (by norm_num)
    have hlogsPos : 0 < Real.log (Real.sqrt Y) :=
      (show 0 < Real.log x / 2 by linarith only [hlog₁]).trans_le hlogs
    have hsqrt : Real.sqrt Y ≤ x := calc
      _ ≤ Real.sqrt (x ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hlogx : Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos hx]
        simpa only [Y, pow_two] using mul_le_mul_of_nonneg_left hlogx hx.le
      _ = _ := Real.sqrt_sq hx.le
    have hdiv : Real.log 4 * Y / Real.log (Real.sqrt Y) ≤ 2 * Real.log 4 * x := by
      apply (div_le_iff₀ hlogsPos).mpr
      calc
        _ = (2 * Real.log 4 * x) * (Real.log x / 2) := by dsimp only [Y]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogs (by positivity)
    calc
      _ ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) := by exact_mod_cast hcard
      _ ≤ Real.log 4 * Y / Real.log (Real.sqrt Y) + Real.sqrt Y := Chebyshev.pi_le_log4_mul_div hY
      _ ≤ 2 * Real.log 4 * x + x := add_le_add hdiv hsqrt
      _ = _ := by ring
  · have hlogLt := Real.log_lt_log hx (lt_of_not_ge hlarge)
    rw [Real.log_exp] at hlogLt
    have hcut : x * Real.log x ≤ x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogLt.le hx.le
    have hsub : E ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro p hp
      obtain ⟨hprime, hpCut⟩ := hE p hp
      exact Finset.mem_Icc.mpr ⟨hprime.one_le, (Nat.le_floor_iff hx.le).mpr (hpCut.trans hcut)⟩
    have hcard : E.card ≤ ⌊x⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    calc
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hcard
      _ ≤ x := Nat.floor_le hx.le
      _ ≤ _ := by nlinarith only [mul_nonneg hlog₄ hx.le]

theorem sum_weight_le_mul (E : Finset ℕ) (x : ℝ) (w : ℕ → ℝ) (hx : 0 < x)
    (hE : ∀ p ∈ E, p.Prime ∧ (p : ℝ) ≤ x * Real.log x) (hw : ∀ p ∈ E, w p ≤ 1) :
    (∑ p ∈ E, w p) ≤ (2 * Real.log 4 + 1) * x := by
  calc
    _ ≤ ∑ _ ∈ E, (1 : ℝ) := Finset.sum_le_sum hw
    _ = (E.card : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := card_le_mul E x hx hE

theorem stable_prime_cutoff_mass_le (A : Multiset ℕ) (x : ℝ) (hx : 0 < x)
    (hA : ∀ p ∈ A, p.Prime ∧ A.count p < p) :
    ((A.filter (fun p : ℕ => (p : ℝ) ≤ x * Real.log x)).map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤
      (2 * Real.log 4 + 1) * x := by
  let B := A.filter (fun p : ℕ => (p : ℝ) ≤ x * Real.log x)
  have hB : B ≤ A := Multiset.filter_le _ _
  have hpData (p : ℕ) (hp : p ∈ B.toFinset) : p.Prime ∧ (p : ℝ) ≤ x * Real.log x := by
    obtain ⟨hpA, hcut⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
    exact ⟨(hA p hpA).1, hcut⟩
  have hweights (p : ℕ) (hp : p ∈ B.toFinset) : (B.count p : ℝ) / (p : ℝ) ≤ 1 := by
    have hpA := Multiset.mem_of_le hB (Multiset.mem_toFinset.mp hp)
    obtain ⟨hprime, hcount⟩ := hA p hpA
    apply (div_le_one (by exact_mod_cast hprime.pos : (0 : ℝ) < (p : ℝ))).mpr
    exact_mod_cast (Multiset.count_le_of_le p hB).trans hcount.le
  calc
    _ = ∑ p ∈ B.toFinset, (B.count p : ℝ) / (p : ℝ) := by
      simpa only [nsmul_eq_mul, div_eq_mul_inv] using
        Finset.sum_multiset_map_count B (fun p : ℕ => (p : ℝ)⁻¹)
    _ ≤ _ := sum_weight_le_mul B.toFinset x _ hx hpData hweights

end Erdos312SmallPrimeSupport

end

section

namespace Erdos312WeightedPrime

open Finset Erdos312Composite

/-- The input after removing light, small, and very large prime denominators. -/
def mediumPrimeInput (N : ℝ) (A : Multiset ℕ) : Prop :=
  stablePrimes A ∧ (∀ p ∈ A, (p : ℝ) < N) ∧ gap A N⁻¹ ∧
    ∀ p ∈ A, let x := Real.log N
      x * Real.log x < (p : ℝ) ∧ Real.sqrt p * Real.log p < (A.count p : ℝ) ∧
      logCap 1 x p < (A.count p : ℝ) / p ∧ Real.log p < largePrimeCutoffLog 1 x

/-- A linear mass bound for the residual input when its support lies in a band. -/
def mediumPrimeBandEstimate (band : ℝ → ℕ → Prop) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
    mediumPrimeInput N A → (∀ p ∈ A, band (Real.log N) p) →
    (∑ p ∈ A.toFinset, Real.log p) ≤ D * (Real.log N) ^ 2 → mass A ≤ C * Real.log N

theorem reduce_to_medium_prime_input :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℝ, 2 < N → ∀ A : Multiset ℕ,
      stablePrimes A → (∀ p ∈ A, (p : ℝ) < N) → gap A N⁻¹ →
      ∃ H ≤ A, mediumPrimeInput N H ∧
        (∑ p ∈ H.toFinset, Real.log p) ≤ D * (Real.log N) ^ 2 ∧
        mass A ≤ mass H + D * Real.log N := by
  classical
  obtain ⟨B, hB, cut⟩ := reduce_to_medium_heavy_primes 1 1 (by norm_num) (by norm_num) large_prime_interval_estimate
  let C := 2 * Real.log 4 + 1
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) zero_le_one
  refine ⟨B + C, add_nonneg hB hC, ?_⟩
  intro N hN A hStable hCut hGap
  obtain ⟨G, hGA, hStableG, hCutG, hGapG, hHeavy, hBudget, hMass⟩ := cut N hN A hStable hCut hGap
  let x := Real.log N
  let small (p : ℕ) := (p : ℝ) ≤ x * Real.log x
  let H := G.filter (fun p => ¬small p)
  have hHG : H ≤ G := Multiset.filter_le _ _
  have hx : 0 < x := Real.log_pos (by linarith)
  have hMedium : mediumPrimeInput N H := by
    refine ⟨stablePrimes_of_le hHG hStableG, fun p hp => hCutG p (Multiset.mem_of_le hHG hp),
      fun T hT hM => hGapG T (hT.trans hHG) hM, ?_⟩
    intro p hp
    obtain ⟨hpG, hpLarge⟩ := Multiset.mem_filter.mp hp
    have hCount : H.count p = G.count p :=
      Multiset.count_filter_of_pos (p := fun p => ¬small p) (a := p) hpLarge
    rw [hCount]
    exact ⟨lt_of_not_ge hpLarge, by simpa only [one_mul] using hHeavy p hpG⟩
  refine ⟨H, hHG.trans hGA, hMedium, ?_, ?_⟩
  · have hSupp : H.toFinset ⊆ G.toFinset := fun p hp =>
      Multiset.mem_toFinset.mpr (Multiset.mem_of_le hHG (Multiset.mem_toFinset.mp hp))
    calc
      _ ≤ ∑ p ∈ G.toFinset, Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg hSupp (fun p _ _ => Real.log_natCast_nonneg p)
      _ ≤ B * x ^ 2 := hBudget
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (sq_nonneg x)
  · have hQ : mass (G.filter small) ≤ C * x :=
      Erdos312SmallPrimeSupport.stable_prime_cutoff_mass_le G x hx hStableG
    have hSplit : mass (G.filter small) + mass H = mass G := by rw [← mass_add, Multiset.filter_add_not]
    change _ ≤ mass H + (B + C) * x
    rw [add_mul]
    linarith only [hMass, hSplit, hQ]

private theorem filter_preserves_medium_input (N : ℝ) (A : Multiset ℕ) (hA : mediumPrimeInput N A)
    (s : ℕ → Prop) [DecidablePred s] : mediumPrimeInput N (A.filter s) := by
  obtain ⟨hStable, hCut, hGap, hHeavy⟩ := hA
  have hsub : A.filter s ≤ A := Multiset.filter_le _ _
  refine ⟨stablePrimes_of_le hsub hStable, fun p hp => hCut p (Multiset.mem_of_le hsub hp),
    fun T hT hMass => hGap T (hT.trans hsub) hMass, ?_⟩
  intro p hp
  obtain ⟨hpA, hpS⟩ := Multiset.mem_filter.mp hp
  simpa only [Multiset.count_filter_of_pos (p := s) (a := p) hpS] using hHeavy p hpA

private theorem filtered_log_budget (A : Multiset ℕ) (s : ℕ → Prop) [DecidablePred s] :
    (∑ p ∈ (A.filter s).toFinset, Real.log p) ≤ ∑ p ∈ A.toFinset, Real.log p :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)).1)
    (fun p _ _ => Real.log_natCast_nonneg p)

/-- The two disjoint bands exhaust the remaining obstruction to the stable prime exponential bound. -/
theorem exponential_of_medium_prime_bands
    (lower : mediumPrimeBandEstimate (fun x p => (p : ℝ) ≤ x ^ 2))
    (upper : mediumPrimeBandEstimate (fun x p => x ^ 2 < (p : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
      stablePrimes A → K < mass A →
      ∃ S ≤ A, 1 - Real.exp (-(c * K)) < mass S ∧ mass S ≤ 1 := by
  classical
  apply exponent_of_medium_heavy_prime_bound 1 1 (by norm_num) (by norm_num) large_prime_interval_estimate
  intro D hD
  obtain ⟨C₁, hC₁, hLower⟩ := lower D hD
  obtain ⟨C₂, hC₂, hUpper⟩ := upper D hD
  have hLog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨2 * Real.log 4 + 1 + C₁ + C₂, by positivity, ?_⟩
  intro N hN A hStable hCut hGap hHeavy hBudget
  let x := Real.log N
  let small (p : ℕ) := (p : ℝ) ≤ x * Real.log x
  let square (p : ℕ) := (p : ℝ) ≤ x ^ 2
  let Q := A.filter small
  let H := A.filter (fun p => ¬small p)
  have hx : 0 < x := Real.log_pos (by linarith)
  have hQ : mass Q ≤ (2 * Real.log 4 + 1) * x :=
    Erdos312SmallPrimeSupport.stable_prime_cutoff_mass_le A x hx hStable
  have hHA : H ≤ A := Multiset.filter_le _ _
  have hH : mediumPrimeInput N H := by
    refine ⟨stablePrimes_of_le hHA hStable, fun p hp => hCut p (Multiset.mem_of_le hHA hp),
      fun T hT hM => hGap T (hT.trans hHA) hM, ?_⟩
    intro p hp
    obtain ⟨hpA, hpSm⟩ := Multiset.mem_filter.mp hp
    have hCount : H.count p = A.count p :=
      Multiset.count_filter_of_pos (p := fun p => ¬small p) (a := p) hpSm
    rw [hCount]
    exact ⟨lt_of_not_ge hpSm, by simpa only [one_mul] using hHeavy p hpA⟩
  have hLog : (∑ p ∈ H.toFinset, Real.log p) ≤ D * x ^ 2 :=
    (filtered_log_budget A (fun p => ¬small p)).trans hBudget
  have h₁ := hLower N hN (H.filter square) (filter_preserves_medium_input N H hH square)
    (fun p hp => (Multiset.mem_filter.mp hp).2) ((filtered_log_budget H square).trans hLog)
  have h₂ := hUpper N hN (H.filter fun p => ¬square p)
    (filter_preserves_medium_input N H hH (fun p => ¬square p))
    (fun p hp => lt_of_not_ge (Multiset.mem_filter.mp hp).2) ((filtered_log_budget H (fun p => ¬square p)).trans hLog)
  have hSplit : mass Q + (mass (H.filter square) + mass (H.filter fun p => ¬square p)) = mass A := by
    rw [← mass_add, Multiset.filter_add_not, ← mass_add]
    change mass (A.filter small + A.filter (fun p => ¬small p)) = mass A
    rw [Multiset.filter_add_not]
  change mass A ≤ (2 * Real.log 4 + 1 + C₁ + C₂) * x
  rw [add_mul, add_mul]
  linarith only [hSplit, hQ, h₁, h₂]

end Erdos312WeightedPrime

end

open scoped BigOperators
open Erdos312WeightedPrime Erdos312Composite

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨D, hD, cut⟩ := reduce_to_medium_prime_input
  refine ⟨D, hD, ?_⟩
  intro N hN A hA hGap
  obtain ⟨H, hHA, hMedium, hLog, hMass⟩ := cut N hN A
    (fun p hp => ⟨(hA p hp).1, (hA p hp).2.1⟩) (fun p hp => (hA p hp).2.2) hGap
  obtain ⟨hStable, hCut, hGapH, hData⟩ := hMedium
  refine ⟨H, hHA, ?_, hGapH, hLog, hMass⟩
  intro p hp
  exact ⟨(hStable p hp).1, (hStable p hp).2, hCut p hp, by
    simpa only [logCap, largePrimeCutoffLog, one_mul] using hData p hp⟩
