import OMAReductions.R_OeisA228552_conjecture_R1
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.Basic


/-!
# Parity reduction for the prime-sum determinant

The determinant square identity is recorded for the general symmetric-matrix
setting by Zhi-Wei Sun at https://oeis.org/A228591.
The theorems below specialize it to the pinned A069191 and A228552 definitions.
-/



namespace PrimeSumMatrix

open Matrix

def parityEquiv (n l r : ℕ) (hl : l = (n + 1) / 2) (hr : r = n / 2) :
    Fin l ⊕ Fin r ≃ Fin n where
  toFun
    | .inl i => ⟨2 * i.val, by have hi := i.isLt; omega⟩
    | .inr j => ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩
  invFun i := if h : i.val % 2 = 0 then
    .inl ⟨i.val / 2, by have hi := i.isLt; omega⟩
    else .inr ⟨i.val / 2, by have hi := i.isLt; omega⟩
  left_inv i := by
    cases i with
    | inl i =>
      have he : (2 * i.val) % 2 = 0 := by omega
      dsimp only
      rw [dif_pos he]
      apply congrArg Sum.inl
      apply Fin.ext
      change (2 * i.val) / 2 = i.val
      omega
    | inr j =>
      have ho : (2 * j.val + 1) % 2 ≠ 0 := by omega
      dsimp only
      rw [dif_neg ho]
      apply congrArg Sum.inr
      apply Fin.ext
      change (2 * j.val + 1) / 2 = j.val
      omega
  right_inv i := by
    dsimp only
    split_ifs with h
    · apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    · apply Fin.ext
      change 2 * (i.val / 2) + 1 = i.val
      omega

theorem abs_det_equal_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) : |(fromBlocks A B Bᵀ 0).det| = B.det ^ 2 := by
  let e : ι ⊕ ι ≃ ι ⊕ ι := Equiv.sumComm ι ι
  let M := fromBlocks A B Bᵀ 0
  have hswap : M.submatrix (Equiv.refl _) e = fromBlocks B A 0 Bᵀ := by
    ext i j
    cases i <;> cases j <;> rfl
  calc
    |M.det| = |(M.submatrix (Equiv.refl _) e).det| :=
      (abs_det_submatrix_equiv_equiv (Equiv.refl _) e M).symm
    _ = B.det ^ 2 := by
      rw [hswap, det_fromBlocks_zero₂₁, det_transpose, ← pow_two, abs_of_nonneg (sq_nonneg _)]

/-- The half-size Hankel matrix of primality indicators starting at an odd integer. -/
def primeHankel (k start : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => if Nat.Prime (2 * (i.val + j.val) + start) then 1 else 0

theorem abs_det_primeMatrix_even (k : ℕ) :
    |(OeisA69191.primeMatrix ℤ (2 * k)).det| = (primeHankel k 3).det ^ 2 := by
  let e := parityEquiv (2 * k) k k (by omega) (by omega)
  let M := OeisA69191.primeMatrix ℤ (2 * k)
  let A : Matrix (Fin k) (Fin k) ℤ := fun i j => M (e (.inl i)) (e (.inl j))
  have hblocks : M.submatrix e e = fromBlocks A (primeHankel k 3) (primeHankel k 3)ᵀ 0 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change (if Nat.Prime (2 * i.val + (2 * j.val + 1) + 2) then (1 : ℤ) else 0) =
          if Nat.Prime (2 * (i.val + j.val) + 3) then 1 else 0
        rw [show 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val) + 3 by omega]
    | inr i =>
      cases j with
      | inl j =>
        change (if Nat.Prime ((2 * i.val + 1) + 2 * j.val + 2) then (1 : ℤ) else 0) =
          if Nat.Prime (2 * (j.val + i.val) + 3) then 1 else 0
        rw [show (2 * i.val + 1) + 2 * j.val + 2 = 2 * (j.val + i.val) + 3 by omega]
      | inr j =>
        change (if Nat.Prime ((2 * i.val + 1) + (2 * j.val + 1) + 2) then (1 : ℤ) else 0) = 0
        rw [if_neg]
        intro hp
        rcases hp.eq_two_or_odd with ht | ho <;> omega
  calc
    |M.det| = |(M.submatrix e e).det| := congrArg abs (det_submatrix_equiv_self e M).symm
    _ = (primeHankel k 3).det ^ 2 := by
      rw [hblocks]
      exact abs_det_equal_blocks A (primeHankel k 3)

theorem sequence_eq_natAbs_of_abs_det (n : ℕ) (d : ℤ)
    (hd : |(OeisA69191.primeMatrix ℤ n).det| = d ^ 2) :
    OeisA228552.a n = d.natAbs := by
  have h := congrArg Int.natAbs hd
  rw [Int.natAbs_abs, Int.natAbs_pow] at h
  rw [OeisA228552.a, OeisA69191.a, h, Nat.sqrt_eq']

theorem prime_sum_sequence_even (k : ℕ) :
    OeisA228552.a (2 * k) = (primeHankel k 3).det.natAbs :=
  sequence_eq_natAbs_of_abs_det _ _ (abs_det_primeMatrix_even k)

end PrimeSumMatrix


namespace PrimeSumMatrix

/-- An off-diagonal block matrix with a larger first block has zero determinant. -/
theorem det_fromBlocks_zero_of_card_lt {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ R) (C : Matrix κ ι R)
    (hcard : Fintype.card κ < Fintype.card ι) : (Matrix.fromBlocks 0 B C 0).det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hentry : ∃ a b : ι, σ (Sum.inl a) = Sum.inl b := by
    by_contra hn
    have hr (a : ι) : ∃ b : κ, σ (Sum.inl a) = Sum.inr b := by
      cases hs : σ (Sum.inl a) with
      | inl b => exact (hn ⟨a, b, hs⟩).elim
      | inr b => exact ⟨b, rfl⟩
    let f : ι → κ := fun a => Classical.choose (hr a)
    have hf (a : ι) : σ (Sum.inl a) = Sum.inr (f a) := Classical.choose_spec (hr a)
    have hinj : Function.Injective f := by
      intro a b hab
      apply Sum.inl.inj
      apply σ.injective
      rw [hf a, hf b, hab]
    exact hcard.not_ge (Fintype.card_le_of_injective f hinj)
  obtain ⟨a, b, hab⟩ := hentry
  rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_, smul_zero]
  rw [hab, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]

end PrimeSumMatrix


namespace PrimeSumMatrix

open Matrix

/-- Split off the first row and column from the larger of the two index blocks. -/
private def oddIndexEquiv (k : ℕ) : PUnit.{1} ⊕ (Fin k ⊕ Fin k) ≃ Fin (k + 1) ⊕ Fin k :=
  (Equiv.sumAssoc PUnit.{1} (Fin k) (Fin k)).symm.trans
    (((Equiv.sumComm PUnit.{1} (Fin k)).trans
      ((Equiv.optionEquivSumPUnit (Fin k)).symm.trans (finSuccEquiv k).symm)).sumCongr
      (Equiv.refl (Fin k)))

/-- A single entry in the larger diagonal block contributes its cofactor. -/
theorem det_odd_blocks {R : Type*} [CommRing R] {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin k) R) :
    (fromBlocks (single 0 0 1) B Bᵀ 0).det =
      (fromBlocks 0 (B.submatrix Fin.succ id) (B.submatrix Fin.succ id)ᵀ 0).det := by
  classical
  let M := fromBlocks (single 0 0 1) B Bᵀ 0
  let N := fromBlocks 0 B Bᵀ 0
  let A := B.submatrix Fin.succ id
  let a : Fin (k + 1) ⊕ Fin k := Sum.inl 0
  let u : (Fin (k + 1) ⊕ Fin k) → R := fun j => if j = a then 1 else 0
  have hN : N.det = 0 := det_fromBlocks_zero_of_card_lt B Bᵀ (by simp)
  have hM : N.updateRow a (N a + u) = M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [M, N, a, u, Matrix.updateRow_apply, hi, hj, eq_comm]
    · by_cases hi : i = 0 <;> simp [M, N, a, u, Matrix.updateRow_apply, hi]
    · simp [M, N, a, Matrix.updateRow_apply]
    · simp [M, N, a, Matrix.updateRow_apply]
  have hsplit : M.det = (N.updateRow a u).det := by
    rw [← hM, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hN, zero_add]
  let e := oddIndexEquiv k
  have e0 (i : PUnit.{1}) : e (Sum.inl i) = a := by cases i; simp [e, oddIndexEquiv, a]
  have eL (i : Fin k) : e (Sum.inr (Sum.inl i)) = Sum.inl i.succ := by simp [e, oddIndexEquiv]
  have eR (i : Fin k) : e (Sum.inr (Sum.inr i)) = Sum.inr i := by simp [e, oddIndexEquiv]
  let C : Matrix (Fin k ⊕ Fin k) PUnit.{1} R := fun i _ => N (e (Sum.inr i)) a
  have hblocks : (N.updateRow a u).submatrix e e =
      fromBlocks (1 : Matrix PUnit.{1} PUnit.{1} R) 0 C (fromBlocks 0 A Aᵀ 0) := by
    ext i j
    rcases i with ⟨⟩ | i | i <;> rcases j with ⟨⟩ | j | j <;>
      simp [e0, eL, eR, C, A, N, a, u, Matrix.fromBlocks, Matrix.updateRow_apply]
  change M.det = _
  rw [hsplit, ← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

/-- The odd block determinant reduces to the corresponding equal-block determinant. -/
theorem abs_det_odd_blocks {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℤ)
    (hEven : ∀ A B : Matrix (Fin k) (Fin k) ℤ, |(fromBlocks A B Bᵀ 0).det| = B.det ^ 2) :
    |(fromBlocks (single 0 0 1) B Bᵀ 0).det| = (B.submatrix Fin.succ id).det ^ 2 := by
  rw [det_odd_blocks]
  exact hEven 0 (B.submatrix Fin.succ id)

end PrimeSumMatrix

namespace PrimeSumMatrix

open Matrix

theorem abs_det_primeMatrix_odd (k : ℕ) :
    |(OeisA69191.primeMatrix ℤ (2 * k + 1)).det| = (primeHankel k 5).det ^ 2 := by
  let e := parityEquiv (2 * k + 1) (k + 1) k (by omega) (by omega)
  let M := OeisA69191.primeMatrix ℤ (2 * k + 1)
  let B : Matrix (Fin (k + 1)) (Fin k) ℤ := fun i j =>
    if Nat.Prime (2 * (i.val + j.val) + 3) then 1 else 0
  have hblocks : M.submatrix e e = fromBlocks (Matrix.single 0 0 1) B Bᵀ 0 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (if Nat.Prime (2 * i.val + 2 * j.val + 2) then (1 : ℤ) else 0) =
          Matrix.single 0 0 1 i j
        rw [Matrix.single_apply]
        have hprime : Nat.Prime (2 * i.val + 2 * j.val + 2) ↔ 0 = i ∧ 0 = j := by
          constructor
          · intro hp
            have ht := hp.eq_two_or_odd.resolve_right (by omega)
            constructor <;> apply Fin.ext <;> change 0 = _ <;> omega
          · rintro ⟨rfl, rfl⟩
            exact Nat.prime_two
        simp only [hprime]
      | inr j =>
        change (if Nat.Prime (2 * i.val + (2 * j.val + 1) + 2) then (1 : ℤ) else 0) =
          if Nat.Prime (2 * (i.val + j.val) + 3) then 1 else 0
        rw [show 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val) + 3 by omega]
    | inr i =>
      cases j with
      | inl j =>
        change (if Nat.Prime ((2 * i.val + 1) + 2 * j.val + 2) then (1 : ℤ) else 0) =
          if Nat.Prime (2 * (j.val + i.val) + 3) then 1 else 0
        rw [show (2 * i.val + 1) + 2 * j.val + 2 = 2 * (j.val + i.val) + 3 by omega]
      | inr j =>
        change (if Nat.Prime ((2 * i.val + 1) + (2 * j.val + 1) + 2) then (1 : ℤ) else 0) = 0
        rw [if_neg]
        intro hp
        rcases hp.eq_two_or_odd with ht | ho <;> omega
  have hminor : B.submatrix Fin.succ id = primeHankel k 5 := by
    ext i j
    change (if Nat.Prime (2 * (i.val + 1 + j.val) + 3) then (1 : ℤ) else 0) =
      if Nat.Prime (2 * (i.val + j.val) + 5) then 1 else 0
    rw [show 2 * (i.val + 1 + j.val) + 3 = 2 * (i.val + j.val) + 5 by omega]
  calc
    |M.det| = |(M.submatrix e e).det| := congrArg abs (det_submatrix_equiv_self e M).symm
    _ = (primeHankel k 5).det ^ 2 := by
      rw [hblocks, abs_det_odd_blocks B abs_det_equal_blocks, hminor]

theorem prime_sum_sequence_odd (k : ℕ) :
    OeisA228552.a (2 * k + 1) = (primeHankel k 5).det.natAbs :=
  sequence_eq_natAbs_of_abs_det _ _ (abs_det_primeMatrix_odd k)

/-- The open tail is exactly two nonvanishing assertions for half-size Hankel matrices. -/
theorem prime_sum_tail_iff : (∀ n : ℕ, 400 < n → 0 < OeisA228552.a n) ↔
    (∀ k : ℕ, 200 < k → (primeHankel k 3).det ≠ 0) ∧
    (∀ k : ℕ, 200 ≤ k → (primeHankel k 5).det ≠ 0) := by
  constructor
  · intro h
    constructor
    · intro k hk hz
      have hp := h (2 * k) (by omega)
      simp [prime_sum_sequence_even, hz] at hp
    · intro k hk hz
      have hp := h (2 * k + 1) (by omega)
      simp [prime_sum_sequence_odd, hz] at hp
  · rintro ⟨he, ho⟩ n hn
    let k := n / 2
    by_cases h : n % 2 = 0
    · have heq : n = 2 * k := by dsimp [k]; omega
      have hk : 200 < k := by omega
      rw [heq, prime_sum_sequence_even]
      exact Nat.pos_of_ne_zero (fun hz => he k hk (Int.natAbs_eq_zero.mp hz))
    · have heq : n = 2 * k + 1 := by dsimp [k]; omega
      have hk : 200 ≤ k := by omega
      rw [heq, prime_sum_sequence_odd]
      exact Nat.pos_of_ne_zero (fun hz => ho k hk (Int.natAbs_eq_zero.mp hz))

end PrimeSumMatrix


namespace HankelRecurrence

open Matrix

/-- The leading Hankel matrix of a sequence. -/
def hankel {K : Type*} (a : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => a (i.val + j.val)

/-- The discrepancy at offset `t` of an order-`r` linear recurrence. -/
def residual {K : Type*} [CommRing K] (a : ℕ → K) (r : ℕ) (c : Fin r → K) (t : ℕ) : K :=
  a (t + r) - ∑ j : Fin r, c j * a (t + j.val)

/-- If the leading order-`r` Hankel matrix is nonsingular and a recurrence first fails at
offset `r + gap`, then the leading order-`r + gap + 1` Hankel matrix is nonsingular. -/
theorem det_ne_zero_of_first_failure {K : Type*} [Field K] (a : ℕ → K) (r gap : ℕ)
    (c : Fin r → K) (hbase : (hankel a r).det ≠ 0)
    (hfit : ∀ t < r + gap, residual a r c t = 0)
    (hfail : residual a r c (r + gap) ≠ 0) : (hankel a (r + gap + 1)).det ≠ 0 := by
  classical
  let N := r + gap + 1
  let H := hankel a N
  let V : Matrix (Fin N) (Fin N) K := fun i j =>
    if r ≤ j.val then ∑ s : Fin r, if i.val = j.val - r + s.val then c s else 0 else 0
  let T : Matrix (Fin N) (Fin N) K := 1 - V
  let G := H * T
  have hVbelow (i j : Fin N) (hji : j.val ≤ i.val) : V i j = 0 := by
    dsimp only [V]
    split_ifs with hj
    · refine Finset.sum_eq_zero fun s _ => ?_
      have hs := s.isLt
      rw [if_neg (by omega)]
    · rfl
  have htri : T.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hij : i ≠ j := ne_of_gt hji
    change (1 - V) i j = 0
    simp [Matrix.sub_apply, hVbelow i j hji.le, hij]
  have hTdet : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag (i : Fin N) : T i i = 1 := by
      change (1 - V) i i = 1
      simp [Matrix.sub_apply, hVbelow i i le_rfl]
    simp only [hdiag, Finset.prod_const_one]
  have hleft (i j : Fin N) (hj : j.val < r) : G i j = a (i.val + j.val) := by
    change (H * (1 - V)) i j = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
    simp [V, not_le_of_gt hj, H, hankel]
  have hright (i j : Fin N) (hj : r ≤ j.val) :
      G i j = residual a r c (i.val + (j.val - r)) := by
    change (H * (1 - V)) i j = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    have hsum : (H * V) i j = ∑ s : Fin r, c s * a (i.val + (j.val - r) + s.val) := by
      rw [Matrix.mul_apply]
      simp only [V, if_pos hj, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      let i₀ : Fin N := ⟨j.val - r + s.val, by
        have hs := s.isLt
        have hjN := j.isLt
        omega⟩
      rw [Finset.sum_eq_single i₀]
      · simp [i₀, H, hankel, mul_comm, Nat.add_assoc]
      · intro k _ hk
        have hval : k.val ≠ j.val - r + s.val := fun heq => hk (Fin.ext heq)
        simp [hval]
      · simp
    rw [hsum]
    have hindex : i.val + (j.val - r) + r = i.val + j.val := by omega
    simp only [H, hankel, residual, hindex]
  let e : Fin r ⊕ Fin (gap + 1) ≃ Fin N := finSumFinEquiv
  have eL (i : Fin r) : (e (Sum.inl i)).val = i.val := rfl
  have eR (i : Fin (gap + 1)) : (e (Sum.inr i)).val = r + i.val := rfl
  let C : Matrix (Fin (gap + 1)) (Fin r) K :=
    fun i j => G (e (Sum.inr i)) (e (Sum.inl j))
  let D : Matrix (Fin (gap + 1)) (Fin (gap + 1)) K :=
    fun i j => residual a r c (r + i.val + j.val)
  have hblocks : G.submatrix e e = fromBlocks (hankel a r) 0 C D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change G (e (Sum.inl i)) (e (Sum.inl j)) = a (i.val + j.val)
      have hj : (e (Sum.inl j)).val < r := eL j ▸ j.isLt
      simpa only [eL] using hleft (e (Sum.inl i)) (e (Sum.inl j)) hj
    · change G (e (Sum.inl i)) (e (Sum.inr j)) = 0
      rw [hright _ _ (by rw [eR]; omega), eL, eR]
      apply hfit
      have hi := i.isLt
      have hj := j.isLt
      omega
    · rfl
    · change G (e (Sum.inr i)) (e (Sum.inr j)) = residual a r c (r + i.val + j.val)
      rw [hright _ _ (by rw [eR]; omega), eR, eR]
      congr 1
      omega
  let Drev := D.submatrix id (Fin.revPerm : Equiv.Perm (Fin (gap + 1)))
  have hDrev : Drev.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    change residual a r c (r + i.val + j.rev.val) = 0
    apply hfit
    rw [Fin.val_rev]
    omega
  have hDrevDet : Drev.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular Drev hDrev, Finset.prod_ne_zero_iff]
    intro j _
    change residual a r c (r + j.val + j.rev.val) ≠ 0
    have hj := j.isLt
    have heq : r + j.val + j.rev.val = r + gap := by rw [Fin.val_rev]; omega
    rwa [heq]
  have hDdet : D.det ≠ 0 := by
    intro hz
    apply hDrevDet
    change (D.submatrix id (Fin.revPerm : Equiv.Perm (Fin (gap + 1)))).det = 0
    rw [Matrix.det_permute', hz, mul_zero]
  have hGdet : G.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e G, hblocks, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hbase hDdet
  change H.det ≠ 0
  change (H * T).det ≠ 0 at hGdet
  simpa only [Matrix.det_mul, hTdet, mul_one] using hGdet

end HankelRecurrence


namespace HankelRecurrence

open Matrix Polynomial

/-- The linear functional sending `X ^ n` to the moment `a n`. -/
def moment {K : Type*} [CommRing K] (a : ℕ → K) : Polynomial K →ₗ[K] K :=
  Polynomial.lsum fun n => a n • (LinearMap.id : K →ₗ[K] K)

@[simp] theorem moment_monomial {K : Type*} [CommRing K] (a : ℕ → K) (n : ℕ) (b : K) :
    moment a (monomial n b) = b * a n := by
  simp [moment, smul_eq_mul, mul_comm]

@[simp] theorem moment_X_pow {K : Type*} [CommRing K] (a : ℕ → K) (n : ℕ) :
    moment a (X ^ n) = a n := by
  rw [Polynomial.X_pow_eq_monomial, moment_monomial, one_mul]

@[simp] theorem moment_C_mul {K : Type*} [CommRing K] (a : ℕ → K) (b : K) (P : Polynomial K) :
    moment a (C b * P) = b * moment a P := by
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]

/-- The monic polynomial associated to an order-`r` recurrence. -/
noncomputable def recurrencePolynomial {K : Type*} [CommRing K] (r : ℕ) (c : Fin r → K) : Polynomial K :=
  X ^ r - ∑ j : Fin r, C (c j) * X ^ j.val

theorem recurrencePolynomial_monic {K : Type*} [Field K] (r : ℕ) (c : Fin r → K) :
    (recurrencePolynomial r c).Monic :=
  Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c)

theorem recurrencePolynomial_natDegree {K : Type*} [Field K] (r : ℕ) (c : Fin r → K) :
    (recurrencePolynomial r c).natDegree = r := by
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [recurrencePolynomial, Polynomial.degree_sub_eq_left_of_degree_lt,
    Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_sum_fin_lt c

theorem moment_X_pow_mul_recurrencePolynomial {K : Type*} [CommRing K] (a : ℕ → K)
    (r : ℕ) (c : Fin r → K) (n : ℕ) :
    moment a (X ^ n * recurrencePolynomial r c) = residual a r c n := by
  simp only [recurrencePolynomial, residual, mul_sub, ← pow_add, Finset.mul_sum,
    map_sub, map_sum, moment_X_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (X ^ n) (C (c j)), ← pow_add, moment_C_mul, moment_X_pow]

theorem moment_recurrencePolynomial_sq {K : Type*} [CommRing K] (a : ℕ → K)
    (r : ℕ) (c : Fin r → K) (hfit : ∀ n < r, residual a r c n = 0) :
    moment a (recurrencePolynomial r c * recurrencePolynomial r c) = residual a r c r := by
  let P := recurrencePolynomial r c
  have hP : P = X ^ r - ∑ j : Fin r, C (c j) * X ^ j.val := rfl
  have horth (n : ℕ) (hn : n < r) : moment a (X ^ n * P) = 0 :=
    (moment_X_pow_mul_recurrencePolynomial a r c n).trans (hfit n hn)
  change moment a (P * P) = _
  calc
    _ = moment a ((X ^ r - ∑ j : Fin r, C (c j) * X ^ j.val) * P) :=
      congrArg (fun q => moment a (q * P)) hP
    _ = residual a r c r := by
      rw [sub_mul, Finset.sum_mul, map_sub, map_sum]
      have hz (j : Fin r) : moment a (C (c j) * X ^ j.val * P) = 0 := by
        rw [mul_assoc, moment_C_mul, horth j.val j.isLt, mul_zero]
      simp only [hz, Finset.sum_const_zero, sub_zero]
      exact moment_X_pow_mul_recurrencePolynomial a r c r

/-- Solving the leading Hankel system also gives its one-step Schur complement. -/
theorem exists_recurrence_fit_and_pivot {K : Type*} [Field K] (a : ℕ → K) (r : ℕ)
    (hdet : (hankel a r).det ≠ 0) :
    ∃ c : Fin r → K, (∀ n < r, residual a r c n = 0) ∧
      (hankel a (r + 1)).det = (hankel a r).det * residual a r c r := by
  let A := hankel a r
  let B : Matrix (Fin r) (Fin 1) K := fun i _ => a (i.val + r)
  let C : Matrix (Fin 1) (Fin r) K := fun _ j => a (r + j.val)
  let D : Matrix (Fin 1) (Fin 1) K := fun _ _ => a (r + r)
  let : Invertible A.det := invertibleOfNonzero hdet
  let : Invertible A := Matrix.invertibleOfDetInvertible A
  let Q := ⅟A * B
  let c : Fin r → K := fun i => Q i 0
  have hsolve : A * Q = B := Matrix.mul_invOf_cancel_left A B
  refine ⟨c, ?_, ?_⟩
  · intro n hn
    let i : Fin r := ⟨n, hn⟩
    have he := congrArg (fun M : Matrix (Fin r) (Fin 1) K => M i 0) hsolve
    change (A * Q) i 0 = a (n + r) at he
    rw [Matrix.mul_apply] at he
    apply sub_eq_zero.mpr
    rw [← he]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
    have hblocks : (hankel a (r + 1)).submatrix e e = fromBlocks A B C D := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · rfl
      · rw [Subsingleton.elim j (0 : Fin 1)]
        rfl
      · rw [Subsingleton.elim i (0 : Fin 1)]
        rfl
      · rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
        rfl
    rw [← Matrix.det_submatrix_equiv_self e (hankel a (r + 1)), hblocks,
      Matrix.det_fromBlocks₁₁, Matrix.mul_assoc, Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1),
      Matrix.sub_apply, Matrix.mul_apply]
    change A.det * (a (r + r) - ∑ j : Fin r, a (r + j.val) * c j) = _
    simp [A, residual, mul_comm]

/-- A nonsingular moment matrix gives a monic orthogonal polynomial and its norm identity. -/
theorem exists_monic_orthogonal {K : Type*} [Field K] (a : ℕ → K) (r : ℕ)
    (hdet : (hankel a r).det ≠ 0) :
    ∃ P : Polynomial K, P.Monic ∧ P.natDegree = r ∧
      (∀ n < r, moment a (X ^ n * P) = 0) ∧
      moment a (P * P) * (hankel a r).det = (hankel a (r + 1)).det := by
  obtain ⟨c, hfit, hpivot⟩ := exists_recurrence_fit_and_pivot a r hdet
  refine ⟨recurrencePolynomial r c, recurrencePolynomial_monic r c,
    recurrencePolynomial_natDegree r c, ?_, ?_⟩
  · intro n hn
    exact (moment_X_pow_mul_recurrencePolynomial a r c n).trans (hfit n hn)
  · rw [moment_recurrencePolynomial_sq a r c hfit, mul_comm, ← hpivot]

end HankelRecurrence


namespace HankelRecurrence

open Polynomial

/-- Evaluate a polynomial times `P` by taking the dot product of its coefficients
with the shifted moments of `P`. -/
theorem moment_mul_eq_sum {K : Type*} [CommRing K] (a : ℕ → K) (R P : Polynomial K)
    (N : ℕ) (hR : R.natDegree < N) :
    moment a (R * P) = ∑ n ∈ Finset.range N, R.coeff n * moment a (X ^ n * P) := by
  calc
    _ = moment a ((∑ n ∈ Finset.range N, C (R.coeff n) * X ^ n) * P) :=
      congrArg (fun U => moment a (U * P)) (R.as_sum_range_C_mul_X_pow' hR)
    _ = _ := by simp only [Finset.sum_mul, map_sum, mul_assoc, moment_C_mul]

/-- If `P` is orthogonal to lower powers, a product by a polynomial of degree at most `k`
only contributes the latter polynomial's `k`-th coefficient. -/
theorem moment_mul_eq_coeff_mul_of_orthogonal {K : Type*} [CommRing K]
    (a : ℕ → K) (k : ℕ) (R P : Polynomial K) (hR : R.natDegree ≤ k)
    (horth : ∀ n < k, moment a (X ^ n * P) = 0) :
    moment a (R * P) = R.coeff k * moment a (X ^ k * P) := by
  rw [moment_mul_eq_sum a R P (k + 1) (by omega), Finset.sum_range_succ]
  have hz : (∑ n ∈ Finset.range k, R.coeff n * moment a (X ^ n * P)) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [horth n (Finset.mem_range.mp hn), mul_zero]
  rw [hz, zero_add]

/-- The norm is one shifted dot product for a monic orthogonal polynomial. -/
theorem moment_self_eq_moment_X_pow_mul_of_monic_orthogonal {K : Type*} [CommRing K]
    (a : ℕ → K) (k : ℕ) (P : Polynomial K) (hmon : P.Monic) (hdeg : P.natDegree = k)
    (horth : ∀ n < k, moment a (X ^ n * P) = 0) :
    moment a (P * P) = moment a (X ^ k * P) := by
  rw [moment_mul_eq_coeff_mul_of_orthogonal a k P P hdeg.le horth,
    ← hdeg, hmon.coeff_natDegree, one_mul]

/-- The norm identity is independent of which monic orthogonal witness was used. -/
theorem moment_mul_self_mul_det_eq_next_of_monic_orthogonal {K : Type*} [Field K]
    (a : ℕ → K) (k : ℕ) (P : Polynomial K) (hdet : (hankel a k).det ≠ 0)
    (hmon : P.Monic) (hdeg : P.natDegree = k)
    (horth : ∀ n < k, moment a (X ^ n * P) = 0) :
    moment a (P * P) * (hankel a k).det = (hankel a (k + 1)).det := by
  obtain ⟨R, hRmon, hRdeg, hRorth, hRdet⟩ := exists_monic_orthogonal a k hdet
  have hcP : P.coeff k = 1 := hdeg ▸ hmon.coeff_natDegree
  have hcR : R.coeff k = 1 := hRdeg ▸ hRmon.coeff_natDegree
  have hnorm : moment a (P * P) = moment a (R * R) := by
    calc
      _ = moment a (X ^ k * P) :=
        moment_self_eq_moment_X_pow_mul_of_monic_orthogonal a k P hmon hdeg horth
      _ = moment a (R * P) := by
        rw [moment_mul_eq_coeff_mul_of_orthogonal a k R P hRdeg.le horth, hcR, one_mul]
      _ = moment a (P * R) := by rw [mul_comm R P]
      _ = moment a (X ^ k * R) := by
        rw [moment_mul_eq_coeff_mul_of_orthogonal a k P R hdeg.le hRorth, hcP, one_mul]
      _ = moment a (R * R) :=
        (moment_self_eq_moment_X_pow_mul_of_monic_orthogonal a k R hRmon hRdeg hRorth).symm
  rwa [hnorm]

/-- The three-term update from two consecutive monic orthogonal polynomials. -/
noncomputable def fastOrthogonalPolynomial {K : Type*} [Field K] (a : ℕ → K) (k : ℕ)
    (Pprev P : Polynomial K) : Polynomial K :=
  let h := moment a (P * P)
  let α := (moment a (X ^ (k + 1) * P) + P.coeff (k - 1) * h) / h
  let β := h / moment a (Pprev * Pprev)
  X * P - C α * P - C β * Pprev

theorem fastOrthogonalPolynomial_spec {K : Type*} [Field K] (a : ℕ → K) (k : ℕ)
    (hk : 0 < k) (Pprev P : Polynomial K)
    (hprevMon : Pprev.Monic) (hprevDeg : Pprev.natDegree = k - 1)
    (hprevOrth : ∀ n < k - 1, moment a (X ^ n * Pprev) = 0)
    (hprev : moment a (Pprev * Pprev) ≠ 0)
    (hMon : P.Monic) (hDeg : P.natDegree = k)
    (hOrth : ∀ n < k, moment a (X ^ n * P) = 0) (hP : moment a (P * P) ≠ 0) :
    let Q := fastOrthogonalPolynomial a k Pprev P
    Q.Monic ∧ Q.natDegree = k + 1 ∧ ∀ n < k + 1, moment a (X ^ n * Q) = 0 := by
  let H := moment a (P * P)
  let Hprev := moment a (Pprev * Pprev)
  let α := (moment a (X ^ (k + 1) * P) + P.coeff (k - 1) * H) / H
  let β := H / Hprev
  let Q := fastOrthogonalPolynomial a k Pprev P
  have hα : α * H = moment a (X ^ (k + 1) * P) + P.coeff (k - 1) * H :=
    div_mul_cancel₀ _ hP
  have hβ : β * Hprev = H := div_mul_cancel₀ _ hprev
  have hcn : P.coeff k = 1 := hDeg ▸ hMon.coeff_natDegree
  have hnorm : moment a (X ^ k * P) = H :=
    (moment_self_eq_moment_X_pow_mul_of_monic_orthogonal a k P hMon hDeg hOrth).symm
  have hprevNorm : moment a (X ^ (k - 1) * Pprev) = Hprev :=
    (moment_self_eq_moment_X_pow_mul_of_monic_orthogonal a (k - 1) Pprev
      hprevMon hprevDeg hprevOrth).symm
  have hpred : k - 1 + 1 = k := by omega
  have hcross_zero : moment a (P * Pprev) = 0 := by
    rw [mul_comm P Pprev, moment_mul_eq_coeff_mul_of_orthogonal a k Pprev P (by omega) hOrth,
      Polynomial.coeff_eq_zero_of_natDegree_lt (show Pprev.natDegree < k by omega), zero_mul]
  have hcross : moment a (X ^ k * Pprev) = -(P.coeff (k - 1) * Hprev) := by
    have hsmall : (∑ n ∈ Finset.range k, P.coeff n * moment a (X ^ n * Pprev)) =
        P.coeff (k - 1) * Hprev := by
      have hsplit := Finset.sum_range_succ
        (fun n => P.coeff n * moment a (X ^ n * Pprev)) (k - 1)
      rw [hpred] at hsplit
      rw [hsplit, hprevNorm]
      have hz : (∑ n ∈ Finset.range (k - 1), P.coeff n * moment a (X ^ n * Pprev)) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [hprevOrth n (Finset.mem_range.mp hn), mul_zero]
      rw [hz, zero_add]
    rw [moment_mul_eq_sum a P Pprev (k + 1) (by omega), Finset.sum_range_succ,
      hsmall, hcn, one_mul] at hcross_zero
    exact eq_neg_of_add_eq_zero_right hcross_zero
  have hdegXP : (X * P).degree = (↑(k + 1) : WithBot ℕ) := by
    simp only [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hMon.ne_zero,
      hDeg, Nat.cast_add, Nat.cast_one, add_comm]
  have hdegRest : (C α * P + C β * Pprev).degree ≤ k := by
    rw [← Polynomial.natDegree_le_iff_degree_le]
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact (Polynomial.natDegree_C_mul_le α P).trans hDeg.le
    · exact (Polynomial.natDegree_C_mul_le β Pprev).trans (by omega)
  have hdegLt : (C α * P + C β * Pprev).degree < (X * P).degree := by
    rw [hdegXP]
    exact hdegRest.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
  have hQ : Q = X * P - (C α * P + C β * Pprev) := by
    change X * P - C α * P - C β * Pprev = _
    rw [sub_sub]
  have hvalue (n : ℕ) : moment a (X ^ n * Q) = moment a (X ^ (n + 1) * P) -
      α * moment a (X ^ n * P) - β * moment a (X ^ n * Pprev) := by
    change moment a (X ^ n * (X * P - C α * P - C β * Pprev)) = _
    rw [mul_sub, mul_sub, map_sub, map_sub, ← mul_assoc (X ^ n) X P,
      ← pow_succ, ← mul_assoc (X ^ n) (C α) P, mul_comm (X ^ n) (C α), mul_assoc,
      moment_C_mul, ← mul_assoc (X ^ n) (C β) Pprev, mul_comm (X ^ n) (C β), mul_assoc,
      moment_C_mul]
  change Q.Monic ∧ Q.natDegree = k + 1 ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ]
    exact (Polynomial.monic_X.mul hMon).sub_of_left hdegLt
  · apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [hQ, Polynomial.degree_sub_eq_left_of_degree_lt hdegLt, hdegXP]
  · intro n hn
    rw [hvalue]
    by_cases hn' : n < k - 1
    · simp [hOrth (n + 1) (by omega), hOrth n (by omega), hprevOrth n hn']
    · by_cases hnk : n < k
      · have heq : n = k - 1 := by omega
        rw [heq, hpred, hnorm, hOrth _ (by omega), mul_zero, sub_zero, hprevNorm, hβ, sub_self]
      · have heq : n = k := by omega
        have hb : β * -(P.coeff (k - 1) * Hprev) = -(P.coeff (k - 1) * H) := by
          calc
            _ = -(P.coeff (k - 1) * (β * Hprev)) := by ring
            _ = _ := by rw [hβ]
        rw [heq, hnorm, hcross, hα, hb]
        ring

end HankelRecurrence


namespace HankelFast

open Polynomial HankelRecurrence

/-- The list is in increasing order of exponent. -/
noncomputable def polynomial {K : Type*} [Field K] : List K → Polynomial K
  | [] => 0
  | x :: xs => C x + X * polynomial xs

def subScaled {K : Type*} [Field K] (c : K) : List K → List K → List K
  | xs, [] => xs
  | [], y :: ys => (-c * y) :: subScaled c [] ys
  | x :: xs, y :: ys => (x - c * y) :: subScaled c xs ys

theorem polynomial_subScaled {K : Type*} [Field K] (c : K) (xs ys : List K) :
    polynomial (subScaled c xs ys) = polynomial xs - C c * polynomial ys := by
  induction ys generalizing xs with
  | nil => simp [subScaled, polynomial]
  | cons y ys ih =>
    cases xs <;> simp only [subScaled, polynomial, ih, map_sub, map_mul, map_neg] <;> ring

theorem coeff_polynomial {K : Type*} [Field K] (xs : List K) (j : ℕ) :
    (polynomial xs).coeff j = xs[j]?.getD 0 := by
  induction xs generalizing j with
  | nil => simp [polynomial]
  | cons x xs ih =>
    cases j with
    | zero => simp [polynomial]
    | succ j => simp [polynomial, ih, coeff_X_mul]

def dot {K : Type*} [Field K] (a : ℕ → K) : List K → ℕ → K
  | [], _ => 0
  | x :: xs, t => x * a t + dot a xs (t + 1)

theorem dot_eq_moment {K : Type*} [Field K] (a : ℕ → K) (xs : List K) (t : ℕ) :
    dot a xs t = moment a (X^t * polynomial xs) := by
  induction xs generalizing t with
  | nil => simp [dot, polynomial]
  | cons x xs ih =>
    simp only [dot, polynomial, mul_add, map_add, ← mul_assoc, ← pow_succ, ih]
    rw [mul_comm (X^t) (C x), moment_C_mul, moment_X_pow]

def nextCoefficients {K : Type*} [Field K] (a : ℕ → K) (k : ℕ)
    (prev cur : List K) (prevNorm curNorm : K) : List K :=
  let α := (dot a cur (k+1) + cur[k-1]?.getD 0 * curNorm) / curNorm
  let β := curNorm / prevNorm
  subScaled β (subScaled α (0 :: cur) cur) prev

/-- The checker uses two dot products and one update of the coefficients at each step. -/
def check {K : Type*} [Field K] [DecidableEq K] (a : ℕ → K) :
    ℕ → ℕ → List K → List K → K → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, k, prev, cur, prevNorm =>
    let curNorm := dot a cur k
    if curNorm = 0 then false
    else if fuel = 0 then true
    else check a fuel (k+1) cur (nextCoefficients a k prev cur prevNorm curNorm) curNorm

end HankelFast

namespace HankelFast

open Polynomial HankelRecurrence

def IsMonicOrthogonal {K : Type*} [Field K] (a : ℕ → K) (k : ℕ) (P : Polynomial K) : Prop :=
  P.Monic ∧ P.natDegree = k ∧ ∀ n < k, moment a (X^n * P) = 0

theorem polynomial_nextCoefficients {K : Type*} [Field K] (a : ℕ → K) (k : ℕ)
    (prev cur : List K) (prevNorm curNorm : K)
    (hp : prevNorm = moment a (polynomial prev * polynomial prev))
    (hc : curNorm = moment a (polynomial cur * polynomial cur)) :
    polynomial (nextCoefficients a k prev cur prevNorm curNorm) =
      fastOrthogonalPolynomial a k (polynomial prev) (polynomial cur) := by
  simp only [nextCoefficients, polynomial_subScaled, polynomial, map_zero, zero_add,
    ← coeff_polynomial, dot_eq_moment, hp, hc, fastOrthogonalPolynomial]

theorem check_sound {K : Type*} [Field K] [DecidableEq K] (a : ℕ → K)
    (fuel k : ℕ) (prev cur : List K) (prevNorm : K) (hk : 0 < k)
    (hprev : IsMonicOrthogonal a (k-1) (polynomial prev))
    (hcur : IsMonicOrthogonal a k (polynomial cur))
    (hp : prevNorm = moment a (polynomial prev * polynomial prev))
    (hpnz : prevNorm ≠ 0) (hdet : (hankel a k).det ≠ 0)
    (hcheck : check a fuel k prev cur prevNorm = true) :
    ∀ i ≤ fuel, (hankel a (k+i)).det ≠ 0 := by
  induction fuel generalizing k prev cur prevNorm with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact hdet
  | succ fuel ih =>
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      exact hdet
    let curNorm := dot a cur k
    have hcnz : curNorm ≠ 0 := by
      intro hz
      simp [check, show dot a cur k = 0 from hz] at hcheck
    have hc : curNorm = moment a (polynomial cur * polynomial cur) := by
      rw [show curNorm = dot a cur k from rfl, dot_eq_moment]
      exact (moment_self_eq_moment_X_pow_mul_of_monic_orthogonal a k (polynomial cur)
        hcur.1 hcur.2.1 hcur.2.2).symm
    have hdetNext : (hankel a (k+1)).det ≠ 0 := by
      rw [← moment_mul_self_mul_det_eq_next_of_monic_orthogonal a k (polynomial cur)
        hdet hcur.1 hcur.2.1 hcur.2.2, ← hc]
      exact mul_ne_zero hcnz hdet
    by_cases hi1 : i = 1
    · subst i
      exact hdetNext
    have hfuel : fuel ≠ 0 := by omega
    let next := nextCoefficients a k prev cur prevNorm curNorm
    have hcheckNext : check a fuel (k+1) cur next curNorm = true := by
      simpa only [check, show dot a cur k ≠ 0 from hcnz, if_false, hfuel] using hcheck
    have hnext : IsMonicOrthogonal a (k+1) (polynomial next) := by
      change IsMonicOrthogonal a (k+1)
        (polynomial (nextCoefficients a k prev cur prevNorm curNorm))
      rw [polynomial_nextCoefficients a k prev cur prevNorm curNorm hp hc]
      exact fastOrthogonalPolynomial_spec a k hk (polynomial prev) (polynomial cur)
        hprev.1 hprev.2.1 hprev.2.2 (by rw [← hp]; exact hpnz)
        hcur.1 hcur.2.1 hcur.2.2 (by rw [← hc]; exact hcnz)
    have hshift : k + 1 + (i - 1) = k + i := by omega
    rw [← hshift]
    exact ih (k+1) cur next curNorm (by omega) (by simpa using hcur) hnext hc hcnz
      hdetNext hcheckNext (i-1) (by omega)

end HankelFast

namespace HankelFast

open Polynomial HankelRecurrence

/-- Check `fuel` successive nonzero norms and return the coefficient lists and
previous norm for the next block. -/
def run {K : Type*} [Field K] [DecidableEq K] (a : ℕ → K) :
    ℕ → ℕ → List K → List K → K → Option (List K × List K × K)
  | 0, _, prev, cur, prevNorm => some (prev, cur, prevNorm)
  | fuel + 1, k, prev, cur, prevNorm =>
    let curNorm := dot a cur k
    if curNorm = 0 then none
    else run a fuel (k + 1) cur (nextCoefficients a k prev cur prevNorm curNorm) curNorm

/-- A successful block verifies every leading determinant in the interval and
returns the orthogonal polynomials and nonzero norm needed for the next block. -/
theorem run_sound {K : Type*} [Field K] [DecidableEq K] (a : ℕ → K)
    (fuel k : ℕ) (prev cur : List K) (prevNorm : K) (hk : 0 < k)
    (hprev : IsMonicOrthogonal a (k - 1) (polynomial prev))
    (hcur : IsMonicOrthogonal a k (polynomial cur))
    (hp : prevNorm = moment a (polynomial prev * polynomial prev))
    (hpnz : prevNorm ≠ 0) (hdet : (hankel a k).det ≠ 0)
    (prev' cur' : List K) (prevNorm' : K)
    (hrun : run a fuel k prev cur prevNorm = some (prev', cur', prevNorm')) :
    (∀ i ≤ fuel, (hankel a (k + i)).det ≠ 0) ∧
      IsMonicOrthogonal a (k + fuel - 1) (polynomial prev') ∧
      IsMonicOrthogonal a (k + fuel) (polynomial cur') ∧
      prevNorm' = moment a (polynomial prev' * polynomial prev') ∧ prevNorm' ≠ 0 := by
  induction fuel generalizing k prev cur prevNorm with
  | zero =>
    have hend : (prev, cur, prevNorm) = (prev', cur', prevNorm') := Option.some.inj hrun
    simp only [Prod.mk.injEq] at hend
    rcases hend with ⟨rfl, rfl, rfl⟩
    simp only [Nat.add_zero]
    refine ⟨?_, hprev, hcur, hp, hpnz⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    exact hdet
  | succ fuel ih =>
    let curNorm := dot a cur k
    have hcnz : curNorm ≠ 0 := by
      intro hz
      simp [run, show dot a cur k = 0 from hz] at hrun
    let next := nextCoefficients a k prev cur prevNorm curNorm
    have hrunNext : run a fuel (k + 1) cur next curNorm = some (prev', cur', prevNorm') := by
      simpa only [run, if_neg (show dot a cur k ≠ 0 from hcnz)] using hrun
    have hc : curNorm = moment a (polynomial cur * polynomial cur) := by
      rw [show curNorm = dot a cur k from rfl, dot_eq_moment]
      exact (moment_self_eq_moment_X_pow_mul_of_monic_orthogonal a k (polynomial cur)
        hcur.1 hcur.2.1 hcur.2.2).symm
    have hdetNext : (hankel a (k + 1)).det ≠ 0 := by
      rw [← moment_mul_self_mul_det_eq_next_of_monic_orthogonal a k (polynomial cur)
        hdet hcur.1 hcur.2.1 hcur.2.2, ← hc]
      exact mul_ne_zero hcnz hdet
    have hnext : IsMonicOrthogonal a (k + 1) (polynomial next) := by
      change IsMonicOrthogonal a (k + 1)
        (polynomial (nextCoefficients a k prev cur prevNorm curNorm))
      rw [polynomial_nextCoefficients a k prev cur prevNorm curNorm hp hc]
      exact fastOrthogonalPolynomial_spec a k hk (polynomial prev) (polynomial cur)
        hprev.1 hprev.2.1 hprev.2.2 (by rw [← hp]; exact hpnz)
        hcur.1 hcur.2.1 hcur.2.2 (by rw [← hc]; exact hcnz)
    obtain ⟨hall, hprevEnd, hcurEnd, hnormEnd, hnzEnd⟩ :=
      ih (k + 1) cur next curNorm (by omega) (by simpa using hcur) hnext hc hcnz hdetNext hrunNext
    have hidx : k + (fuel + 1) = k + 1 + fuel := by omega
    refine ⟨?_, ?_, ?_, hnormEnd, hnzEnd⟩
    · intro i hi
      cases i with
      | zero => simpa only [Nat.add_zero] using hdet
      | succ i =>
        have hi' : i ≤ fuel := by omega
        have hshift : k + (i + 1) = k + 1 + i := by omega
        rw [hshift]
        exact hall i hi'
    · simpa only [← hidx] using hprevEnd
    · simpa only [← hidx] using hcurEnd

end HankelFast


namespace PrimeMask5000

/-- Bit `n` marks a prime for every `n < 5000`. -/
def primeMask5000 : Nat :=
  0x820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
-- Trial division and its soundness proof are adapted from
-- proofs/OeisA228552.conjecture.R1.H1.lean (Apache-2.0).
def isPrimeAux (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n fuel (d + 1)

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n 70 2

theorem isPrimeAux_true_iff :
    ∀ (fuel d n : Nat), 2 ≤ d → n < (d + fuel) * (d + fuel) →
      (isPrimeAux n fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n)
  | 0, d, n, _, hn => by
    simp only [isPrimeAux, Nat.add_zero] at *
    constructor
    · intro _ m hm1 hm2
      have : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
      omega
    · intro _; trivial
  | fuel + 1, d, n, hd, hn => by
    simp only [isPrimeAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro m hm1 hm2
      have : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hmod : n % d = 0
      · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hmod
        simp only [hbeq, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, Nat.le_of_not_lt hgt, hdvd⟩
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hn' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
          have : d + 1 + fuel = d + (fuel + 1) := by omega
          rw [this]; exact hn
        rw [isPrimeAux_true_iff fuel (d + 1) n (by omega) hn']
        constructor
        · intro h m hm1 hm2 hm_dvd
          rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
          · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
          · exact h m hlt hm2 hm_dvd
        · intro h m hm1 hm2
          exact h m (by omega) hm2

theorem isPrimeBool_iff_prime {n : Nat} (hn : n < 5000) :
    isPrimeBool n = true ↔ Nat.Prime n := by
  simp only [isPrimeBool]
  by_cases hn2 : n < 2
  · simp only [hn2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · simp only [hn2, ↓reduceIte]
    have hn_bound : n < (2 + 70) * (2 + 70) := by omega
    rw [isPrimeAux_true_iff 70 2 n le_rfl hn_bound]
    constructor
    · intro h
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmf_p : n.minFac.Prime := Nat.minFac_prime hne1
      have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_sq' : n.minFac * n.minFac ≤ n := by simpa [sq] using hmf_sq
      exact h n.minFac hmf_p.two_le hmf_sq' hmf_dvd
    · intro hp m hm2 hmsq hdvd
      rcases hp.eq_one_or_self_of_dvd m hdvd with rfl | rfl
      · omega
      · have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
        omega


/-- Check the mask below the supplied exclusive bound. -/
def checkPrimeMask : Nat → Bool
  | 0 => true
  | k + 1 => (primeMask5000.testBit k == isPrimeBool k) && checkPrimeMask k

theorem checkPrimeMask_sound (k : Nat) (h : checkPrimeMask k = true) (n : Nat) (hn : n < k) :
    primeMask5000.testBit n = isPrimeBool n := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkPrimeMask, Bool.and_eq_true, beq_iff_eq] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem checkPrimeMask5000 : checkPrimeMask 5000 = true := by
  decide +kernel

theorem primeMask5000_testBit_iff {n : Nat} (hn : n < 5000) :
    primeMask5000.testBit n = true ↔ Nat.Prime n := by
  rw [checkPrimeMask_sound 5000 checkPrimeMask5000 n hn, isPrimeBool_iff_prime hn]

theorem primeMask5000_testBit {n : Nat} (hn : n < 5000) :
    primeMask5000.testBit n = decide (Nat.Prime n) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact primeMask5000_testBit_iff hn

theorem primeMask5000_correct :
    ∀ n : Fin 5000, primeMask5000.testBit n.val = decide (Nat.Prime n.val) :=
  fun n => primeMask5000_testBit n.isLt

end PrimeMask5000


namespace HankelFastNat487

/-- The field-valued moment sequence represented by a Boolean mask. -/
def sequence (mask : ℕ → Bool) (t : ℕ) : ZMod 487 := if mask t then 1 else 0

/-- Only one modulus is needed after summing this masked dot product. -/
def dot (mask : ℕ → Bool) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, t => (if mask t then x else 0) + dot mask xs (t + 1)

def subMul (x b y : ℕ) : ℕ := (x + 487 - (b * y) % 487) % 487

def subScaled (b : ℕ) : List ℕ → List ℕ → List ℕ
  | xs, [] => xs
  | [], y :: ys => subMul 0 b y :: subScaled b [] ys
  | x :: xs, y :: ys => subMul x b y :: subScaled b xs ys

/-- Modular exponentiation with the fixed addition chain for `487 - 2`. -/
def inverse (x : ℕ) : ℕ :=
  let x₂ := (x * x) % 487
  let x₄ := (x₂ * x₂) % 487
  let x₈ := (x₄ * x₄) % 487
  let x₁₆ := (x₈ * x₈) % 487
  let x₃₂ := (x₁₆ * x₁₆) % 487
  let x₆₄ := (x₃₂ * x₃₂) % 487
  let x₁₂₈ := (x₆₄ * x₆₄) % 487
  let x₂₅₆ := (x₁₂₈ * x₁₂₈) % 487
  (x₂₅₆ * x₁₂₈ * x₆₄ * x₃₂ * x₄ * x) % 487

def nextCoefficients (mask : ℕ → Bool) (k : ℕ) (prev cur : List ℕ)
    (prevNorm curNorm : ℕ) : List ℕ :=
  let α := ((dot mask cur (k + 1) + cur[k - 1]?.getD 0 * curNorm) * inverse curNorm) % 487
  let β := (curNorm * inverse prevNorm) % 487
  subScaled β (subScaled α (0 :: cur) cur) prev

/-- Run the field recurrence using only natural-number arithmetic. -/
def run (mask : ℕ → Bool) : ℕ → ℕ → List ℕ → List ℕ → ℕ → Option (List ℕ × List ℕ × ℕ)
  | 0, _, prev, cur, prevNorm => some (prev, cur, prevNorm)
  | fuel + 1, k, prev, cur, prevNorm =>
    let curNorm := dot mask cur k % 487
    if curNorm = 0 then none
    else run mask fuel (k + 1) cur (nextCoefficients mask k prev cur prevNorm curNorm) curNorm

abbrev castCoefficients (xs : List ℕ) : List (ZMod 487) := xs.map (fun x => (x : ZMod 487))

@[simp] private theorem castCoefficients_nil : castCoefficients [] = [] := rfl

@[simp] private theorem castCoefficients_cons (x : ℕ) (xs : List ℕ) :
    castCoefficients (x :: xs) = (x : ZMod 487) :: castCoefficients xs := rfl

def castState (s : List ℕ × List ℕ × ℕ) : List (ZMod 487) × List (ZMod 487) × ZMod 487 :=
  (castCoefficients s.1, castCoefficients s.2.1, (s.2.2 : ZMod 487))

private theorem cast_dot [Fact (Nat.Prime 487)] (mask : ℕ → Bool) (xs : List ℕ) (t : ℕ) :
    (dot mask xs t : ZMod 487) = HankelFast.dot (sequence mask) (castCoefficients xs) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => cases h : mask t <;> simp [dot, HankelFast.dot, sequence, h, ih]

private theorem cast_subMul (x b y : ℕ) :
    (subMul x b y : ZMod 487) = (x : ZMod 487) - (b : ZMod 487) * (y : ZMod 487) := by
  have hmod := Nat.mod_lt (b * y) (by decide : 0 < 487)
  rw [subMul, ZMod.natCast_mod, Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_mul]

private theorem cast_subScaled [Fact (Nat.Prime 487)] (b : ℕ) (xs ys : List ℕ) :
    castCoefficients (subScaled b xs ys) =
      HankelFast.subScaled (b : ZMod 487) (castCoefficients xs) (castCoefficients ys) := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih => cases xs <;> simp [subScaled, HankelFast.subScaled, cast_subMul, ih]

private theorem cast_inverse [Fact (Nat.Prime 487)] (x : ℕ) :
    (inverse x : ZMod 487) = (x : ZMod 487)⁻¹ := by
  have hpow : (inverse x : ZMod 487) = (x : ZMod 487) ^ (485 : ℕ) := by
    simp only [inverse, ZMod.natCast_mod, Nat.cast_mul]
    ring
  rw [hpow]
  by_cases hx : (x : ZMod 487) = 0
  · simp [hx]
  · have hf : (x : ZMod 487) ^ (486 : ℕ) = 1 := ZMod.pow_card_sub_one_eq_one hx
    calc
      _ = (x : ZMod 487) ^ (485 : ℕ) * (x * (x : ZMod 487)⁻¹) := by
        rw [mul_inv_cancel₀ hx, mul_one]
      _ = _ := by rw [← mul_assoc, ← pow_succ, hf, one_mul]

private theorem cast_getD (xs : List ℕ) (j : ℕ) :
    (xs[j]?.getD 0 : ZMod 487) = (castCoefficients xs)[j]?.getD 0 := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih => cases j <;> simp [ih]

private theorem cast_nextCoefficients [Fact (Nat.Prime 487)] (mask : ℕ → Bool) (k : ℕ)
    (prev cur : List ℕ) (prevNorm curNorm : ℕ) :
    castCoefficients (nextCoefficients mask k prev cur prevNorm curNorm) =
      HankelFast.nextCoefficients (sequence mask) k (castCoefficients prev) (castCoefficients cur)
        (prevNorm : ZMod 487) (curNorm : ZMod 487) := by
  simp only [nextCoefficients, HankelFast.nextCoefficients, cast_subScaled,
    castCoefficients_cons, Nat.cast_zero, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    cast_dot, cast_getD, cast_inverse, div_eq_mul_inv]

/-- Reduce the natural-number endpoint modulo 487 to obtain the checked field endpoint. -/
theorem cast_run [Fact (Nat.Prime 487)] (mask : ℕ → Bool) (fuel k : ℕ)
    (prev cur : List ℕ) (prevNorm : ℕ) :
    (run mask fuel k prev cur prevNorm).map castState =
      HankelFast.run (sequence mask) fuel k (castCoefficients prev) (castCoefficients cur)
        (prevNorm : ZMod 487) := by
  induction fuel generalizing k prev cur prevNorm with
  | zero => rfl
  | succ fuel ih =>
    let n := dot mask cur k % 487
    have hn : (n : ZMod 487) = HankelFast.dot (sequence mask) (castCoefficients cur) k := by
      rw [show n = dot mask cur k % 487 from rfl, ZMod.natCast_mod, cast_dot]
    have hlt : n < 487 := Nat.mod_lt _ (by decide)
    have hzero : ((n : ZMod 487) = 0) ↔ n = 0 := by
      constructor
      · intro h
        have hval := congrArg ZMod.val h
        simpa only [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] using hval
      · intro h
        simp [h]
    simp only [run, HankelFast.run, ← hn, hzero]
    change (if n = 0 then none else run mask fuel (k + 1) cur
      (nextCoefficients mask k prev cur prevNorm n) n).map castState = _
    split_ifs
    · rfl
    · rw [ih, cast_nextCoefficients]

/-- A successful natural-number run certifies the determinant interval without
requiring the terminal coefficient lists to be included in the certificate. -/
theorem run_sound_of_isSome [Fact (Nat.Prime 487)] (mask : ℕ → Bool) (fuel k : ℕ)
    (prev cur : List ℕ) (prevNorm : ℕ) (hk : 0 < k)
    (hprev : HankelFast.IsMonicOrthogonal (sequence mask) (k - 1)
      (HankelFast.polynomial (castCoefficients prev)))
    (hcur : HankelFast.IsMonicOrthogonal (sequence mask) k
      (HankelFast.polynomial (castCoefficients cur)))
    (hp : (prevNorm : ZMod 487) = HankelRecurrence.moment (sequence mask)
      (HankelFast.polynomial (castCoefficients prev) * HankelFast.polynomial (castCoefficients prev)))
    (hpnz : (prevNorm : ZMod 487) ≠ 0)
    (hdet : (HankelRecurrence.hankel (sequence mask) k).det ≠ 0)
    (hrun : (run mask fuel k prev cur prevNorm).isSome = true) :
    ∀ i ≤ fuel, (HankelRecurrence.hankel (sequence mask) (k + i)).det ≠ 0 := by
  cases hresult : run mask fuel k prev cur prevNorm with
  | none => simp [hresult] at hrun
  | some result =>
    rcases result with ⟨prev', cur', norm'⟩
    have hchecked : HankelFast.run (sequence mask) fuel k (castCoefficients prev)
        (castCoefficients cur) (prevNorm : ZMod 487) =
        some (castCoefficients prev', castCoefficients cur', (norm' : ZMod 487)) := by
      rw [← cast_run, hresult]
      rfl
    exact (HankelFast.run_sound (sequence mask) fuel k (castCoefficients prev)
      (castCoefficients cur) (prevNorm : ZMod 487) hk hprev hcur hp hpnz hdet
      (castCoefficients prev') (castCoefficients cur') (norm' : ZMod 487) hchecked).1

end HankelFastNat487

namespace HankelFastNat487

theorem run_add (mask : ℕ → Bool) (first second k : ℕ)
    (prev cur : List ℕ) (norm : ℕ) :
    run mask (first + second) k prev cur norm =
      (run mask first k prev cur norm).bind
        (fun state ↦ run mask second (k + first) state.1 state.2.1 state.2.2) := by
  induction first generalizing k prev cur norm with
  | zero => simp [run]
  | succ first ih =>
    rw [Nat.succ_add]
    by_cases h : dot mask cur k % 487 = 0
    · simp [run, h]
    · have hindex : k + 1 + first = k + (first + 1) := by omega
      simp only [run, if_neg h, ih, hindex]

theorem isSome_append {mask : ℕ → Bool} {first second k : ℕ}
    {prev cur prev' cur' : List ℕ} {norm norm' : ℕ}
    (hfirst : run mask first k prev cur norm = some (prev', cur', norm'))
    (hsecond : (run mask second (k + first) prev' cur' norm').isSome = true) :
    (run mask (first + second) k prev cur norm).isSome = true := by
  rw [run_add, hfirst]
  exact hsecond

end HankelFastNat487

namespace PrimeSumFast487

open Matrix Polynomial HankelFast HankelRecurrence

local instance : Fact (Nat.Prime 487) := ⟨by decide +kernel⟩

def sequence (start n : ℕ) : (ZMod 487) :=
  if PrimeMask5000.primeMask5000.testBit (2*n+start) then 1 else 0


def inverseA : Matrix (Fin 8) (Fin 8) (ZMod 487) :=
  !![1,0,0,486,0,0,0,0;
     0,242,243,244,1,0,0,1;
     0,243,244,243,0,0,1,0;
     486,244,243,244,0,1,0,0;
     0,1,0,0,0,0,0,486;
     0,0,0,1,0,0,486,0;
     0,0,1,0,0,486,0,0;
     0,1,0,0,486,0,0,0]

def inverseC : Matrix (Fin 8) (Fin 8) (ZMod 487) :=
  !![244,242,243,0,1,0,0,1;
     242,243,244,1,0,0,1,0;
     243,244,243,0,0,1,0,0;
     0,1,0,0,0,0,0,486;
     1,0,0,0,0,0,486,0;
     0,0,1,0,0,486,0,0;
     0,1,0,0,486,0,0,0;
     1,0,0,486,0,0,0,0]

private theorem det8_ne_zero (a : ℕ → (ZMod 487)) (inv : Matrix (Fin 8) (Fin 8) (ZMod 487))
    (h : ∀ i j, (hankel a 8 * inv) i j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 487)) i j) :
    (hankel a 8).det ≠ 0 := by
  have hi : hankel a 8 * inv = 1 := by ext i j; exact h i j
  intro hz
  have hd := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_one, hz, zero_mul] at hd
  exact zero_ne_one hd

private theorem seed (a : ℕ → (ZMod 487)) (cs : List (ZMod 487)) (k : ℕ) (hlen : cs.length = k+1)
    (hc : cs[k]?.getD 0 = 1) (horth : ∀ n : Fin k, dot a cs n.val = 0) :
    IsMonicOrthogonal a k (polynomial cs) := by
  have htop : (polynomial cs).coeff k = 1 := by rw [coeff_polynomial, hc]
  have hdeg : (polynomial cs).natDegree = k := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [coeff_polynomial, List.getElem?_eq_none (by omega)]
      rfl
    · exact le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero)
  refine ⟨?_, hdeg, ?_⟩
  · change (polynomial cs).leadingCoeff = 1
    rw [← coeff_natDegree, hdeg, htop]
  · intro n hn
    rw [← dot_eq_moment]
    exact horth ⟨n, hn⟩


structure ValidCheckpoint (a : ℕ → (ZMod 487)) (k : ℕ) (prev cur : List (ZMod 487)) (prevNorm : (ZMod 487)) : Prop where
  nonzero : ∀ n, 8 ≤ n → n ≤ k → (hankel a n).det ≠ 0
  prevOrthogonal : IsMonicOrthogonal a (k-1) (polynomial prev)
  curOrthogonal : IsMonicOrthogonal a k (polynomial cur)
  normEq : prevNorm = moment a (polynomial prev * polynomial prev)
  normNeZero : prevNorm ≠ 0

private theorem initial_checkpoint (a : ℕ → (ZMod 487)) (prev cur : List (ZMod 487)) (prevNorm : (ZMod 487))
    (hdet8 : (hankel a 8).det ≠ 0)
    (hprev : IsMonicOrthogonal a 8 (polynomial prev))
    (hcur : IsMonicOrthogonal a 9 (polynomial cur))
    (hpv : dot a prev 8 = prevNorm) (hpn : prevNorm ≠ 0) :
    ValidCheckpoint a 9 prev cur prevNorm := by
  have hnorm : prevNorm = moment a (polynomial prev * polynomial prev) := by
    rw [← hpv, dot_eq_moment, moment_self_eq_moment_X_pow_mul_of_monic_orthogonal a 8
      (polynomial prev) hprev.1 hprev.2.1 hprev.2.2]
  have hdet9 : (hankel a 9).det ≠ 0 := by
    rw [← moment_mul_self_mul_det_eq_next_of_monic_orthogonal a 8 (polynomial prev)
      hdet8 hprev.1 hprev.2.1 hprev.2.2, ← hnorm]
    exact mul_ne_zero hpn hdet8
  refine ⟨?_, hprev, hcur, hnorm, hpn⟩
  intro n hn₁ hn₂
  by_cases hn : n = 8
  · subst n
    exact hdet8
  · have hn' : n = 9 := by omega
    subst n
    exact hdet9



def mask (start t : ℕ) : Bool := PrimeMask5000.primeMask5000.testBit (2*t+start)

open HankelFastNat487 (castCoefficients)

def prevNatA : List ℕ := [486,244,242,244,0,1,0,0,1]
def curNatA : List ℕ := [323,326,485,324,486,164,1,0,164,1]
def prevNatC : List ℕ := [244,244,242,486,0,1,0,0,1]
def curNatC : List ℕ := [95,98,195,293,486,195,1,0,195,1]

private theorem nonzero_from_nat_certificate (start bound : ℕ) (prev cur : List ℕ)
    (norm : ℕ) (seedState : ValidCheckpoint (sequence start) 9
      (castCoefficients prev) (castCoefficients cur) (norm : (ZMod 487)))
    (hcheck : (HankelFastNat487.run (mask start) (bound-9) 9 prev cur norm).isSome = true) :
    ∀ k, 8 ≤ k → k ≤ bound → (hankel (sequence start) k).det ≠ 0 := by
  intro k hk hbound
  by_cases h : k = 8
  · subst k
    exact seedState.nonzero 8 le_rfl (by decide)
  have hstep := HankelFastNat487.run_sound_of_isSome (mask start) (bound-9) 9 prev cur norm
    (by decide) seedState.prevOrthogonal seedState.curOrthogonal seedState.normEq seedState.normNeZero
    (seedState.nonzero 9 (by decide) le_rfl) hcheck (k-9) (by omega)
  have hindex : 9 + (k-9) = k := by omega
  rw [hindex] at hstep
  exact hstep



def natPrevA1 : List ℕ := List.flatten [
  [269, 462, 211, 47, 103, 146, 106, 389, 149, 385, 315, 367, 387, 266, 344, 94, 197, 368, 194, 305, 172, 179, 266, 27, 459, 271, 228, 112, 348, 328, 99, 135],
  [408, 446, 383, 102, 372, 61, 288, 202, 288, 377, 427, 75, 7, 414, 468, 75, 1]]

def natCurA1 : List ℕ := List.flatten [
  [391, 170, 75, 392, 10, 363, 260, 435, 45, 48, 482, 111, 466, 470, 50, 311, 349, 159, 484, 300, 19, 133, 77, 299, 346, 146, 128, 391, 421, 199, 157, 361],
  [132, 265, 25, 268, 366, 335, 166, 355, 108, 388, 36, 239, 435, 40, 57, 119, 317, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA1 : HankelFastNat487.run (mask 3) 40 9 prevNatA curNatA 242 =
    some (natPrevA1, natCurA1, 346) := by decide +kernel

def natPrevA2 : List ℕ := List.flatten [
  [197, 447, 374, 321, 420, 471, 85, 48, 76, 267, 103, 347, 452, 471, 212, 187, 243, 127, 277, 168, 315, 416, 159, 287, 369, 364, 466, 51, 380, 281, 226, 80],
  [406, 295, 218, 284, 160, 171, 8, 361, 474, 108, 250, 157, 132, 343, 100, 352, 244, 242, 274, 463, 2, 141, 363, 410, 367, 236, 258, 182, 195, 297, 321, 117],
  [297, 417, 373, 14, 14, 152, 484, 232, 366, 26, 304, 356, 289, 102, 82, 411, 318, 210, 233, 247, 447, 42, 479, 275, 1]]

def natCurA2 : List ℕ := List.flatten [
  [398, 365, 149, 38, 86, 311, 483, 396, 399, 155, 367, 363, 16, 402, 478, 333, 261, 106, 485, 471, 62, 84, 55, 406, 300, 212, 424, 116, 180, 77, 137, 153],
  [58, 266, 357, 272, 229, 152, 451, 50, 275, 42, 13, 305, 446, 338, 317, 139, 154, 258, 24, 120, 412, 99, 114, 246, 136, 12, 86, 218, 91, 486, 62, 466],
  [443, 175, 256, 16, 389, 213, 390, 77, 71, 402, 86, 337, 260, 407, 133, 251, 451, 391, 291, 238, 317, 468, 308, 421, 288, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA2 : HankelFastNat487.run (mask 3) 40 49 natPrevA1 natCurA1 346 =
    some (natPrevA2, natCurA2, 278) := by decide +kernel

def natPrevA3 : List ℕ := List.flatten [
  [223, 48, 360, 448, 155, 60, 398, 177, 205, 343, 406, 268, 106, 129, 242, 363, 459, 416, 105, 315, 163, 41, 290, 334, 358, 124, 268, 270, 425, 242, 385, 450],
  [394, 319, 387, 173, 6, 244, 243, 410, 191, 48, 263, 469, 248, 7, 188, 334, 237, 171, 389, 84, 21, 211, 454, 380, 337, 345, 287, 200, 349, 344, 369, 41],
  [98, 399, 111, 402, 302, 320, 194, 244, 320, 358, 21, 185, 201, 31, 213, 407, 235, 231, 99, 477, 133, 224, 390, 469, 117, 93, 242, 66, 177, 273, 280, 116],
  [290, 486, 32, 264, 315, 369, 49, 131, 240, 291, 16, 371, 395, 435, 456, 214, 465, 184, 308, 245, 90, 298, 267, 204, 91, 313, 470, 38, 309, 218, 276, 173],
  [1]]

def natCurA3 : List ℕ := List.flatten [
  [98, 391, 279, 314, 191, 87, 96, 21, 439, 343, 224, 413, 88, 141, 362, 26, 399, 339, 31, 317, 390, 16, 16, 167, 336, 283, 381, 342, 30, 475, 63, 3],
  [230, 260, 220, 138, 467, 39, 379, 373, 166, 82, 95, 315, 346, 184, 436, 157, 124, 463, 309, 312, 55, 191, 436, 396, 272, 336, 377, 236, 0, 45, 478, 410],
  [250, 328, 11, 178, 253, 253, 181, 79, 484, 246, 180, 267, 424, 32, 238, 104, 177, 251, 481, 461, 275, 279, 361, 132, 59, 26, 37, 61, 64, 121, 308, 270],
  [409, 101, 446, 12, 33, 19, 310, 423, 432, 130, 167, 257, 284, 126, 288, 66, 232, 256, 252, 141, 443, 55, 55, 300, 78, 311, 357, 261, 411, 39, 202, 168],
  [436, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA3 : HankelFastNat487.run (mask 3) 40 89 natPrevA2 natCurA2 278 =
    some (natPrevA3, natCurA3, 362) := by decide +kernel

def natPrevA4 : List ℕ := List.flatten [
  [1, 95, 456, 105, 134, 239, 296, 385, 69, 359, 75, 427, 366, 129, 413, 153, 359, 114, 472, 81, 439, 336, 351, 146, 253, 2, 363, 41, 160, 177, 319, 411],
  [0, 463, 387, 471, 230, 246, 448, 421, 261, 483, 98, 59, 205, 90, 197, 10, 102, 417, 454, 149, 422, 446, 233, 321, 213, 346, 111, 209, 419, 271, 18, 331],
  [88, 63, 358, 197, 474, 223, 73, 219, 41, 276, 96, 391, 403, 419, 291, 390, 382, 8, 430, 79, 339, 207, 464, 475, 412, 188, 53, 222, 190, 183, 391, 306],
  [288, 213, 368, 371, 234, 478, 113, 12, 281, 196, 94, 346, 427, 144, 402, 68, 273, 119, 407, 278, 151, 420, 357, 337, 271, 92, 16, 350, 334, 483, 434, 305],
  [80, 370, 27, 61, 262, 318, 22, 183, 117, 151, 406, 210, 88, 191, 136, 467, 237, 210, 142, 39, 153, 457, 201, 218, 462, 198, 431, 15, 162, 192, 382, 260],
  [469, 484, 319, 128, 386, 19, 316, 366, 1]]

def natCurA4 : List ℕ := List.flatten [
  [333, 253, 438, 287, 75, 100, 279, 77, 465, 248, 218, 234, 433, 188, 293, 129, 124, 437, 161, 317, 449, 214, 471, 375, 147, 484, 348, 345, 108, 160, 223, 445],
  [170, 278, 383, 459, 421, 401, 210, 464, 145, 457, 253, 343, 365, 424, 20, 328, 401, 279, 457, 262, 347, 85, 258, 362, 104, 168, 352, 46, 193, 473, 208, 253],
  [148, 106, 259, 31, 286, 161, 423, 436, 209, 373, 359, 465, 48, 185, 371, 270, 286, 472, 382, 10, 152, 114, 306, 84, 199, 14, 456, 229, 272, 351, 393, 405],
  [53, 281, 275, 194, 136, 431, 10, 1, 134, 393, 89, 393, 240, 198, 1, 290, 128, 6, 230, 299, 384, 306, 268, 20, 352, 30, 87, 378, 158, 393, 9, 152],
  [453, 38, 240, 294, 380, 251, 289, 167, 98, 309, 421, 274, 125, 132, 423, 252, 138, 486, 64, 127, 279, 109, 22, 459, 408, 429, 261, 155, 112, 73, 438, 127],
  [467, 255, 324, 294, 220, 145, 314, 415, 58, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA4 : HankelFastNat487.run (mask 3) 40 129 natPrevA3 natCurA3 362 =
    some (natPrevA4, natCurA4, 216) := by decide +kernel

def natPrevA5 : List ℕ := List.flatten [
  [364, 211, 202, 358, 192, 440, 23, 335, 165, 227, 32, 320, 58, 224, 115, 306, 101, 215, 326, 14, 336, 400, 55, 389, 79, 447, 403, 444, 272, 399, 90, 78],
  [123, 353, 264, 246, 241, 206, 247, 210, 52, 11, 255, 392, 279, 101, 22, 287, 301, 45, 195, 362, 387, 291, 380, 104, 12, 460, 236, 243, 21, 410, 263, 370],
  [368, 409, 188, 76, 228, 367, 296, 251, 46, 134, 125, 160, 478, 380, 159, 370, 68, 387, 389, 63, 105, 35, 262, 314, 333, 251, 147, 143, 108, 284, 174, 412],
  [351, 99, 211, 202, 407, 72, 372, 414, 256, 434, 108, 479, 193, 50, 142, 267, 54, 269, 108, 79, 182, 458, 25, 107, 172, 312, 45, 44, 15, 44, 346, 179],
  [319, 137, 226, 318, 479, 141, 111, 78, 216, 425, 58, 201, 57, 56, 36, 125, 217, 13, 199, 99, 277, 378, 98, 384, 197, 181, 342, 74, 35, 275, 87, 192],
  [243, 447, 448, 288, 354, 145, 391, 114, 197, 146, 433, 394, 401, 480, 46, 66, 289, 288, 126, 54, 174, 403, 229, 267, 81, 54, 38, 430, 15, 369, 198, 432],
  [53, 246, 117, 275, 328, 48, 346, 91, 340, 470, 338, 263, 121, 67, 382, 69, 1]]

def natCurA5 : List ℕ := List.flatten [
  [385, 252, 44, 132, 58, 59, 348, 84, 99, 420, 473, 450, 45, 123, 37, 137, 3, 344, 288, 430, 267, 109, 351, 339, 372, 22, 118, 110, 362, 320, 400, 4],
  [140, 91, 478, 17, 251, 170, 260, 465, 191, 400, 164, 179, 335, 37, 127, 124, 435, 467, 297, 350, 109, 159, 131, 249, 468, 267, 390, 111, 176, 439, 323, 248],
  [45, 279, 49, 426, 209, 30, 358, 139, 467, 252, 461, 94, 433, 306, 342, 82, 473, 289, 96, 403, 288, 111, 116, 252, 430, 11, 449, 114, 358, 16, 80, 221],
  [477, 208, 414, 10, 470, 53, 391, 433, 41, 470, 436, 372, 149, 141, 60, 413, 91, 460, 74, 40, 360, 213, 1, 68, 312, 46, 394, 267, 264, 47, 246, 383],
  [272, 270, 242, 202, 12, 448, 257, 477, 387, 247, 36, 3, 301, 285, 183, 366, 169, 254, 303, 86, 477, 420, 484, 465, 356, 147, 104, 348, 240, 162, 235, 208],
  [338, 122, 459, 340, 137, 133, 359, 400, 318, 136, 225, 49, 123, 465, 412, 350, 418, 265, 453, 248, 147, 145, 302, 231, 442, 226, 114, 340, 300, 467, 148, 21],
  [356, 76, 363, 400, 98, 325, 458, 447, 152, 92, 474, 205, 4, 272, 301, 72, 459, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA5 : HankelFastNat487.run (mask 3) 40 169 natPrevA4 natCurA4 216 =
    some (natPrevA5, natCurA5, 108) := by decide +kernel

def natPrevA6 : List ℕ := List.flatten [
  [10, 191, 30, 394, 332, 226, 257, 419, 182, 272, 303, 201, 45, 380, 108, 361, 318, 179, 22, 353, 371, 328, 475, 116, 245, 393, 6, 144, 276, 109, 96, 481],
  [171, 252, 10, 308, 386, 182, 443, 166, 103, 211, 413, 59, 247, 260, 49, 327, 153, 282, 196, 312, 486, 323, 328, 360, 285, 273, 350, 19, 242, 406, 281, 151],
  [361, 241, 251, 414, 234, 100, 91, 201, 323, 114, 91, 400, 469, 1, 43, 295, 104, 430, 297, 119, 462, 56, 139, 419, 84, 187, 245, 77, 347, 113, 280, 137],
  [191, 188, 347, 101, 396, 71, 404, 137, 482, 121, 453, 357, 11, 356, 130, 217, 352, 131, 93, 455, 45, 170, 21, 75, 174, 374, 359, 171, 462, 427, 430, 235],
  [370, 339, 279, 409, 425, 355, 44, 177, 283, 484, 354, 78, 149, 227, 69, 173, 367, 316, 233, 187, 113, 421, 423, 437, 167, 64, 244, 149, 427, 442, 58, 128],
  [0, 454, 153, 404, 236, 39, 105, 417, 335, 323, 181, 244, 204, 43, 306, 443, 337, 262, 71, 374, 405, 261, 124, 122, 421, 190, 28, 97, 465, 380, 25, 15],
  [229, 129, 96, 1, 206, 342, 76, 168, 58, 271, 419, 125, 258, 442, 177, 22, 249, 275, 428, 232, 312, 20, 324, 4, 216, 75, 433, 462, 411, 322, 91, 474],
  [417, 387, 253, 67, 471, 373, 143, 188, 86, 161, 70, 263, 7, 189, 474, 169, 441, 34, 476, 1]]

def natCurA6 : List ℕ := List.flatten [
  [47, 19, 228, 446, 483, 89, 47, 61, 316, 303, 289, 371, 305, 341, 227, 104, 113, 160, 282, 462, 379, 59, 389, 128, 239, 255, 389, 453, 404, 200, 4, 442],
  [315, 476, 410, 87, 95, 482, 8, 156, 29, 172, 15, 203, 267, 346, 192, 304, 328, 462, 135, 343, 375, 160, 407, 258, 153, 258, 91, 9, 160, 474, 399, 335],
  [121, 245, 17, 153, 217, 233, 117, 438, 163, 45, 63, 75, 127, 367, 467, 148, 429, 198, 462, 317, 237, 383, 216, 300, 477, 458, 67, 390, 2, 358, 242, 168],
  [400, 203, 374, 238, 33, 329, 268, 314, 365, 89, 459, 27, 393, 164, 143, 344, 198, 196, 327, 430, 210, 207, 91, 206, 254, 363, 429, 471, 358, 182, 393, 16],
  [0, 255, 5, 150, 386, 437, 308, 243, 79, 368, 232, 66, 147, 277, 115, 345, 35, 211, 5, 432, 84, 484, 286, 294, 480, 271, 272, 7, 214, 410, 165, 297],
  [384, 442, 384, 162, 43, 229, 462, 380, 2, 65, 409, 19, 22, 466, 443, 378, 297, 350, 93, 197, 115, 136, 208, 421, 403, 65, 181, 332, 316, 413, 159, 411],
  [125, 64, 138, 440, 2, 0, 230, 209, 38, 214, 52, 53, 83, 311, 269, 326, 268, 460, 146, 29, 193, 19, 466, 183, 199, 366, 150, 318, 113, 156, 422, 460],
  [445, 294, 364, 245, 234, 412, 150, 150, 219, 203, 392, 147, 230, 205, 130, 180, 479, 210, 319, 360, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA6 : HankelFastNat487.run (mask 3) 35 209 natPrevA5 natCurA5 108 =
    some (natPrevA6, natCurA6, 179) := by decide +kernel

def natPrevA7 : List ℕ := List.flatten [
  [180, 318, 74, 422, 157, 72, 58, 426, 33, 408, 65, 178, 344, 327, 380, 144, 91, 446, 424, 9, 23, 151, 245, 138, 481, 43, 303, 450, 361, 39, 107, 220],
  [128, 214, 114, 189, 337, 127, 193, 276, 338, 67, 410, 341, 262, 259, 87, 425, 331, 428, 233, 392, 236, 139, 101, 65, 461, 238, 317, 231, 16, 309, 108, 265],
  [83, 43, 35, 456, 423, 479, 250, 276, 315, 81, 279, 33, 258, 295, 412, 292, 327, 314, 404, 228, 216, 35, 316, 300, 15, 82, 443, 32, 383, 313, 241, 8],
  [388, 224, 277, 359, 355, 389, 54, 48, 254, 415, 426, 297, 386, 153, 170, 318, 248, 362, 447, 49, 127, 211, 321, 477, 358, 324, 78, 399, 390, 227, 6, 352],
  [95, 472, 329, 486, 471, 481, 447, 317, 321, 109, 371, 417, 427, 346, 127, 342, 45, 441, 279, 469, 188, 163, 30, 114, 342, 477, 33, 207, 87, 200, 314, 130],
  [207, 120, 233, 237, 169, 414, 129, 305, 306, 426, 317, 9, 7, 284, 136, 426, 422, 239, 175, 193, 224, 306, 66, 107, 156, 435, 479, 22, 310, 132, 38, 305],
  [351, 350, 477, 127, 280, 441, 158, 227, 293, 481, 122, 161, 145, 173, 420, 10, 406, 285, 180, 32, 279, 437, 85, 66, 47, 5, 307, 202, 361, 319, 226, 69],
  [98, 72, 475, 446, 433, 101, 56, 277, 282, 353, 90, 331, 23, 364, 470, 98, 192, 316, 140, 298, 192, 285, 260, 331, 8, 356, 357, 340, 114, 441, 116, 356],
  [229, 146, 304, 439, 394, 383, 16, 210, 450, 415, 141, 431, 354, 477, 245, 15, 153, 1]]

def natCurA7 : List ℕ := List.flatten [
  [456, 406, 405, 228, 174, 58, 241, 246, 144, 187, 51, 60, 161, 453, 173, 13, 393, 44, 55, 393, 207, 110, 418, 264, 414, 51, 169, 220, 183, 231, 158, 178],
  [101, 425, 123, 267, 190, 410, 306, 348, 371, 209, 452, 351, 377, 93, 377, 26, 199, 142, 127, 134, 304, 207, 182, 152, 412, 455, 292, 308, 316, 100, 249, 19],
  [304, 44, 41, 266, 389, 377, 73, 104, 287, 400, 429, 314, 390, 4, 308, 81, 60, 264, 271, 458, 207, 415, 291, 309, 300, 303, 424, 355, 22, 446, 102, 247],
  [454, 73, 94, 364, 380, 268, 119, 18, 177, 330, 201, 166, 233, 444, 237, 157, 206, 425, 478, 276, 34, 113, 85, 307, 240, 129, 231, 303, 220, 325, 313, 233],
  [391, 329, 195, 237, 102, 4, 370, 452, 92, 213, 70, 4, 427, 443, 196, 20, 159, 8, 88, 410, 182, 247, 61, 386, 323, 450, 310, 142, 357, 300, 223, 258],
  [54, 186, 486, 337, 117, 187, 345, 8, 330, 16, 67, 432, 97, 454, 224, 376, 120, 415, 415, 25, 125, 233, 480, 396, 297, 54, 121, 19, 475, 29, 440, 215],
  [396, 253, 33, 0, 246, 118, 412, 414, 269, 267, 178, 465, 63, 434, 225, 119, 188, 167, 275, 486, 61, 233, 88, 451, 242, 338, 368, 247, 478, 423, 247, 29],
  [396, 278, 147, 190, 283, 433, 340, 413, 103, 245, 202, 71, 285, 57, 186, 161, 329, 98, 252, 440, 443, 164, 59, 142, 303, 36, 236, 256, 346, 228, 234, 384],
  [355, 173, 160, 83, 215, 56, 415, 474, 82, 220, 102, 46, 260, 464, 155, 132, 1, 130, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA7 : HankelFastNat487.run (mask 3) 30 244 natPrevA6 natCurA6 179 =
    some (natPrevA7, natCurA7, 433) := by decide +kernel

def natPrevA8 : List ℕ := List.flatten [
  [24, 351, 8, 463, 63, 28, 478, 256, 434, 364, 445, 167, 215, 211, 189, 263, 270, 320, 287, 142, 372, 280, 346, 122, 151, 354, 45, 484, 471, 288, 279, 205],
  [77, 3, 320, 32, 348, 277, 466, 34, 297, 233, 435, 460, 269, 188, 15, 297, 428, 427, 255, 280, 185, 482, 378, 378, 74, 56, 174, 409, 49, 244, 202, 4],
  [378, 24, 396, 291, 115, 179, 371, 425, 440, 10, 448, 357, 93, 216, 131, 438, 457, 90, 329, 82, 273, 191, 297, 468, 37, 410, 68, 371, 352, 224, 240, 354],
  [309, 354, 338, 172, 128, 484, 229, 373, 48, 352, 485, 242, 288, 284, 66, 385, 230, 250, 322, 204, 48, 243, 157, 407, 60, 362, 471, 220, 159, 245, 448, 353],
  [410, 121, 396, 148, 466, 152, 223, 442, 405, 320, 188, 197, 163, 353, 426, 366, 330, 376, 451, 477, 328, 416, 222, 71, 340, 392, 94, 386, 425, 414, 46, 239],
  [406, 304, 94, 44, 142, 4, 249, 125, 10, 65, 319, 173, 123, 23, 376, 90, 465, 436, 481, 156, 414, 322, 25, 151, 144, 255, 309, 164, 215, 387, 119, 123],
  [183, 352, 477, 49, 405, 398, 397, 303, 222, 465, 41, 363, 161, 304, 434, 104, 31, 272, 56, 80, 373, 460, 300, 379, 65, 185, 484, 82, 310, 341, 99, 477],
  [438, 35, 297, 12, 336, 451, 311, 233, 114, 45, 463, 427, 468, 342, 162, 199, 269, 386, 72, 459, 99, 82, 469, 212, 440, 318, 334, 0, 276, 103, 224, 171],
  [417, 96, 428, 57, 135, 327, 144, 174, 66, 339, 223, 81, 90, 32, 173, 447, 428, 132, 222, 374, 236, 223, 329, 307, 424, 465, 410, 235, 445, 481, 209, 163],
  [224, 17, 430, 238, 197, 65, 173, 461, 424, 70, 420, 378, 1]]

def natCurA8 : List ℕ := List.flatten [
  [438, 258, 239, 301, 314, 150, 55, 258, 137, 405, 122, 372, 109, 199, 236, 32, 349, 59, 141, 196, 118, 313, 93, 9, 57, 57, 335, 284, 335, 231, 137, 353],
  [241, 277, 362, 66, 303, 31, 311, 472, 57, 468, 24, 184, 92, 412, 96, 354, 276, 447, 132, 472, 226, 361, 406, 307, 383, 102, 107, 318, 482, 297, 12, 272],
  [300, 187, 466, 300, 141, 384, 130, 8, 210, 312, 40, 85, 465, 229, 277, 102, 339, 166, 447, 130, 289, 305, 33, 115, 267, 130, 59, 95, 81, 187, 418, 451],
  [50, 314, 363, 461, 363, 26, 377, 477, 379, 79, 98, 99, 139, 73, 325, 0, 484, 428, 11, 234, 182, 248, 442, 271, 298, 166, 192, 74, 272, 477, 66, 223],
  [116, 192, 174, 152, 324, 431, 340, 115, 290, 367, 467, 277, 412, 168, 200, 243, 198, 165, 224, 8, 196, 214, 330, 256, 223, 417, 472, 220, 372, 346, 450, 354],
  [267, 337, 399, 271, 301, 348, 383, 482, 252, 313, 105, 46, 338, 174, 262, 59, 297, 112, 61, 52, 46, 433, 128, 457, 11, 45, 351, 188, 283, 431, 467, 257],
  [399, 213, 107, 131, 177, 175, 355, 294, 431, 83, 154, 224, 311, 242, 471, 102, 322, 59, 130, 114, 62, 274, 157, 430, 210, 37, 135, 288, 183, 326, 121, 132],
  [439, 47, 129, 370, 102, 124, 299, 284, 86, 167, 397, 4, 4, 297, 202, 282, 457, 382, 31, 454, 104, 334, 335, 291, 406, 84, 189, 445, 473, 255, 289, 35],
  [166, 244, 371, 329, 313, 165, 140, 6, 448, 10, 135, 342, 97, 4, 359, 155, 135, 21, 451, 338, 210, 209, 60, 7, 169, 39, 323, 179, 377, 263, 303, 381],
  [85, 156, 374, 402, 438, 10, 225, 355, 159, 360, 61, 253, 363, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA8 : HankelFastNat487.run (mask 3) 27 274 natPrevA7 natCurA7 433 =
    some (natPrevA8, natCurA8, 63) := by decide +kernel

def natPrevA9 : List ℕ := List.flatten [
  [239, 101, 333, 377, 94, 111, 157, 484, 69, 374, 426, 322, 41, 189, 389, 439, 425, 306, 204, 259, 168, 399, 154, 447, 155, 425, 174, 176, 250, 311, 176, 262],
  [304, 267, 340, 1, 260, 379, 250, 362, 346, 57, 318, 456, 249, 261, 440, 78, 477, 472, 457, 124, 149, 139, 456, 30, 329, 97, 422, 157, 169, 241, 47, 372],
  [159, 210, 43, 405, 114, 69, 409, 327, 335, 243, 234, 31, 105, 333, 83, 458, 457, 97, 324, 341, 173, 326, 223, 181, 378, 407, 480, 189, 483, 404, 411, 398],
  [453, 417, 263, 387, 143, 185, 333, 217, 333, 6, 82, 440, 155, 368, 330, 340, 70, 59, 431, 455, 437, 392, 61, 315, 193, 308, 461, 278, 413, 278, 345, 244],
  [232, 5, 396, 483, 484, 316, 286, 274, 414, 202, 362, 235, 152, 472, 70, 466, 335, 457, 161, 22, 269, 269, 444, 437, 25, 381, 16, 15, 164, 323, 172, 206],
  [16, 192, 399, 110, 268, 254, 68, 133, 193, 256, 32, 254, 444, 408, 83, 201, 309, 66, 180, 229, 7, 362, 88, 341, 212, 62, 125, 206, 486, 61, 83, 73],
  [90, 20, 432, 258, 160, 11, 308, 394, 156, 152, 68, 412, 360, 37, 347, 34, 115, 335, 424, 429, 371, 35, 316, 26, 370, 457, 449, 113, 142, 417, 323, 436],
  [252, 45, 454, 175, 294, 305, 36, 254, 242, 240, 128, 169, 252, 143, 315, 38, 354, 470, 87, 334, 48, 90, 332, 464, 169, 457, 63, 224, 71, 448, 333, 54],
  [115, 475, 338, 71, 410, 325, 203, 274, 369, 317, 100, 274, 1, 476, 43, 448, 187, 215, 103, 409, 186, 309, 245, 135, 221, 158, 486, 473, 460, 191, 100, 412],
  [397, 428, 247, 342, 230, 324, 217, 277, 120, 156, 478, 328, 259, 330, 76, 443, 47, 259, 147, 216, 290, 224, 106, 211, 276, 451, 191, 458, 61, 437, 123, 412],
  [473, 55, 99, 460, 1]]

def natCurA9 : List ℕ := List.flatten [
  [393, 17, 93, 92, 405, 235, 165, 431, 356, 109, 152, 112, 470, 277, 468, 203, 349, 149, 474, 96, 360, 150, 32, 266, 214, 258, 375, 283, 123, 136, 170, 393],
  [394, 393, 375, 299, 245, 426, 451, 298, 175, 355, 249, 291, 160, 33, 231, 193, 109, 264, 412, 343, 252, 281, 375, 233, 415, 310, 163, 196, 441, 318, 398, 146],
  [434, 127, 5, 365, 25, 463, 217, 1, 334, 103, 383, 276, 84, 292, 225, 303, 239, 486, 94, 433, 145, 231, 350, 439, 143, 220, 49, 50, 16, 14, 350, 485],
  [239, 438, 94, 182, 36, 448, 208, 401, 217, 1, 431, 77, 106, 273, 239, 295, 167, 273, 59, 191, 433, 34, 175, 295, 97, 247, 194, 212, 266, 382, 318, 325],
  [178, 300, 408, 169, 24, 396, 259, 249, 211, 207, 152, 164, 439, 276, 326, 271, 183, 415, 7, 73, 2, 233, 142, 96, 445, 139, 366, 284, 222, 6, 261, 342],
  [34, 166, 420, 53, 9, 412, 230, 324, 425, 199, 143, 83, 151, 272, 175, 349, 265, 409, 244, 70, 50, 405, 220, 372, 46, 477, 356, 130, 9, 398, 103, 37],
  [294, 175, 184, 303, 478, 138, 192, 200, 296, 9, 155, 191, 147, 329, 256, 457, 373, 83, 450, 218, 134, 403, 82, 473, 195, 97, 354, 149, 323, 47, 135, 14],
  [412, 235, 450, 98, 123, 198, 479, 192, 431, 183, 6, 40, 248, 339, 84, 349, 370, 368, 476, 468, 214, 81, 143, 357, 106, 364, 5, 193, 223, 205, 412, 190],
  [276, 408, 394, 279, 281, 373, 359, 430, 424, 368, 194, 123, 65, 91, 296, 485, 466, 287, 129, 42, 95, 272, 454, 57, 461, 142, 250, 32, 139, 335, 425, 299],
  [290, 439, 33, 320, 375, 256, 194, 103, 380, 140, 357, 153, 361, 57, 162, 289, 56, 246, 459, 6, 397, 476, 56, 215, 180, 334, 405, 439, 100, 189, 332, 305],
  [78, 483, 20, 309, 263, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA9 : HankelFastNat487.run (mask 3) 24 301 natPrevA8 natCurA8 63 =
    some (natPrevA9, natCurA9, 181) := by decide +kernel

def natPrevA10 : List ℕ := List.flatten [
  [366, 364, 211, 334, 214, 28, 243, 59, 82, 428, 49, 251, 46, 317, 312, 119, 166, 250, 254, 163, 199, 25, 28, 237, 248, 148, 417, 108, 45, 152, 237, 90],
  [213, 480, 368, 379, 3, 346, 325, 73, 181, 77, 285, 335, 82, 164, 84, 365, 479, 33, 135, 350, 226, 176, 135, 133, 249, 217, 241, 293, 424, 20, 103, 288],
  [216, 91, 69, 184, 73, 21, 161, 422, 55, 134, 226, 128, 245, 268, 99, 138, 70, 114, 322, 401, 332, 153, 106, 395, 42, 392, 198, 408, 131, 310, 422, 82],
  [119, 306, 293, 117, 37, 387, 407, 464, 44, 109, 241, 196, 170, 288, 432, 68, 51, 14, 68, 239, 261, 70, 320, 277, 35, 400, 346, 449, 346, 349, 357, 455],
  [287, 284, 51, 43, 49, 247, 365, 169, 432, 82, 466, 92, 471, 156, 17, 459, 331, 329, 115, 367, 207, 338, 310, 171, 255, 286, 399, 417, 58, 88, 155, 22],
  [51, 252, 236, 57, 263, 95, 345, 425, 15, 133, 196, 318, 165, 465, 280, 64, 106, 20, 276, 213, 61, 408, 172, 356, 36, 165, 96, 150, 142, 109, 106, 201],
  [46, 291, 3, 143, 434, 139, 9, 242, 235, 474, 401, 397, 274, 393, 405, 353, 110, 246, 262, 327, 31, 389, 436, 474, 340, 350, 245, 388, 242, 20, 334, 209],
  [84, 412, 482, 83, 294, 301, 477, 389, 183, 301, 105, 355, 112, 153, 156, 11, 125, 74, 191, 238, 257, 215, 44, 118, 267, 447, 480, 58, 329, 153, 75, 111],
  [253, 153, 167, 90, 29, 154, 390, 410, 196, 353, 36, 460, 140, 416, 485, 29, 467, 307, 122, 201, 244, 92, 309, 135, 441, 261, 28, 158, 124, 243, 335, 231],
  [174, 83, 167, 452, 228, 14, 147, 108, 71, 279, 367, 121, 358, 67, 277, 125, 446, 225, 361, 24, 87, 290, 115, 158, 102, 347, 211, 209, 62, 253, 164, 32],
  [241, 320, 302, 264, 245, 482, 126, 314, 453, 108, 450, 231, 420, 159, 287, 270, 112, 184, 200, 150, 214, 479, 303, 425, 326, 445, 441, 1]]

def natCurA10 : List ℕ := List.flatten [
  [320, 246, 287, 121, 453, 191, 303, 280, 364, 40, 421, 255, 442, 396, 72, 269, 255, 433, 240, 92, 311, 100, 146, 252, 224, 80, 350, 465, 431, 224, 205, 370],
  [329, 13, 81, 187, 22, 337, 304, 355, 37, 153, 7, 92, 116, 428, 462, 431, 123, 403, 160, 334, 53, 260, 262, 90, 452, 372, 290, 361, 23, 413, 354, 341],
  [210, 216, 254, 427, 2, 162, 378, 86, 340, 179, 179, 155, 205, 455, 367, 258, 158, 173, 106, 117, 406, 11, 247, 468, 134, 5, 387, 357, 172, 79, 401, 328],
  [308, 346, 284, 404, 166, 375, 19, 172, 82, 88, 151, 239, 481, 377, 198, 226, 445, 101, 428, 287, 16, 394, 97, 1, 135, 263, 383, 220, 295, 192, 94, 68],
  [155, 486, 465, 150, 359, 418, 292, 4, 47, 349, 118, 258, 369, 327, 358, 192, 260, 230, 428, 164, 482, 227, 162, 274, 57, 438, 272, 464, 45, 166, 136, 69],
  [53, 428, 483, 86, 18, 286, 174, 250, 411, 456, 313, 85, 184, 22, 325, 66, 475, 449, 54, 200, 52, 359, 148, 68, 200, 360, 123, 403, 396, 393, 439, 5],
  [438, 81, 206, 214, 176, 103, 175, 179, 93, 297, 245, 314, 144, 182, 86, 21, 275, 199, 419, 139, 424, 306, 467, 420, 241, 368, 126, 382, 387, 61, 450, 392],
  [460, 207, 165, 352, 106, 479, 139, 41, 336, 145, 417, 403, 437, 376, 207, 217, 440, 396, 454, 306, 350, 84, 99, 442, 6, 176, 358, 408, 152, 173, 112, 459],
  [374, 232, 207, 398, 204, 73, 1, 316, 238, 210, 191, 138, 248, 288, 338, 87, 464, 388, 275, 120, 453, 8, 457, 89, 418, 460, 359, 390, 139, 118, 197, 373],
  [448, 175, 424, 254, 113, 272, 248, 150, 23, 7, 247, 179, 304, 383, 425, 239, 254, 156, 282, 34, 84, 414, 440, 10, 224, 324, 199, 462, 232, 457, 71, 186],
  [276, 107, 257, 369, 266, 188, 320, 4, 414, 148, 473, 459, 71, 439, 293, 461, 171, 147, 218, 369, 206, 259, 156, 318, 241, 373, 134, 246, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA10 : HankelFastNat487.run (mask 3) 23 325 natPrevA9 natCurA9 181 =
    some (natPrevA10, natCurA10, 20) := by decide +kernel

def natPrevA11 : List ℕ := List.flatten [
  [91, 306, 374, 478, 171, 395, 224, 461, 279, 190, 135, 30, 205, 105, 80, 231, 118, 354, 369, 107, 132, 96, 255, 258, 266, 362, 297, 326, 228, 54, 347, 55],
  [257, 257, 479, 218, 145, 433, 322, 414, 127, 175, 231, 260, 410, 419, 457, 357, 250, 447, 404, 383, 356, 195, 311, 37, 174, 98, 71, 347, 280, 414, 99, 387],
  [475, 150, 269, 458, 303, 469, 117, 356, 146, 461, 410, 387, 107, 87, 263, 40, 315, 80, 114, 277, 185, 139, 112, 279, 408, 185, 329, 462, 432, 445, 71, 419],
  [27, 461, 368, 239, 89, 164, 297, 364, 270, 325, 406, 203, 324, 184, 276, 218, 54, 484, 209, 50, 426, 13, 81, 446, 67, 409, 61, 456, 25, 272, 425, 68],
  [239, 363, 480, 208, 39, 472, 134, 331, 221, 439, 327, 396, 302, 455, 229, 186, 196, 261, 221, 348, 266, 268, 217, 33, 231, 147, 454, 230, 167, 215, 446, 242],
  [185, 380, 5, 75, 17, 482, 345, 201, 58, 160, 284, 1, 289, 43, 357, 76, 149, 225, 163, 471, 49, 165, 415, 305, 9, 324, 294, 460, 348, 63, 52, 150],
  [107, 133, 412, 466, 104, 455, 69, 41, 274, 40, 96, 316, 453, 372, 99, 430, 295, 287, 113, 132, 32, 424, 201, 255, 233, 387, 358, 416, 40, 23, 199, 222],
  [365, 221, 369, 449, 37, 140, 417, 298, 64, 13, 299, 163, 198, 420, 440, 321, 321, 132, 325, 81, 476, 97, 332, 484, 359, 353, 117, 365, 345, 62, 122, 276],
  [89, 280, 326, 202, 168, 433, 188, 343, 187, 445, 74, 165, 342, 117, 64, 226, 204, 278, 459, 479, 357, 429, 49, 484, 445, 30, 133, 15, 200, 151, 78, 354],
  [197, 419, 32, 64, 41, 222, 107, 385, 479, 210, 187, 397, 22, 401, 268, 50, 265, 226, 347, 13, 248, 36, 413, 117, 368, 26, 46, 472, 191, 349, 92, 325],
  [340, 206, 287, 46, 302, 305, 185, 359, 232, 20, 392, 352, 194, 474, 80, 312, 403, 283, 273, 201, 77, 248, 223, 257, 458, 182, 235, 415, 456, 393, 113, 229],
  [212, 401, 91, 412, 233, 162, 398, 23, 261, 187, 72, 306, 309, 398, 429, 329, 1]]

def natCurA11 : List ℕ := List.flatten [
  [1, 123, 179, 409, 208, 45, 93, 196, 155, 346, 375, 398, 34, 339, 304, 238, 373, 222, 55, 186, 296, 485, 113, 57, 452, 25, 283, 73, 408, 142, 335, 247],
  [452, 296, 206, 337, 69, 34, 309, 2, 313, 475, 286, 213, 62, 167, 125, 393, 44, 265, 11, 76, 200, 452, 334, 185, 128, 133, 322, 374, 249, 1, 188, 155],
  [194, 342, 281, 135, 375, 444, 267, 94, 213, 106, 364, 310, 391, 485, 298, 114, 227, 254, 424, 269, 261, 474, 414, 265, 331, 44, 291, 97, 64, 317, 483, 120],
  [385, 139, 119, 14, 315, 58, 161, 332, 240, 251, 164, 347, 422, 360, 157, 423, 109, 19, 44, 232, 431, 359, 132, 31, 483, 436, 47, 214, 425, 82, 124, 60],
  [335, 93, 417, 327, 47, 100, 428, 196, 441, 459, 138, 141, 155, 61, 161, 317, 181, 152, 456, 393, 400, 142, 224, 370, 445, 262, 286, 343, 149, 0, 473, 241],
  [293, 128, 136, 308, 330, 164, 356, 342, 279, 328, 355, 2, 350, 269, 28, 426, 416, 457, 109, 155, 401, 193, 340, 173, 295, 13, 173, 409, 22, 168, 465, 268],
  [393, 6, 336, 24, 101, 33, 360, 156, 308, 126, 377, 420, 459, 222, 144, 350, 128, 37, 412, 472, 326, 141, 440, 165, 201, 269, 157, 300, 472, 249, 308, 233],
  [318, 151, 451, 270, 433, 152, 32, 250, 356, 59, 442, 82, 37, 337, 139, 254, 257, 102, 120, 427, 86, 313, 36, 451, 6, 444, 425, 307, 408, 350, 407, 467],
  [137, 400, 478, 16, 294, 91, 155, 446, 126, 408, 152, 135, 332, 137, 39, 149, 276, 445, 406, 61, 92, 130, 343, 313, 269, 221, 380, 181, 34, 169, 137, 409],
  [393, 396, 342, 147, 432, 121, 358, 327, 193, 99, 351, 216, 179, 35, 314, 413, 414, 433, 376, 58, 223, 430, 154, 346, 124, 241, 238, 369, 232, 234, 173, 454],
  [350, 91, 157, 456, 223, 252, 265, 3, 344, 94, 369, 189, 444, 206, 409, 462, 73, 418, 174, 442, 201, 468, 140, 190, 378, 470, 244, 27, 71, 227, 224, 52],
  [245, 406, 75, 373, 86, 105, 106, 396, 269, 137, 229, 370, 49, 69, 179, 294, 155, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA11 : HankelFastNat487.run (mask 3) 21 348 natPrevA10 natCurA10 20 =
    some (natPrevA11, natCurA11, 209) := by decide +kernel

def natPrevA12 : List ℕ := List.flatten [
  [429, 63, 457, 278, 297, 79, 306, 60, 310, 184, 242, 90, 166, 344, 454, 349, 145, 133, 447, 486, 88, 481, 217, 164, 218, 448, 156, 103, 207, 486, 371, 369],
  [171, 26, 399, 379, 427, 246, 140, 196, 86, 197, 434, 448, 317, 127, 78, 52, 411, 281, 257, 237, 383, 123, 157, 248, 399, 3, 443, 195, 176, 382, 454, 316],
  [471, 414, 8, 184, 356, 308, 125, 51, 46, 69, 435, 20, 397, 429, 475, 26, 131, 167, 79, 400, 252, 343, 451, 180, 361, 406, 392, 118, 313, 360, 33, 252],
  [337, 441, 192, 444, 165, 470, 101, 155, 171, 69, 357, 241, 387, 432, 179, 456, 117, 405, 152, 357, 443, 171, 429, 290, 32, 240, 86, 10, 153, 317, 185, 272],
  [400, 156, 30, 317, 340, 126, 456, 35, 166, 465, 225, 18, 384, 77, 385, 14, 289, 247, 39, 363, 56, 8, 458, 133, 391, 218, 374, 376, 39, 239, 49, 155],
  [45, 237, 418, 484, 271, 83, 448, 446, 234, 407, 322, 420, 195, 69, 170, 480, 129, 265, 80, 271, 462, 43, 154, 42, 356, 83, 21, 329, 370, 64, 325, 173],
  [117, 375, 114, 423, 53, 349, 429, 269, 32, 153, 371, 244, 449, 393, 5, 100, 386, 426, 286, 385, 149, 240, 71, 2, 98, 29, 376, 179, 295, 201, 196, 449],
  [70, 77, 41, 369, 431, 250, 309, 237, 443, 120, 461, 17, 62, 65, 7, 187, 75, 102, 94, 214, 242, 266, 448, 303, 179, 31, 8, 252, 296, 404, 202, 198],
  [199, 435, 365, 393, 452, 136, 199, 37, 403, 157, 406, 305, 116, 206, 135, 237, 133, 23, 245, 152, 276, 52, 413, 175, 312, 474, 285, 54, 384, 31, 437, 392],
  [423, 452, 111, 75, 136, 303, 163, 461, 312, 383, 91, 76, 308, 394, 317, 11, 209, 445, 294, 186, 128, 117, 179, 172, 252, 179, 221, 465, 237, 183, 206, 175],
  [424, 190, 158, 179, 245, 44, 190, 223, 402, 40, 405, 208, 123, 390, 370, 416, 452, 50, 297, 319, 72, 479, 221, 97, 253, 274, 31, 482, 352, 362, 436, 254],
  [292, 430, 62, 18, 155, 304, 427, 134, 1, 478, 367, 216, 432, 37, 52, 448, 5, 384, 442, 396, 136, 459, 471, 22, 316, 210, 412, 311, 427, 40, 411, 468],
  [228, 133, 177, 157, 1]]

def natCurA12 : List ℕ := List.flatten [
  [387, 333, 91, 335, 31, 186, 233, 315, 408, 180, 98, 331, 344, 27, 163, 228, 303, 60, 339, 480, 43, 350, 357, 19, 258, 294, 472, 421, 405, 390, 1, 118],
  [7, 142, 481, 409, 184, 397, 281, 166, 324, 350, 339, 132, 177, 157, 259, 66, 422, 51, 470, 83, 323, 225, 49, 267, 56, 363, 376, 70, 298, 475, 415, 394],
  [58, 424, 49, 95, 117, 470, 240, 351, 337, 222, 342, 210, 308, 313, 260, 45, 154, 11, 14, 251, 425, 116, 112, 24, 474, 367, 197, 74, 179, 106, 140, 44],
  [136, 235, 155, 105, 260, 85, 428, 33, 136, 255, 54, 101, 421, 239, 419, 126, 24, 125, 468, 108, 233, 10, 182, 92, 45, 233, 23, 206, 200, 230, 437, 208],
  [388, 430, 45, 365, 249, 349, 466, 472, 380, 377, 374, 39, 41, 91, 141, 251, 333, 332, 43, 443, 177, 281, 342, 7, 277, 307, 249, 422, 378, 486, 0, 201],
  [237, 435, 452, 203, 134, 279, 245, 194, 428, 423, 271, 60, 391, 459, 204, 4, 239, 448, 310, 391, 108, 195, 297, 340, 473, 395, 224, 278, 4, 299, 19, 102],
  [241, 25, 198, 445, 26, 368, 365, 20, 419, 102, 71, 267, 66, 70, 10, 432, 479, 46, 239, 307, 355, 312, 423, 282, 149, 170, 190, 44, 212, 466, 330, 5],
  [419, 429, 9, 358, 259, 301, 395, 433, 318, 339, 323, 347, 45, 16, 395, 477, 16, 52, 466, 331, 43, 380, 334, 208, 99, 140, 135, 188, 173, 189, 59, 57],
  [71, 1, 293, 372, 100, 365, 309, 5, 467, 372, 23, 206, 433, 69, 291, 443, 139, 394, 465, 120, 158, 292, 197, 29, 441, 151, 51, 436, 115, 414, 47, 332],
  [440, 331, 60, 210, 282, 113, 426, 76, 29, 393, 298, 77, 49, 449, 82, 64, 289, 398, 396, 75, 373, 33, 62, 398, 459, 439, 158, 128, 435, 394, 322, 236],
  [380, 427, 60, 421, 8, 220, 361, 236, 416, 470, 36, 339, 137, 78, 418, 258, 134, 226, 138, 110, 368, 467, 61, 206, 353, 257, 174, 186, 85, 25, 340, 319],
  [401, 448, 79, 27, 44, 360, 132, 470, 367, 140, 306, 285, 227, 151, 161, 226, 330, 406, 166, 346, 477, 320, 228, 306, 329, 121, 358, 99, 377, 216, 423, 53],
  [74, 329, 76, 144, 78, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA12 : HankelFastNat487.run (mask 3) 20 369 natPrevA11 natCurA11 209 =
    some (natPrevA12, natCurA12, 177) := by decide +kernel

def natPrevA13 : List ℕ := List.flatten [
  [66, 231, 88, 387, 472, 201, 141, 155, 95, 87, 361, 294, 232, 135, 392, 323, 364, 214, 42, 8, 289, 125, 427, 314, 263, 272, 20, 60, 312, 115, 166, 275],
  [191, 408, 189, 124, 482, 58, 218, 186, 458, 352, 84, 410, 469, 326, 132, 293, 376, 361, 100, 240, 120, 219, 68, 96, 75, 236, 23, 416, 275, 367, 59, 314],
  [164, 62, 161, 159, 291, 377, 382, 200, 3, 281, 346, 475, 3, 431, 179, 96, 213, 415, 472, 305, 65, 173, 324, 383, 399, 98, 453, 248, 60, 78, 58, 445],
  [204, 115, 195, 477, 130, 175, 312, 131, 451, 97, 279, 184, 367, 111, 63, 125, 9, 71, 458, 184, 356, 174, 408, 244, 271, 229, 191, 143, 187, 165, 1, 248],
  [192, 139, 182, 152, 227, 393, 8, 440, 214, 18, 84, 95, 140, 119, 464, 444, 328, 162, 454, 187, 62, 206, 363, 226, 277, 418, 211, 158, 40, 95, 64, 245],
  [419, 62, 297, 1, 256, 217, 226, 433, 29, 93, 55, 16, 362, 74, 9, 420, 34, 183, 86, 445, 161, 57, 27, 43, 8, 8, 299, 228, 102, 65, 336, 216],
  [158, 338, 144, 74, 444, 136, 289, 481, 446, 195, 439, 74, 324, 352, 41, 209, 434, 336, 424, 427, 449, 138, 278, 220, 174, 225, 155, 20, 19, 298, 372, 14],
  [411, 65, 156, 96, 355, 235, 430, 73, 344, 420, 183, 359, 318, 267, 217, 280, 348, 458, 176, 95, 169, 315, 57, 470, 41, 297, 37, 357, 439, 231, 197, 273],
  [23, 80, 109, 103, 244, 259, 26, 335, 131, 330, 146, 158, 381, 101, 169, 302, 359, 46, 357, 41, 75, 66, 15, 398, 8, 35, 275, 128, 328, 464, 442, 369],
  [227, 3, 201, 117, 325, 426, 117, 228, 25, 342, 224, 232, 238, 371, 333, 0, 176, 146, 39, 254, 12, 329, 199, 70, 372, 478, 388, 278, 188, 95, 218, 58],
  [433, 326, 378, 396, 89, 206, 70, 363, 278, 284, 278, 366, 401, 188, 325, 458, 379, 141, 2, 81, 441, 340, 310, 40, 291, 268, 87, 182, 330, 354, 7, 71],
  [376, 239, 25, 172, 275, 272, 53, 388, 191, 415, 182, 228, 319, 442, 55, 366, 130, 87, 207, 141, 319, 336, 209, 318, 242, 127, 242, 149, 87, 67, 96, 376],
  [171, 214, 360, 99, 124, 439, 299, 350, 170, 436, 300, 106, 375, 120, 134, 336, 469, 239, 295, 302, 398, 167, 398, 1]]

def natCurA13 : List ℕ := List.flatten [
  [420, 152, 329, 231, 165, 262, 176, 277, 55, 60, 16, 330, 130, 234, 190, 352, 336, 97, 429, 209, 54, 45, 96, 94, 14, 219, 150, 398, 267, 430, 240, 234],
  [131, 255, 408, 89, 332, 372, 23, 70, 406, 141, 442, 25, 89, 203, 222, 0, 206, 317, 221, 2, 7, 127, 213, 112, 422, 385, 443, 26, 49, 481, 122, 438],
  [108, 367, 206, 123, 21, 266, 262, 99, 293, 448, 170, 432, 70, 408, 131, 339, 282, 40, 335, 348, 211, 14, 19, 295, 367, 0, 99, 48, 79, 370, 390, 27],
  [368, 334, 311, 476, 2, 380, 182, 259, 155, 134, 128, 27, 473, 226, 98, 467, 7, 329, 373, 232, 207, 327, 133, 76, 166, 245, 381, 148, 468, 156, 357, 294],
  [319, 390, 117, 346, 1, 57, 24, 197, 4, 450, 98, 223, 131, 303, 262, 352, 405, 64, 316, 240, 131, 144, 435, 404, 179, 19, 461, 156, 226, 64, 63, 0],
  [413, 77, 215, 297, 297, 413, 346, 427, 473, 107, 136, 452, 235, 98, 404, 218, 326, 412, 435, 268, 319, 274, 349, 163, 133, 281, 64, 78, 31, 352, 399, 102],
  [466, 243, 290, 252, 414, 217, 240, 439, 89, 265, 388, 145, 52, 374, 168, 437, 29, 173, 167, 319, 322, 468, 374, 477, 235, 376, 230, 160, 5, 150, 334, 195],
  [407, 143, 213, 113, 450, 347, 91, 143, 356, 83, 294, 292, 40, 408, 127, 424, 5, 45, 31, 436, 119, 129, 125, 368, 479, 286, 333, 453, 133, 422, 213, 265],
  [16, 391, 414, 475, 333, 7, 475, 293, 481, 78, 159, 107, 303, 100, 147, 372, 97, 136, 405, 267, 50, 145, 319, 219, 323, 439, 160, 205, 141, 230, 292, 70],
  [18, 339, 45, 136, 463, 415, 127, 207, 384, 115, 338, 192, 146, 220, 16, 232, 332, 340, 464, 415, 210, 378, 159, 354, 97, 10, 255, 392, 0, 471, 457, 55],
  [484, 427, 411, 119, 323, 252, 183, 483, 439, 2, 189, 374, 30, 25, 188, 187, 165, 116, 54, 36, 444, 166, 121, 17, 254, 131, 172, 19, 354, 95, 43, 320],
  [11, 383, 54, 177, 333, 260, 237, 208, 366, 149, 179, 257, 415, 194, 297, 404, 211, 165, 161, 146, 320, 386, 85, 477, 364, 112, 273, 85, 307, 86, 284, 453],
  [133, 286, 401, 103, 6, 240, 424, 216, 130, 284, 392, 431, 107, 283, 332, 313, 308, 74, 421, 198, 389, 341, 239, 178, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA13 : HankelFastNat487.run (mask 3) 19 389 natPrevA12 natCurA12 177 =
    some (natPrevA13, natCurA13, 215) := by decide +kernel

def natPrevA14 : List ℕ := List.flatten [
  [420, 152, 329, 231, 165, 262, 176, 277, 55, 60, 16, 330, 130, 234, 190, 352, 336, 97, 429, 209, 54, 45, 96, 94, 14, 219, 150, 398, 267, 430, 240, 234],
  [131, 255, 408, 89, 332, 372, 23, 70, 406, 141, 442, 25, 89, 203, 222, 0, 206, 317, 221, 2, 7, 127, 213, 112, 422, 385, 443, 26, 49, 481, 122, 438],
  [108, 367, 206, 123, 21, 266, 262, 99, 293, 448, 170, 432, 70, 408, 131, 339, 282, 40, 335, 348, 211, 14, 19, 295, 367, 0, 99, 48, 79, 370, 390, 27],
  [368, 334, 311, 476, 2, 380, 182, 259, 155, 134, 128, 27, 473, 226, 98, 467, 7, 329, 373, 232, 207, 327, 133, 76, 166, 245, 381, 148, 468, 156, 357, 294],
  [319, 390, 117, 346, 1, 57, 24, 197, 4, 450, 98, 223, 131, 303, 262, 352, 405, 64, 316, 240, 131, 144, 435, 404, 179, 19, 461, 156, 226, 64, 63, 0],
  [413, 77, 215, 297, 297, 413, 346, 427, 473, 107, 136, 452, 235, 98, 404, 218, 326, 412, 435, 268, 319, 274, 349, 163, 133, 281, 64, 78, 31, 352, 399, 102],
  [466, 243, 290, 252, 414, 217, 240, 439, 89, 265, 388, 145, 52, 374, 168, 437, 29, 173, 167, 319, 322, 468, 374, 477, 235, 376, 230, 160, 5, 150, 334, 195],
  [407, 143, 213, 113, 450, 347, 91, 143, 356, 83, 294, 292, 40, 408, 127, 424, 5, 45, 31, 436, 119, 129, 125, 368, 479, 286, 333, 453, 133, 422, 213, 265],
  [16, 391, 414, 475, 333, 7, 475, 293, 481, 78, 159, 107, 303, 100, 147, 372, 97, 136, 405, 267, 50, 145, 319, 219, 323, 439, 160, 205, 141, 230, 292, 70],
  [18, 339, 45, 136, 463, 415, 127, 207, 384, 115, 338, 192, 146, 220, 16, 232, 332, 340, 464, 415, 210, 378, 159, 354, 97, 10, 255, 392, 0, 471, 457, 55],
  [484, 427, 411, 119, 323, 252, 183, 483, 439, 2, 189, 374, 30, 25, 188, 187, 165, 116, 54, 36, 444, 166, 121, 17, 254, 131, 172, 19, 354, 95, 43, 320],
  [11, 383, 54, 177, 333, 260, 237, 208, 366, 149, 179, 257, 415, 194, 297, 404, 211, 165, 161, 146, 320, 386, 85, 477, 364, 112, 273, 85, 307, 86, 284, 453],
  [133, 286, 401, 103, 6, 240, 424, 216, 130, 284, 392, 431, 107, 283, 332, 313, 308, 74, 421, 198, 389, 341, 239, 178, 1]]

def natCurA14 : List ℕ := List.flatten [
  [199, 125, 302, 12, 470, 300, 48, 438, 302, 272, 228, 200, 179, 1, 351, 311, 319, 324, 304, 204, 306, 25, 205, 70, 360, 442, 350, 328, 121, 295, 417, 2],
  [278, 146, 478, 45, 418, 251, 151, 204, 67, 484, 296, 182, 350, 252, 50, 380, 95, 298, 405, 409, 177, 170, 118, 231, 411, 364, 194, 164, 456, 131, 388, 357],
  [196, 19, 125, 153, 413, 393, 354, 434, 264, 233, 463, 223, 265, 362, 30, 48, 192, 238, 139, 256, 450, 234, 220, 263, 288, 242, 222, 53, 59, 25, 45, 8],
  [481, 74, 189, 379, 367, 4, 173, 331, 355, 424, 229, 64, 1, 366, 112, 409, 391, 452, 124, 398, 43, 270, 156, 162, 78, 1, 255, 184, 299, 341, 303, 223],
  [395, 164, 172, 231, 388, 468, 13, 219, 147, 381, 344, 443, 178, 452, 28, 174, 228, 148, 4, 311, 374, 391, 276, 363, 62, 444, 189, 169, 393, 129, 162, 481],
  [181, 305, 275, 39, 79, 30, 45, 72, 365, 318, 387, 145, 365, 102, 268, 98, 133, 392, 137, 141, 334, 422, 91, 328, 373, 393, 53, 369, 431, 332, 266, 119],
  [99, 130, 456, 288, 27, 253, 390, 355, 361, 297, 406, 159, 66, 110, 269, 106, 101, 301, 212, 172, 83, 292, 34, 346, 272, 318, 247, 9, 84, 10, 209, 131],
  [176, 78, 469, 1, 85, 412, 58, 368, 326, 419, 17, 384, 327, 84, 176, 276, 311, 242, 403, 86, 356, 276, 412, 31, 322, 418, 401, 10, 317, 74, 323, 242],
  [397, 397, 479, 384, 321, 445, 110, 465, 30, 477, 135, 423, 64, 416, 398, 43, 21, 304, 139, 419, 414, 189, 109, 308, 72, 13, 176, 205, 413, 408, 398, 334],
  [98, 317, 223, 395, 446, 349, 400, 469, 345, 84, 218, 50, 468, 173, 215, 226, 27, 154, 427, 470, 263, 406, 432, 257, 379, 159, 458, 64, 23, 284, 265, 236],
  [307, 262, 32, 116, 142, 93, 233, 476, 196, 64, 236, 90, 352, 242, 275, 394, 321, 115, 266, 223, 354, 194, 445, 215, 287, 165, 399, 92, 332, 206, 110, 123],
  [461, 275, 449, 132, 58, 97, 291, 294, 259, 89, 281, 222, 195, 234, 456, 116, 438, 141, 365, 29, 19, 302, 442, 419, 103, 417, 214, 167, 471, 334, 478, 61],
  [470, 481, 97, 403, 324, 97, 2, 389, 482, 466, 55, 117, 453, 112, 62, 59, 429, 53, 223, 403, 47, 476, 113, 161, 435, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockA14 : HankelFastNat487.run (mask 3) 1 408 natPrevA13 natCurA13 215 =
    some (natPrevA14, natCurA14, 150) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natLastA : (HankelFastNat487.run (mask 3) 50 409 natPrevA14 natCurA14 150).isSome = true :=
  by decide +kernel

theorem fastCheckA : (HankelFastNat487.run (mask 3) 450 9 prevNatA curNatA 242).isSome = true :=
  HankelFastNat487.isSome_append (second := 410) natBlockA1
    (HankelFastNat487.isSome_append (second := 370) natBlockA2
    (HankelFastNat487.isSome_append (second := 330) natBlockA3
    (HankelFastNat487.isSome_append (second := 290) natBlockA4
    (HankelFastNat487.isSome_append (second := 250) natBlockA5
    (HankelFastNat487.isSome_append (second := 215) natBlockA6
    (HankelFastNat487.isSome_append (second := 185) natBlockA7
    (HankelFastNat487.isSome_append (second := 158) natBlockA8
    (HankelFastNat487.isSome_append (second := 134) natBlockA9
    (HankelFastNat487.isSome_append (second := 111) natBlockA10
    (HankelFastNat487.isSome_append (second := 90) natBlockA11
    (HankelFastNat487.isSome_append (second := 70) natBlockA12
    (HankelFastNat487.isSome_append (second := 51) natBlockA13
    (HankelFastNat487.isSome_append (second := 50) natBlockA14
    (natLastA))))))))))))))


def natPrevC1 : List ℕ := List.flatten [
  [391, 411, 483, 54, 397, 258, 152, 33, 151, 35, 3, 376, 125, 457, 6, 88, 198, 269, 331, 466, 148, 219, 372, 126, 49, 41, 297, 442, 202, 100, 239, 207],
  [82, 321, 165, 19, 49, 133, 342, 75, 289, 469, 63, 3, 23, 186, 430, 464, 1]]

def natCurC1 : List ℕ := List.flatten [
  [0, 246, 79, 338, 100, 105, 108, 402, 381, 13, 479, 222, 341, 13, 44, 223, 151, 377, 153, 321, 358, 401, 192, 173, 297, 105, 318, 436, 219, 99, 405, 154],
  [50, 431, 347, 249, 317, 202, 311, 280, 306, 406, 460, 236, 412, 341, 114, 142, 316, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC1 : HankelFastNat487.run (mask 5) 40 9 prevNatC curNatC 246 =
    some (natPrevC1, natCurC1, 214) := by decide +kernel

def natPrevC2 : List ℕ := List.flatten [
  [75, 182, 52, 209, 195, 247, 257, 463, 21, 18, 322, 371, 286, 67, 106, 440, 418, 180, 228, 276, 178, 112, 417, 175, 416, 150, 364, 13, 288, 71, 246, 323],
  [335, 233, 383, 415, 296, 22, 354, 59, 338, 121, 104, 429, 268, 68, 256, 462, 308, 306, 433, 183, 269, 189, 53, 240, 262, 252, 320, 409, 326, 76, 462, 283],
  [398, 160, 361, 247, 341, 3, 298, 46, 347, 342, 483, 42, 416, 484, 187, 78, 209, 154, 446, 27, 42, 250, 345, 417, 1]]

def natCurC2 : List ℕ := List.flatten [
  [207, 395, 88, 233, 466, 143, 322, 87, 365, 265, 8, 87, 411, 108, 260, 154, 164, 232, 255, 372, 284, 65, 6, 285, 299, 317, 484, 466, 479, 78, 17, 233],
  [49, 283, 479, 319, 144, 70, 17, 140, 122, 78, 378, 167, 244, 483, 204, 365, 467, 180, 181, 102, 162, 280, 5, 414, 222, 91, 310, 66, 27, 247, 288, 31],
  [332, 287, 460, 335, 92, 69, 209, 304, 460, 57, 278, 269, 259, 64, 410, 403, 159, 304, 311, 403, 249, 156, 306, 372, 240, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC2 : HankelFastNat487.run (mask 5) 40 49 natPrevC1 natCurC1 214 =
    some (natPrevC2, natCurC2, 311) := by decide +kernel

def natPrevC3 : List ℕ := List.flatten [
  [276, 147, 377, 53, 65, 15, 297, 445, 201, 205, 55, 179, 45, 46, 39, 182, 154, 236, 445, 314, 212, 72, 77, 432, 270, 23, 243, 280, 159, 3, 325, 118],
  [419, 419, 383, 270, 469, 436, 385, 307, 454, 307, 419, 320, 360, 432, 67, 378, 449, 280, 476, 96, 0, 302, 419, 327, 453, 288, 325, 148, 276, 294, 119, 279],
  [133, 19, 128, 402, 298, 467, 22, 42, 342, 221, 118, 399, 394, 306, 458, 172, 215, 396, 140, 210, 67, 218, 236, 357, 138, 208, 329, 340, 167, 43, 195, 465],
  [215, 207, 110, 161, 322, 81, 99, 344, 72, 291, 332, 58, 210, 413, 20, 305, 221, 204, 457, 410, 173, 298, 420, 418, 180, 347, 312, 249, 24, 393, 413, 322],
  [1]]

def natCurC3 : List ℕ := List.flatten [
  [367, 349, 380, 438, 242, 361, 359, 33, 312, 354, 417, 14, 423, 267, 3, 461, 355, 202, 43, 436, 399, 65, 481, 461, 398, 346, 242, 262, 402, 335, 318, 178],
  [319, 349, 41, 200, 333, 471, 269, 7, 245, 203, 184, 154, 104, 478, 69, 49, 274, 383, 173, 215, 55, 383, 38, 233, 73, 45, 145, 472, 269, 448, 444, 52],
  [212, 253, 44, 411, 307, 50, 453, 67, 108, 322, 355, 153, 381, 362, 455, 194, 46, 277, 441, 401, 395, 8, 224, 30, 437, 384, 430, 103, 225, 387, 461, 485],
  [278, 181, 345, 453, 428, 135, 73, 116, 481, 186, 420, 310, 224, 8, 4, 118, 308, 476, 191, 163, 324, 109, 422, 111, 444, 351, 407, 329, 265, 205, 84, 76],
  [227, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC3 : HankelFastNat487.run (mask 5) 40 89 natPrevC2 natCurC2 311 =
    some (natPrevC3, natCurC3, 127) := by decide +kernel

def natPrevC4 : List ℕ := List.flatten [
  [273, 47, 386, 257, 381, 85, 440, 377, 16, 80, 247, 305, 87, 98, 315, 379, 461, 286, 129, 362, 336, 468, 457, 149, 305, 245, 328, 398, 146, 162, 429, 170],
  [478, 80, 430, 290, 299, 48, 40, 405, 328, 248, 176, 280, 161, 164, 407, 38, 213, 245, 319, 77, 102, 102, 122, 277, 369, 401, 90, 435, 325, 58, 92, 64],
  [68, 360, 175, 232, 413, 464, 72, 192, 21, 46, 291, 261, 427, 381, 429, 187, 243, 370, 1, 249, 337, 173, 184, 337, 233, 339, 327, 312, 287, 219, 290, 88],
  [454, 455, 349, 134, 19, 367, 388, 65, 383, 442, 107, 253, 459, 60, 48, 288, 313, 85, 255, 262, 215, 215, 296, 204, 75, 116, 221, 459, 264, 126, 370, 111],
  [39, 15, 435, 307, 36, 268, 103, 97, 187, 122, 472, 41, 326, 426, 94, 111, 197, 17, 289, 465, 359, 295, 428, 454, 240, 403, 30, 223, 421, 339, 233, 130],
  [280, 263, 39, 250, 149, 278, 287, 212, 1]]

def natCurC4 : List ℕ := List.flatten [
  [83, 449, 452, 478, 379, 40, 83, 126, 24, 478, 15, 76, 257, 348, 42, 62, 171, 407, 471, 262, 441, 342, 263, 12, 476, 397, 317, 150, 406, 17, 178, 325],
  [205, 21, 280, 197, 124, 52, 325, 350, 114, 196, 272, 174, 280, 165, 277, 72, 222, 192, 461, 179, 275, 13, 0, 367, 130, 286, 2, 140, 336, 31, 229, 437],
  [100, 167, 336, 211, 195, 34, 143, 14, 452, 140, 39, 424, 119, 2, 326, 138, 315, 440, 324, 178, 86, 307, 348, 18, 321, 319, 483, 152, 184, 311, 131, 171],
  [19, 189, 0, 214, 8, 86, 395, 127, 322, 81, 214, 329, 403, 127, 139, 144, 480, 433, 50, 200, 89, 11, 145, 363, 385, 120, 418, 54, 430, 390, 464, 45],
  [139, 142, 334, 20, 240, 291, 159, 385, 453, 51, 317, 331, 210, 261, 328, 145, 400, 474, 347, 429, 398, 44, 35, 425, 124, 431, 469, 370, 44, 378, 73, 379],
  [298, 98, 10, 404, 344, 92, 226, 294, 0, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC4 : HankelFastNat487.run (mask 5) 40 129 natPrevC3 natCurC3 127 =
    some (natPrevC4, natCurC4, 148) := by decide +kernel

def natPrevC5 : List ℕ := List.flatten [
  [469, 411, 334, 267, 193, 127, 20, 271, 208, 102, 149, 377, 448, 393, 394, 430, 332, 374, 359, 24, 98, 246, 349, 354, 364, 57, 15, 374, 1, 361, 165, 38],
  [214, 461, 300, 455, 308, 364, 374, 136, 379, 297, 139, 68, 464, 85, 373, 126, 204, 456, 323, 477, 179, 291, 139, 268, 230, 28, 444, 313, 99, 485, 250, 405],
  [118, 0, 458, 305, 82, 457, 14, 25, 129, 1, 187, 96, 466, 127, 84, 476, 170, 106, 327, 486, 177, 457, 51, 237, 373, 434, 328, 19, 315, 102, 10, 471],
  [19, 144, 377, 180, 314, 35, 351, 482, 217, 97, 343, 179, 444, 453, 346, 165, 35, 222, 22, 411, 47, 396, 395, 205, 203, 131, 183, 14, 450, 161, 484, 150],
  [97, 209, 259, 470, 46, 355, 151, 196, 144, 368, 62, 325, 1, 70, 393, 286, 362, 233, 384, 81, 451, 474, 396, 157, 377, 248, 251, 306, 124, 246, 417, 184],
  [464, 135, 410, 81, 476, 11, 448, 119, 300, 151, 138, 420, 257, 457, 224, 309, 335, 301, 322, 169, 84, 219, 164, 66, 300, 130, 316, 50, 161, 257, 126, 122],
  [359, 361, 362, 313, 12, 373, 229, 167, 213, 360, 367, 260, 454, 103, 383, 280, 1]]

def natCurC5 : List ℕ := List.flatten [
  [164, 347, 357, 407, 182, 22, 323, 354, 326, 49, 165, 344, 459, 484, 275, 330, 75, 120, 448, 400, 388, 45, 280, 140, 404, 316, 221, 373, 239, 234, 72, 200],
  [116, 367, 103, 57, 353, 202, 36, 295, 326, 394, 112, 94, 242, 296, 26, 210, 180, 384, 15, 119, 7, 404, 79, 401, 424, 232, 322, 85, 174, 198, 254, 107],
  [141, 279, 207, 410, 350, 311, 97, 473, 184, 129, 349, 461, 94, 269, 237, 461, 17, 400, 296, 39, 432, 392, 174, 321, 329, 199, 39, 212, 86, 132, 311, 241],
  [88, 28, 308, 272, 321, 131, 74, 74, 135, 227, 129, 270, 81, 427, 358, 85, 169, 426, 290, 135, 423, 205, 116, 177, 180, 4, 287, 6, 432, 211, 128, 439],
  [29, 374, 40, 345, 198, 126, 190, 232, 207, 274, 202, 449, 178, 441, 57, 252, 447, 328, 310, 350, 35, 71, 476, 147, 250, 324, 399, 209, 85, 98, 79, 465],
  [245, 75, 190, 117, 29, 241, 286, 373, 430, 69, 296, 11, 167, 259, 132, 329, 121, 254, 294, 402, 42, 480, 97, 392, 67, 307, 206, 34, 464, 24, 234, 112],
  [29, 477, 154, 374, 83, 224, 50, 360, 251, 129, 137, 367, 167, 265, 431, 209, 336, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC5 : HankelFastNat487.run (mask 5) 40 169 natPrevC4 natCurC4 148 =
    some (natPrevC5, natCurC5, 148) := by decide +kernel

def natPrevC6 : List ℕ := List.flatten [
  [144, 87, 250, 481, 293, 154, 478, 45, 96, 472, 449, 337, 16, 109, 404, 469, 244, 276, 410, 145, 368, 348, 362, 305, 15, 166, 458, 373, 126, 332, 178, 47],
  [363, 363, 3, 34, 211, 20, 155, 178, 203, 168, 364, 421, 98, 400, 82, 242, 208, 480, 435, 331, 249, 229, 27, 31, 95, 394, 358, 94, 319, 101, 161, 421],
  [135, 347, 350, 286, 250, 225, 29, 252, 191, 171, 143, 309, 411, 411, 466, 135, 125, 381, 196, 111, 412, 1, 230, 277, 407, 133, 369, 173, 460, 387, 352, 38],
  [196, 58, 299, 412, 44, 25, 11, 145, 56, 424, 151, 390, 244, 19, 152, 102, 116, 36, 483, 242, 382, 41, 97, 118, 261, 154, 203, 232, 464, 320, 129, 209],
  [74, 106, 127, 93, 473, 296, 239, 356, 236, 224, 89, 372, 38, 229, 165, 112, 479, 30, 381, 186, 15, 392, 42, 36, 165, 294, 232, 9, 378, 282, 85, 384],
  [451, 298, 406, 200, 484, 212, 222, 132, 154, 94, 41, 232, 410, 271, 390, 28, 190, 295, 95, 403, 419, 307, 432, 421, 146, 439, 217, 322, 88, 285, 97, 461],
  [383, 466, 484, 300, 438, 165, 296, 155, 450, 469, 196, 234, 279, 265, 320, 23, 385, 472, 10, 285, 412, 112, 359, 450, 257, 209, 192, 178, 201, 43, 375, 287],
  [277, 295, 271, 17, 266, 111, 143, 107, 469, 63, 31, 51, 242, 45, 311, 403, 245, 322, 404, 1]]

def natCurC6 : List ℕ := List.flatten [
  [414, 190, 182, 451, 320, 123, 298, 267, 236, 72, 483, 9, 454, 169, 215, 119, 72, 417, 265, 260, 397, 256, 412, 442, 470, 279, 332, 61, 299, 248, 18, 484],
  [256, 417, 164, 221, 325, 303, 447, 170, 428, 32, 361, 258, 23, 175, 286, 427, 317, 62, 16, 473, 411, 375, 141, 151, 155, 92, 442, 93, 300, 471, 346, 390],
  [252, 37, 50, 77, 171, 289, 174, 228, 85, 146, 25, 61, 28, 268, 241, 279, 406, 124, 461, 468, 56, 301, 349, 475, 219, 266, 3, 327, 268, 279, 111, 461],
  [399, 317, 206, 57, 321, 227, 340, 112, 156, 385, 252, 189, 352, 67, 341, 259, 426, 166, 168, 66, 54, 254, 416, 270, 280, 397, 341, 440, 296, 240, 42, 410],
  [263, 329, 305, 316, 73, 28, 190, 271, 207, 19, 239, 243, 440, 5, 221, 414, 204, 186, 418, 277, 315, 482, 251, 264, 99, 26, 241, 243, 386, 175, 13, 464],
  [414, 356, 208, 320, 289, 377, 277, 270, 36, 149, 456, 475, 5, 159, 118, 30, 301, 23, 95, 267, 334, 286, 335, 476, 119, 105, 406, 226, 405, 419, 484, 108],
  [374, 325, 384, 190, 124, 106, 308, 161, 150, 229, 51, 345, 94, 9, 327, 388, 353, 229, 300, 35, 12, 88, 248, 295, 66, 273, 477, 332, 189, 39, 353, 302],
  [133, 454, 57, 312, 337, 76, 112, 142, 234, 394, 285, 348, 353, 411, 439, 250, 356, 104, 307, 278, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC6 : HankelFastNat487.run (mask 5) 35 209 natPrevC5 natCurC5 148 =
    some (natPrevC6, natCurC6, 84) := by decide +kernel

def natPrevC7 : List ℕ := List.flatten [
  [477, 250, 68, 36, 460, 159, 433, 450, 30, 211, 161, 296, 209, 22, 330, 130, 18, 312, 78, 376, 182, 122, 304, 137, 7, 278, 54, 210, 327, 309, 270, 4],
  [240, 29, 470, 83, 348, 369, 428, 229, 299, 225, 104, 460, 281, 254, 248, 302, 259, 251, 50, 323, 212, 56, 312, 348, 404, 398, 15, 243, 486, 365, 484, 321],
  [0, 277, 377, 194, 170, 89, 184, 463, 0, 404, 133, 126, 393, 11, 88, 303, 475, 254, 270, 439, 164, 432, 36, 262, 355, 16, 209, 253, 205, 433, 454, 23],
  [25, 139, 461, 130, 289, 177, 286, 53, 415, 388, 485, 359, 446, 131, 228, 292, 417, 417, 22, 459, 33, 51, 170, 372, 477, 423, 461, 206, 172, 103, 88, 475],
  [367, 368, 272, 175, 214, 309, 71, 58, 294, 234, 19, 92, 21, 134, 225, 45, 157, 63, 66, 420, 386, 472, 292, 41, 313, 129, 202, 234, 118, 434, 91, 114],
  [369, 123, 321, 46, 307, 213, 47, 334, 203, 173, 117, 339, 254, 334, 76, 447, 329, 134, 88, 77, 237, 118, 60, 194, 413, 401, 223, 339, 279, 84, 254, 286],
  [178, 383, 425, 186, 267, 239, 261, 241, 477, 291, 187, 345, 223, 135, 256, 101, 419, 306, 340, 36, 35, 35, 89, 58, 163, 337, 482, 18, 459, 129, 49, 375],
  [193, 80, 164, 225, 307, 328, 458, 460, 65, 461, 174, 454, 466, 294, 140, 427, 239, 222, 237, 54, 416, 212, 245, 23, 238, 403, 44, 252, 377, 70, 99, 132],
  [420, 234, 302, 61, 287, 342, 429, 403, 305, 37, 58, 45, 327, 346, 94, 3, 95, 1]]

def natCurC7 : List ℕ := List.flatten [
  [291, 148, 66, 335, 459, 3, 324, 366, 152, 16, 29, 74, 444, 329, 261, 210, 203, 322, 368, 266, 288, 175, 77, 333, 286, 255, 86, 276, 465, 216, 230, 244],
  [165, 173, 86, 419, 88, 411, 63, 474, 191, 269, 220, 149, 387, 388, 86, 139, 333, 144, 465, 350, 393, 157, 460, 50, 260, 204, 296, 178, 56, 35, 443, 202],
  [304, 475, 174, 58, 272, 141, 187, 195, 287, 248, 432, 445, 300, 429, 299, 454, 349, 72, 343, 153, 478, 238, 398, 249, 70, 80, 220, 390, 239, 42, 288, 383],
  [136, 175, 152, 74, 35, 23, 455, 162, 450, 401, 168, 2, 287, 414, 103, 105, 25, 244, 354, 301, 335, 224, 455, 114, 75, 47, 289, 293, 136, 320, 304, 35],
  [359, 70, 300, 446, 224, 476, 324, 435, 73, 178, 140, 61, 43, 219, 256, 32, 71, 317, 203, 35, 220, 243, 9, 332, 374, 387, 234, 107, 356, 156, 20, 191],
  [55, 24, 182, 122, 69, 49, 390, 162, 27, 192, 293, 425, 392, 121, 17, 203, 435, 191, 406, 78, 383, 232, 9, 188, 50, 96, 148, 12, 452, 441, 248, 64],
  [411, 485, 471, 147, 25, 409, 92, 251, 104, 442, 98, 70, 90, 470, 66, 81, 40, 346, 41, 106, 395, 80, 339, 434, 253, 298, 42, 57, 16, 360, 325, 129],
  [415, 137, 418, 250, 235, 1, 105, 211, 445, 303, 151, 257, 182, 38, 61, 145, 133, 352, 23, 357, 2, 253, 449, 278, 334, 111, 475, 31, 479, 409, 163, 127],
  [467, 138, 273, 359, 324, 342, 432, 62, 1, 100, 85, 58, 55, 329, 245, 425, 351, 390, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC7 : HankelFastNat487.run (mask 5) 30 244 natPrevC6 natCurC6 84 =
    some (natPrevC7, natCurC7, 429) := by decide +kernel

def natPrevC8 : List ℕ := List.flatten [
  [305, 93, 252, 260, 126, 341, 456, 252, 93, 158, 368, 203, 366, 74, 224, 48, 63, 382, 283, 147, 73, 353, 461, 345, 171, 366, 217, 140, 332, 37, 386, 175],
  [344, 366, 456, 283, 211, 329, 95, 359, 477, 486, 68, 418, 390, 431, 169, 257, 81, 470, 232, 137, 87, 82, 470, 250, 54, 97, 37, 440, 227, 465, 199, 463],
  [236, 57, 468, 112, 161, 299, 409, 459, 373, 143, 266, 107, 183, 443, 144, 156, 228, 165, 338, 55, 350, 335, 340, 444, 196, 279, 264, 475, 482, 421, 78, 133],
  [428, 282, 244, 462, 446, 459, 366, 477, 473, 378, 309, 240, 247, 338, 157, 426, 5, 222, 407, 280, 318, 377, 270, 177, 134, 484, 442, 414, 267, 169, 477, 182],
  [297, 252, 373, 342, 92, 288, 84, 82, 371, 445, 456, 481, 422, 461, 138, 263, 121, 394, 434, 54, 414, 418, 56, 349, 81, 461, 237, 286, 339, 341, 10, 406],
  [146, 388, 442, 388, 275, 100, 27, 313, 466, 249, 176, 163, 363, 218, 121, 455, 434, 414, 127, 39, 157, 37, 258, 305, 383, 434, 117, 377, 308, 365, 82, 103],
  [120, 46, 89, 456, 460, 293, 243, 32, 241, 258, 52, 173, 51, 99, 152, 365, 452, 82, 115, 438, 158, 39, 453, 363, 435, 68, 9, 126, 312, 384, 71, 481],
  [17, 431, 151, 301, 294, 102, 293, 197, 198, 348, 125, 229, 143, 411, 181, 296, 399, 178, 478, 367, 55, 420, 318, 168, 368, 181, 445, 306, 445, 97, 445, 226],
  [440, 352, 141, 406, 163, 434, 483, 461, 276, 83, 203, 159, 394, 2, 398, 116, 47, 52, 87, 286, 157, 265, 370, 223, 197, 389, 395, 413, 129, 263, 450, 380],
  [211, 75, 198, 130, 163, 355, 99, 213, 300, 188, 416, 223, 1]]

def natCurC8 : List ℕ := List.flatten [
  [73, 3, 145, 405, 267, 189, 140, 164, 369, 176, 464, 161, 158, 326, 423, 246, 82, 17, 449, 60, 342, 162, 180, 147, 28, 106, 227, 340, 273, 51, 194, 423],
  [476, 326, 447, 374, 290, 260, 349, 226, 53, 78, 246, 59, 248, 0, 261, 262, 211, 148, 30, 332, 66, 199, 107, 407, 15, 433, 414, 7, 378, 483, 189, 165],
  [297, 15, 361, 150, 108, 114, 391, 289, 67, 77, 49, 420, 246, 114, 432, 67, 138, 232, 290, 152, 429, 439, 169, 390, 248, 339, 262, 285, 79, 258, 157, 212],
  [416, 232, 71, 451, 444, 307, 426, 473, 276, 425, 319, 195, 43, 403, 193, 73, 486, 322, 466, 346, 17, 204, 63, 147, 449, 457, 174, 337, 184, 155, 62, 101],
  [40, 98, 31, 94, 166, 254, 471, 440, 341, 58, 65, 372, 386, 255, 450, 56, 149, 420, 8, 127, 459, 89, 255, 6, 158, 17, 372, 237, 118, 385, 454, 419],
  [228, 200, 381, 134, 411, 388, 199, 315, 341, 23, 78, 306, 191, 456, 213, 241, 81, 375, 404, 165, 401, 253, 426, 92, 359, 316, 203, 144, 114, 90, 305, 6],
  [447, 134, 240, 216, 361, 0, 160, 112, 430, 381, 467, 1, 234, 379, 337, 248, 308, 384, 176, 484, 320, 387, 46, 283, 384, 259, 236, 241, 113, 90, 52, 227],
  [251, 122, 92, 393, 317, 457, 124, 168, 360, 14, 447, 193, 256, 364, 177, 303, 227, 161, 417, 406, 126, 15, 170, 66, 261, 59, 367, 470, 164, 99, 467, 28],
  [342, 190, 330, 394, 86, 436, 41, 93, 461, 238, 411, 16, 352, 297, 226, 104, 446, 334, 291, 355, 78, 315, 208, 291, 53, 292, 481, 52, 39, 76, 483, 46],
  [72, 186, 161, 454, 211, 152, 362, 148, 279, 143, 130, 50, 266, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC8 : HankelFastNat487.run (mask 5) 27 274 natPrevC7 natCurC7 429 =
    some (natPrevC8, natCurC8, 433) := by decide +kernel

def natPrevC9 : List ℕ := List.flatten [
  [234, 442, 63, 173, 189, 78, 169, 51, 305, 344, 312, 317, 225, 26, 394, 129, 88, 271, 151, 422, 419, 170, 344, 277, 38, 474, 232, 366, 187, 119, 223, 483],
  [335, 199, 224, 225, 247, 207, 420, 36, 463, 262, 181, 478, 425, 347, 187, 372, 415, 227, 296, 278, 83, 265, 418, 90, 340, 168, 109, 428, 262, 282, 5, 197],
  [448, 189, 184, 241, 158, 223, 313, 46, 384, 365, 386, 1, 154, 331, 43, 54, 29, 144, 182, 319, 131, 183, 13, 39, 376, 87, 485, 316, 395, 206, 342, 354],
  [331, 336, 377, 25, 209, 70, 197, 79, 38, 125, 193, 169, 432, 326, 119, 274, 231, 363, 156, 287, 341, 470, 46, 232, 36, 196, 303, 459, 473, 254, 44, 310],
  [412, 415, 469, 249, 72, 237, 153, 329, 154, 274, 71, 240, 427, 433, 385, 382, 230, 107, 371, 281, 25, 445, 437, 31, 297, 140, 133, 97, 131, 23, 476, 295],
  [376, 202, 82, 363, 355, 0, 89, 73, 479, 178, 26, 454, 353, 281, 371, 466, 329, 380, 427, 12, 40, 438, 121, 217, 210, 234, 264, 84, 206, 209, 406, 362],
  [136, 413, 433, 166, 287, 468, 357, 284, 297, 412, 459, 419, 476, 42, 342, 27, 282, 305, 185, 68, 213, 245, 471, 204, 399, 282, 440, 387, 427, 260, 430, 18],
  [269, 3, 122, 475, 212, 214, 135, 300, 202, 146, 27, 341, 328, 322, 421, 118, 182, 282, 255, 23, 149, 80, 134, 93, 179, 150, 438, 255, 208, 274, 36, 417],
  [334, 368, 311, 212, 348, 231, 334, 21, 456, 486, 27, 477, 429, 480, 1, 77, 233, 196, 48, 268, 473, 98, 159, 444, 467, 325, 108, 216, 133, 230, 80, 222],
  [481, 14, 481, 170, 306, 477, 269, 146, 128, 58, 390, 416, 144, 306, 180, 427, 301, 148, 364, 75, 234, 385, 461, 421, 112, 203, 179, 395, 43, 360, 86, 154],
  [254, 387, 386, 188, 1]]

def natCurC9 : List ℕ := List.flatten [
  [27, 462, 444, 221, 484, 113, 63, 89, 316, 8, 151, 278, 193, 74, 89, 226, 74, 337, 63, 360, 329, 471, 418, 70, 217, 116, 137, 235, 330, 312, 21, 162],
  [382, 319, 162, 22, 21, 327, 356, 429, 250, 145, 353, 380, 232, 227, 438, 248, 334, 346, 461, 83, 297, 366, 408, 317, 83, 272, 5, 76, 231, 289, 78, 200],
  [8, 206, 404, 38, 140, 314, 152, 466, 108, 119, 29, 212, 455, 49, 395, 256, 331, 36, 134, 471, 40, 207, 5, 378, 429, 9, 177, 280, 60, 466, 377, 231],
  [483, 362, 316, 43, 296, 351, 262, 215, 220, 280, 254, 462, 217, 350, 415, 291, 480, 417, 302, 329, 37, 148, 153, 57, 228, 365, 282, 56, 188, 197, 424, 452],
  [108, 38, 99, 304, 286, 325, 207, 134, 95, 203, 478, 388, 383, 323, 36, 173, 73, 385, 126, 108, 350, 486, 420, 60, 430, 432, 133, 407, 117, 482, 478, 455],
  [320, 387, 42, 197, 178, 412, 378, 35, 450, 8, 427, 247, 448, 307, 294, 232, 150, 439, 188, 276, 412, 132, 268, 120, 242, 111, 18, 111, 461, 171, 417, 245],
  [356, 41, 231, 393, 129, 380, 233, 43, 281, 426, 486, 160, 364, 76, 283, 190, 344, 43, 298, 249, 138, 307, 132, 79, 470, 68, 440, 218, 267, 452, 374, 323],
  [241, 43, 434, 379, 191, 138, 118, 472, 165, 92, 226, 131, 197, 185, 412, 102, 410, 339, 227, 457, 418, 318, 333, 249, 338, 17, 219, 431, 60, 201, 56, 287],
  [328, 232, 457, 347, 411, 199, 411, 60, 460, 432, 414, 276, 368, 52, 232, 427, 164, 405, 466, 422, 17, 331, 18, 374, 280, 283, 156, 331, 393, 225, 175, 214],
  [187, 30, 417, 154, 271, 409, 23, 12, 467, 324, 234, 314, 398, 440, 330, 233, 272, 27, 52, 76, 31, 186, 259, 56, 317, 4, 150, 483, 270, 38, 185, 189],
  [380, 65, 153, 452, 199, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC9 : HankelFastNat487.run (mask 5) 24 301 natPrevC8 natCurC8 433 =
    some (natPrevC9, natCurC9, 61) := by decide +kernel

def natPrevC10 : List ℕ := List.flatten [
  [130, 193, 143, 53, 257, 354, 106, 279, 214, 293, 464, 133, 204, 390, 306, 368, 257, 143, 24, 467, 472, 212, 428, 252, 81, 185, 163, 224, 304, 381, 443, 31],
  [240, 44, 2, 203, 109, 270, 214, 81, 91, 157, 12, 31, 258, 173, 213, 452, 446, 26, 185, 377, 327, 128, 160, 378, 153, 58, 182, 118, 321, 75, 185, 93],
  [187, 34, 165, 348, 455, 27, 385, 87, 147, 16, 248, 52, 391, 9, 305, 323, 233, 378, 123, 145, 476, 149, 112, 233, 442, 158, 136, 446, 114, 213, 243, 345],
  [302, 105, 158, 288, 348, 387, 83, 464, 171, 406, 214, 186, 221, 451, 108, 113, 134, 310, 259, 179, 72, 86, 480, 461, 371, 155, 200, 67, 145, 205, 410, 101],
  [251, 133, 147, 231, 61, 74, 298, 300, 264, 312, 127, 53, 486, 85, 126, 101, 275, 386, 229, 309, 328, 197, 364, 345, 486, 482, 299, 460, 443, 397, 260, 208],
  [48, 274, 116, 464, 336, 48, 243, 342, 39, 288, 278, 399, 318, 11, 356, 377, 357, 148, 389, 161, 138, 136, 281, 424, 88, 71, 200, 35, 476, 341, 444, 129],
  [106, 387, 238, 225, 48, 231, 332, 473, 162, 251, 241, 442, 30, 171, 53, 256, 431, 480, 388, 184, 75, 312, 285, 138, 219, 460, 253, 53, 456, 472, 15, 171],
  [65, 188, 165, 312, 458, 185, 297, 176, 124, 421, 231, 214, 354, 366, 69, 352, 153, 452, 380, 434, 69, 481, 94, 44, 360, 98, 336, 197, 151, 254, 338, 379],
  [210, 218, 471, 168, 436, 155, 378, 213, 242, 415, 457, 91, 225, 55, 51, 69, 242, 6, 72, 402, 364, 107, 442, 240, 136, 425, 345, 153, 169, 117, 187, 232],
  [475, 435, 415, 233, 305, 351, 335, 86, 282, 312, 12, 313, 367, 417, 151, 53, 95, 472, 21, 463, 54, 398, 452, 47, 481, 105, 85, 239, 462, 388, 331, 44],
  [96, 134, 226, 113, 211, 130, 118, 473, 333, 351, 273, 87, 292, 239, 193, 435, 372, 272, 166, 293, 101, 418, 311, 105, 274, 443, 144, 1]]

def natCurC10 : List ℕ := List.flatten [
  [37, 414, 414, 369, 167, 267, 312, 51, 33, 290, 295, 179, 395, 34, 245, 337, 456, 73, 435, 173, 250, 118, 458, 108, 456, 183, 396, 337, 466, 215, 91, 74],
  [331, 127, 219, 71, 238, 461, 460, 100, 472, 272, 348, 283, 386, 190, 62, 451, 216, 249, 263, 49, 214, 326, 101, 361, 295, 478, 186, 224, 257, 231, 457, 427],
  [451, 127, 438, 89, 229, 77, 158, 245, 256, 309, 246, 334, 399, 102, 471, 143, 164, 444, 314, 382, 134, 65, 183, 474, 438, 193, 31, 450, 246, 166, 123, 270],
  [205, 286, 472, 309, 315, 293, 389, 46, 193, 343, 307, 411, 146, 328, 345, 231, 438, 63, 280, 463, 114, 484, 101, 155, 410, 244, 60, 460, 73, 214, 138, 219],
  [429, 410, 381, 18, 185, 167, 400, 250, 244, 449, 115, 19, 300, 348, 286, 343, 242, 79, 158, 57, 225, 184, 441, 216, 475, 93, 449, 62, 418, 287, 57, 298],
  [443, 341, 208, 447, 313, 189, 383, 472, 180, 361, 15, 344, 211, 294, 52, 268, 271, 434, 110, 108, 321, 3, 57, 104, 428, 389, 287, 383, 124, 59, 394, 140],
  [447, 486, 70, 155, 79, 458, 194, 187, 70, 84, 316, 131, 266, 293, 334, 153, 307, 203, 406, 173, 242, 406, 165, 202, 255, 453, 51, 143, 196, 0, 24, 16],
  [75, 30, 349, 452, 53, 95, 178, 10, 126, 461, 285, 72, 26, 306, 98, 155, 283, 416, 376, 58, 241, 157, 254, 69, 9, 120, 166, 365, 344, 167, 58, 312],
  [254, 177, 77, 302, 94, 54, 272, 403, 378, 112, 69, 86, 189, 187, 448, 465, 117, 315, 373, 99, 245, 86, 274, 91, 62, 78, 301, 233, 112, 399, 438, 310],
  [107, 483, 326, 260, 217, 141, 474, 240, 1, 107, 101, 348, 303, 423, 130, 0, 478, 95, 270, 326, 401, 117, 460, 331, 297, 264, 220, 395, 455, 444, 21, 300],
  [82, 100, 267, 374, 215, 392, 183, 12, 15, 17, 317, 131, 252, 372, 461, 282, 28, 409, 471, 132, 357, 368, 187, 258, 154, 259, 330, 315, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC10 : HankelFastNat487.run (mask 5) 23 325 natPrevC9 natCurC9 61 =
    some (natPrevC10, natCurC10, 395) := by decide +kernel

def natPrevC11 : List ℕ := List.flatten [
  [323, 207, 88, 463, 335, 128, 405, 366, 467, 320, 7, 203, 188, 73, 198, 361, 186, 67, 431, 134, 13, 442, 6, 37, 112, 162, 337, 261, 120, 374, 423, 203],
  [47, 83, 158, 46, 56, 268, 158, 135, 61, 246, 71, 400, 339, 29, 464, 357, 137, 135, 425, 73, 102, 63, 206, 3, 57, 257, 413, 171, 157, 310, 322, 253],
  [335, 460, 237, 468, 289, 57, 454, 388, 315, 215, 477, 149, 179, 263, 242, 261, 23, 107, 84, 366, 237, 188, 476, 273, 149, 175, 17, 375, 280, 418, 292, 374],
  [348, 420, 97, 405, 388, 40, 328, 130, 317, 197, 120, 290, 267, 261, 244, 87, 399, 31, 392, 41, 11, 99, 192, 113, 89, 437, 407, 18, 368, 23, 375, 418],
  [378, 5, 116, 464, 52, 175, 476, 369, 208, 113, 142, 50, 56, 212, 133, 29, 208, 384, 143, 472, 123, 334, 86, 405, 148, 83, 105, 99, 201, 147, 431, 398],
  [370, 152, 61, 287, 148, 486, 206, 75, 353, 95, 200, 106, 17, 99, 377, 211, 203, 241, 396, 363, 234, 207, 175, 129, 368, 432, 420, 259, 467, 47, 261, 151],
  [42, 96, 249, 239, 28, 386, 482, 16, 254, 392, 165, 58, 341, 266, 265, 98, 371, 384, 310, 331, 329, 304, 7, 70, 436, 426, 365, 113, 420, 263, 359, 25],
  [79, 463, 51, 454, 113, 295, 327, 366, 198, 230, 214, 281, 220, 86, 15, 18, 427, 186, 394, 343, 39, 27, 344, 473, 210, 215, 14, 51, 451, 213, 84, 227],
  [322, 255, 78, 442, 113, 367, 180, 140, 371, 194, 176, 355, 414, 49, 93, 247, 458, 219, 425, 163, 334, 305, 206, 232, 317, 416, 229, 187, 360, 484, 373, 439],
  [81, 347, 157, 271, 247, 116, 98, 70, 284, 365, 415, 152, 52, 295, 86, 288, 377, 415, 197, 140, 253, 112, 136, 425, 32, 93, 321, 64, 182, 370, 33, 464],
  [458, 4, 311, 118, 254, 370, 470, 15, 158, 65, 244, 383, 67, 178, 389, 486, 447, 171, 306, 350, 385, 464, 428, 480, 468, 22, 381, 264, 121, 196, 103, 339],
  [423, 74, 133, 442, 39, 16, 80, 325, 151, 362, 83, 356, 466, 383, 178, 353, 1]]

def natCurC11 : List ℕ := List.flatten [
  [153, 335, 335, 455, 337, 449, 169, 225, 31, 382, 321, 293, 323, 402, 168, 236, 260, 53, 0, 335, 474, 206, 345, 189, 75, 445, 327, 425, 178, 318, 133, 142],
  [159, 421, 309, 330, 124, 332, 412, 352, 399, 247, 434, 258, 21, 152, 372, 74, 309, 128, 211, 139, 248, 453, 345, 301, 384, 168, 58, 168, 151, 462, 139, 360],
  [323, 272, 192, 212, 24, 213, 452, 162, 218, 465, 302, 65, 332, 265, 240, 466, 467, 333, 263, 298, 172, 276, 151, 107, 86, 155, 299, 474, 339, 84, 248, 296],
  [205, 308, 136, 90, 383, 306, 344, 164, 160, 401, 421, 197, 32, 225, 14, 378, 440, 406, 429, 194, 207, 291, 251, 342, 353, 126, 38, 423, 369, 322, 14, 314],
  [341, 124, 357, 87, 272, 211, 165, 341, 367, 283, 434, 451, 210, 304, 109, 302, 107, 390, 466, 300, 286, 70, 465, 446, 486, 387, 450, 275, 129, 327, 418, 371],
  [152, 486, 222, 42, 371, 450, 367, 320, 130, 430, 134, 367, 358, 201, 320, 468, 311, 198, 324, 68, 196, 405, 451, 291, 239, 159, 342, 359, 385, 362, 330, 425],
  [69, 309, 224, 337, 372, 186, 329, 450, 227, 24, 426, 390, 333, 118, 326, 81, 188, 275, 386, 284, 223, 370, 386, 112, 177, 183, 472, 124, 154, 29, 391, 388],
  [126, 197, 475, 455, 257, 33, 14, 279, 220, 24, 113, 71, 427, 91, 232, 463, 372, 476, 420, 216, 133, 383, 26, 72, 334, 316, 317, 331, 477, 307, 246, 316],
  [88, 33, 85, 224, 118, 321, 297, 340, 186, 442, 464, 388, 269, 246, 226, 122, 291, 147, 119, 195, 20, 73, 354, 193, 189, 73, 144, 269, 318, 53, 112, 14],
  [116, 15, 244, 74, 405, 61, 89, 274, 298, 414, 2, 87, 404, 403, 68, 348, 219, 84, 39, 439, 428, 53, 218, 59, 225, 428, 475, 84, 289, 93, 475, 214],
  [365, 408, 332, 311, 142, 111, 257, 96, 447, 10, 226, 226, 275, 433, 191, 261, 312, 212, 318, 177, 153, 228, 456, 244, 455, 22, 366, 8, 42, 176, 473, 11],
  [43, 183, 23, 94, 133, 399, 115, 463, 426, 336, 354, 337, 211, 106, 406, 145, 356, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC11 : HankelFastNat487.run (mask 5) 21 348 natPrevC10 natCurC10 395 =
    some (natPrevC11, natCurC11, 474) := by decide +kernel

def natPrevC12 : List ℕ := List.flatten [
  [174, 445, 74, 325, 33, 226, 94, 159, 249, 67, 243, 41, 156, 455, 298, 53, 49, 324, 297, 76, 226, 134, 324, 218, 462, 287, 277, 300, 207, 201, 439, 132],
  [30, 448, 125, 405, 124, 90, 483, 478, 363, 380, 300, 235, 22, 410, 329, 150, 339, 262, 111, 284, 332, 47, 360, 23, 425, 116, 204, 364, 253, 220, 269, 52],
  [214, 52, 164, 7, 342, 226, 431, 476, 187, 79, 461, 396, 413, 12, 420, 264, 378, 348, 401, 276, 62, 342, 335, 305, 154, 344, 240, 479, 241, 335, 382, 445],
  [96, 227, 28, 261, 383, 405, 152, 261, 220, 127, 374, 140, 401, 60, 297, 7, 216, 38, 181, 460, 135, 282, 79, 57, 323, 177, 88, 440, 288, 202, 310, 51],
  [245, 178, 423, 133, 31, 150, 59, 77, 247, 154, 411, 185, 59, 468, 378, 137, 242, 362, 153, 198, 284, 392, 483, 241, 267, 24, 76, 210, 393, 201, 320, 193],
  [463, 0, 141, 53, 371, 413, 483, 394, 393, 270, 461, 38, 424, 146, 184, 470, 243, 340, 310, 403, 272, 233, 234, 363, 0, 171, 97, 21, 323, 80, 106, 224],
  [470, 119, 421, 472, 438, 465, 60, 431, 342, 271, 115, 417, 400, 438, 226, 15, 84, 468, 147, 350, 402, 267, 161, 64, 120, 331, 172, 140, 237, 160, 356, 80],
  [397, 207, 192, 238, 273, 450, 461, 58, 384, 435, 49, 190, 223, 215, 121, 105, 212, 136, 46, 12, 358, 15, 139, 227, 456, 138, 39, 284, 97, 13, 253, 450],
  [225, 369, 215, 26, 416, 201, 445, 192, 370, 297, 16, 233, 268, 159, 471, 128, 220, 9, 177, 18, 68, 291, 399, 71, 207, 97, 91, 259, 243, 150, 479, 416],
  [257, 406, 299, 333, 44, 61, 188, 146, 354, 393, 349, 408, 475, 140, 129, 63, 17, 141, 23, 421, 16, 190, 219, 310, 80, 180, 485, 463, 280, 34, 119, 52],
  [133, 241, 62, 39, 480, 67, 137, 445, 485, 127, 417, 244, 346, 435, 414, 60, 123, 432, 47, 395, 464, 83, 425, 387, 238, 3, 245, 217, 39, 260, 49, 267],
  [244, 224, 399, 163, 474, 353, 155, 63, 441, 261, 366, 389, 104, 424, 394, 271, 63, 210, 251, 41, 66, 222, 436, 204, 78, 269, 33, 111, 231, 151, 472, 403],
  [318, 325, 142, 261, 1]]

def natCurC12 : List ℕ := List.flatten [
  [476, 110, 252, 101, 241, 296, 477, 220, 443, 385, 449, 282, 407, 89, 377, 34, 482, 41, 281, 211, 153, 273, 338, 388, 276, 438, 331, 205, 217, 31, 94, 471],
  [375, 248, 391, 20, 309, 40, 167, 153, 199, 466, 123, 255, 317, 154, 139, 445, 100, 213, 468, 385, 45, 347, 82, 192, 237, 260, 346, 217, 447, 414, 46, 415],
  [313, 445, 340, 51, 124, 93, 105, 281, 66, 282, 88, 295, 147, 168, 55, 264, 213, 189, 485, 325, 244, 123, 163, 194, 480, 431, 219, 333, 473, 157, 313, 308],
  [437, 130, 466, 482, 218, 183, 377, 410, 75, 222, 486, 195, 405, 1, 361, 82, 336, 234, 26, 69, 428, 255, 242, 12, 241, 164, 96, 84, 129, 143, 19, 444],
  [309, 146, 169, 16, 402, 241, 443, 475, 358, 383, 156, 198, 18, 280, 200, 16, 412, 422, 264, 242, 479, 252, 228, 301, 338, 17, 467, 76, 134, 127, 354, 101],
  [40, 435, 331, 9, 237, 118, 131, 222, 184, 326, 17, 169, 300, 237, 91, 250, 103, 398, 379, 432, 68, 261, 148, 215, 473, 155, 310, 146, 200, 144, 118, 155],
  [0, 251, 265, 261, 334, 228, 127, 372, 426, 277, 183, 220, 265, 378, 120, 129, 438, 235, 289, 55, 124, 373, 385, 158, 160, 107, 222, 138, 392, 156, 249, 337],
  [289, 241, 124, 323, 4, 464, 141, 138, 61, 318, 15, 405, 313, 56, 191, 304, 214, 32, 316, 186, 19, 77, 156, 103, 433, 177, 29, 3, 259, 316, 208, 220],
  [396, 47, 333, 139, 268, 6, 86, 120, 298, 314, 479, 272, 279, 461, 322, 195, 78, 407, 396, 146, 148, 63, 124, 348, 253, 237, 453, 269, 466, 306, 306, 13],
  [216, 214, 59, 204, 75, 147, 427, 341, 378, 149, 261, 17, 194, 56, 106, 155, 43, 277, 321, 142, 342, 91, 216, 467, 304, 212, 101, 418, 136, 389, 61, 257],
  [31, 234, 366, 315, 52, 425, 126, 13, 359, 437, 476, 475, 258, 57, 42, 20, 474, 363, 260, 410, 443, 154, 242, 278, 318, 99, 95, 283, 466, 130, 32, 380],
  [50, 14, 6, 46, 404, 437, 410, 74, 30, 30, 23, 414, 269, 60, 189, 401, 421, 60, 258, 297, 410, 316, 479, 276, 117, 239, 81, 97, 386, 380, 239, 94],
  [371, 95, 227, 34, 350, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC12 : HankelFastNat487.run (mask 5) 20 369 natPrevC11 natCurC11 474 =
    some (natPrevC12, natCurC12, 249) := by decide +kernel

def natPrevC13 : List ℕ := List.flatten [
  [143, 256, 159, 349, 134, 297, 486, 26, 259, 198, 230, 336, 39, 219, 156, 189, 329, 206, 468, 340, 135, 345, 398, 67, 259, 67, 149, 141, 318, 379, 432, 288],
  [315, 135, 451, 231, 180, 141, 126, 15, 336, 483, 28, 115, 165, 356, 172, 204, 12, 293, 467, 483, 460, 223, 298, 476, 477, 31, 345, 247, 5, 145, 255, 304],
  [61, 244, 218, 250, 479, 89, 243, 451, 475, 49, 287, 228, 56, 143, 38, 299, 144, 32, 178, 63, 197, 38, 337, 440, 129, 94, 285, 317, 95, 198, 250, 398],
  [222, 354, 274, 193, 19, 56, 178, 207, 48, 212, 140, 484, 228, 7, 70, 481, 10, 469, 345, 288, 238, 193, 427, 478, 293, 51, 212, 252, 80, 85, 44, 204],
  [81, 287, 397, 106, 301, 283, 319, 236, 424, 139, 194, 37, 77, 187, 360, 310, 317, 39, 24, 312, 117, 73, 294, 320, 281, 48, 36, 60, 35, 187, 79, 403],
  [258, 273, 25, 306, 316, 236, 18, 377, 135, 273, 483, 145, 424, 391, 423, 331, 310, 419, 4, 357, 354, 310, 155, 392, 53, 65, 398, 46, 204, 76, 277, 346],
  [350, 82, 91, 422, 237, 39, 123, 40, 308, 295, 471, 71, 82, 217, 81, 322, 337, 258, 81, 431, 431, 243, 51, 146, 51, 439, 77, 194, 423, 446, 283, 138],
  [482, 150, 299, 316, 224, 11, 254, 292, 288, 192, 44, 230, 347, 30, 236, 314, 141, 372, 407, 416, 161, 205, 122, 41, 344, 9, 262, 40, 413, 199, 33, 91],
  [59, 473, 218, 197, 174, 221, 242, 400, 413, 381, 474, 402, 387, 444, 44, 336, 286, 214, 316, 104, 212, 135, 77, 95, 172, 358, 453, 46, 155, 357, 24, 123],
  [10, 404, 454, 210, 449, 445, 40, 402, 108, 285, 398, 181, 117, 22, 232, 186, 75, 83, 481, 355, 11, 88, 307, 209, 23, 398, 261, 486, 442, 88, 350, 75],
  [389, 352, 34, 465, 225, 136, 121, 308, 187, 58, 170, 46, 24, 422, 283, 321, 237, 484, 406, 294, 216, 52, 338, 483, 285, 371, 189, 202, 233, 87, 1, 9],
  [146, 72, 145, 44, 300, 431, 351, 36, 253, 349, 90, 333, 259, 434, 200, 402, 364, 349, 267, 238, 63, 216, 180, 285, 145, 194, 465, 19, 368, 470, 451, 373],
  [31, 368, 447, 368, 147, 425, 468, 155, 33, 121, 332, 377, 272, 409, 477, 334, 324, 49, 357, 247, 208, 97, 393, 1]]

def natCurC13 : List ℕ := List.flatten [
  [104, 138, 73, 444, 424, 280, 294, 131, 174, 72, 148, 129, 398, 203, 288, 452, 474, 139, 236, 23, 195, 243, 371, 467, 133, 105, 100, 318, 242, 25, 399, 340],
  [460, 396, 273, 103, 33, 292, 252, 248, 205, 126, 60, 91, 99, 77, 380, 278, 251, 320, 146, 474, 271, 111, 113, 436, 141, 136, 154, 100, 433, 416, 226, 117],
  [215, 308, 293, 330, 478, 478, 321, 451, 248, 23, 394, 313, 280, 92, 30, 121, 335, 160, 272, 219, 341, 400, 187, 484, 242, 109, 72, 141, 70, 382, 110, 302],
  [470, 444, 121, 104, 195, 103, 119, 183, 335, 442, 166, 381, 354, 374, 117, 201, 288, 18, 84, 338, 369, 442, 395, 164, 169, 71, 202, 119, 281, 353, 35, 85],
  [14, 127, 23, 13, 34, 266, 368, 108, 133, 119, 95, 240, 298, 152, 151, 297, 11, 332, 406, 436, 448, 296, 320, 143, 137, 199, 109, 381, 479, 400, 481, 172],
  [163, 5, 187, 227, 21, 324, 170, 258, 127, 35, 121, 387, 364, 225, 164, 120, 271, 157, 450, 24, 429, 219, 78, 172, 210, 403, 339, 7, 309, 150, 342, 182],
  [74, 307, 266, 130, 207, 485, 336, 102, 270, 32, 328, 46, 116, 92, 350, 427, 197, 410, 349, 109, 112, 40, 200, 294, 61, 196, 397, 157, 252, 118, 56, 469],
  [23, 462, 482, 324, 316, 23, 313, 264, 462, 316, 459, 424, 2, 277, 38, 384, 412, 466, 218, 48, 114, 289, 339, 400, 308, 198, 98, 116, 99, 316, 215, 241],
  [359, 95, 14, 118, 255, 227, 165, 332, 447, 411, 232, 397, 415, 304, 312, 171, 439, 208, 129, 170, 358, 286, 486, 210, 481, 77, 276, 134, 357, 473, 382, 166],
  [299, 393, 43, 193, 77, 14, 277, 10, 302, 88, 126, 262, 463, 59, 399, 199, 248, 286, 198, 407, 373, 221, 458, 42, 305, 285, 138, 23, 440, 314, 65, 458],
  [360, 286, 295, 280, 71, 275, 28, 177, 288, 463, 96, 303, 120, 390, 397, 295, 445, 470, 359, 408, 280, 361, 171, 2, 227, 183, 272, 46, 132, 56, 412, 232],
  [315, 166, 476, 342, 484, 50, 214, 343, 219, 362, 273, 410, 47, 117, 73, 207, 115, 378, 310, 308, 191, 222, 273, 450, 299, 109, 434, 278, 226, 144, 149, 269],
  [371, 205, 251, 22, 192, 251, 231, 432, 132, 129, 176, 262, 153, 234, 51, 348, 62, 136, 177, 272, 195, 96, 130, 60, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC13 : HankelFastNat487.run (mask 5) 19 389 natPrevC12 natCurC12 249 =
    some (natPrevC13, natCurC13, 447) := by decide +kernel

def natPrevC14 : List ℕ := List.flatten [
  [104, 138, 73, 444, 424, 280, 294, 131, 174, 72, 148, 129, 398, 203, 288, 452, 474, 139, 236, 23, 195, 243, 371, 467, 133, 105, 100, 318, 242, 25, 399, 340],
  [460, 396, 273, 103, 33, 292, 252, 248, 205, 126, 60, 91, 99, 77, 380, 278, 251, 320, 146, 474, 271, 111, 113, 436, 141, 136, 154, 100, 433, 416, 226, 117],
  [215, 308, 293, 330, 478, 478, 321, 451, 248, 23, 394, 313, 280, 92, 30, 121, 335, 160, 272, 219, 341, 400, 187, 484, 242, 109, 72, 141, 70, 382, 110, 302],
  [470, 444, 121, 104, 195, 103, 119, 183, 335, 442, 166, 381, 354, 374, 117, 201, 288, 18, 84, 338, 369, 442, 395, 164, 169, 71, 202, 119, 281, 353, 35, 85],
  [14, 127, 23, 13, 34, 266, 368, 108, 133, 119, 95, 240, 298, 152, 151, 297, 11, 332, 406, 436, 448, 296, 320, 143, 137, 199, 109, 381, 479, 400, 481, 172],
  [163, 5, 187, 227, 21, 324, 170, 258, 127, 35, 121, 387, 364, 225, 164, 120, 271, 157, 450, 24, 429, 219, 78, 172, 210, 403, 339, 7, 309, 150, 342, 182],
  [74, 307, 266, 130, 207, 485, 336, 102, 270, 32, 328, 46, 116, 92, 350, 427, 197, 410, 349, 109, 112, 40, 200, 294, 61, 196, 397, 157, 252, 118, 56, 469],
  [23, 462, 482, 324, 316, 23, 313, 264, 462, 316, 459, 424, 2, 277, 38, 384, 412, 466, 218, 48, 114, 289, 339, 400, 308, 198, 98, 116, 99, 316, 215, 241],
  [359, 95, 14, 118, 255, 227, 165, 332, 447, 411, 232, 397, 415, 304, 312, 171, 439, 208, 129, 170, 358, 286, 486, 210, 481, 77, 276, 134, 357, 473, 382, 166],
  [299, 393, 43, 193, 77, 14, 277, 10, 302, 88, 126, 262, 463, 59, 399, 199, 248, 286, 198, 407, 373, 221, 458, 42, 305, 285, 138, 23, 440, 314, 65, 458],
  [360, 286, 295, 280, 71, 275, 28, 177, 288, 463, 96, 303, 120, 390, 397, 295, 445, 470, 359, 408, 280, 361, 171, 2, 227, 183, 272, 46, 132, 56, 412, 232],
  [315, 166, 476, 342, 484, 50, 214, 343, 219, 362, 273, 410, 47, 117, 73, 207, 115, 378, 310, 308, 191, 222, 273, 450, 299, 109, 434, 278, 226, 144, 149, 269],
  [371, 205, 251, 22, 192, 251, 231, 432, 132, 129, 176, 262, 153, 234, 51, 348, 62, 136, 177, 272, 195, 96, 130, 60, 1]]

def natCurC14 : List ℕ := List.flatten [
  [377, 305, 249, 210, 409, 30, 8, 16, 169, 133, 294, 93, 317, 414, 282, 223, 175, 103, 146, 234, 31, 469, 456, 298, 110, 219, 184, 404, 479, 10, 154, 22],
  [391, 112, 93, 137, 334, 39, 395, 104, 165, 119, 99, 216, 98, 56, 101, 425, 253, 59, 299, 265, 107, 463, 96, 228, 362, 372, 289, 485, 195, 356, 344, 192],
  [180, 209, 486, 287, 126, 106, 201, 260, 164, 263, 257, 356, 482, 482, 175, 227, 269, 362, 155, 97, 69, 57, 231, 5, 159, 363, 83, 4, 235, 248, 252, 169],
  [480, 272, 368, 70, 92, 96, 180, 485, 432, 450, 382, 201, 251, 388, 434, 163, 322, 52, 43, 246, 122, 296, 36, 143, 2, 263, 95, 191, 115, 18, 391, 228],
  [138, 372, 202, 375, 390, 455, 6, 254, 384, 388, 235, 142, 482, 375, 352, 392, 200, 454, 343, 308, 429, 36, 37, 486, 156, 26, 310, 306, 192, 439, 133, 176],
  [76, 248, 286, 81, 424, 135, 55, 345, 86, 406, 79, 311, 14, 459, 249, 191, 63, 258, 364, 257, 216, 263, 468, 23, 414, 474, 474, 484, 220, 83, 458, 187],
  [132, 234, 443, 267, 297, 81, 66, 361, 205, 127, 368, 219, 302, 230, 175, 303, 485, 10, 32, 293, 462, 323, 189, 306, 161, 129, 299, 362, 328, 418, 155, 44],
  [206, 363, 39, 106, 476, 442, 191, 183, 124, 323, 44, 323, 12, 43, 35, 184, 192, 384, 158, 318, 420, 293, 346, 341, 25, 401, 63, 246, 65, 465, 307, 27],
  [103, 288, 222, 305, 336, 0, 177, 284, 486, 272, 120, 475, 203, 262, 445, 139, 276, 173, 32, 429, 34, 435, 23, 349, 43, 304, 49, 41, 434, 178, 134, 0],
  [1, 25, 25, 435, 250, 92, 359, 355, 19, 347, 340, 180, 352, 377, 439, 295, 414, 400, 410, 408, 199, 419, 373, 460, 311, 319, 151, 94, 364, 16, 11, 177],
  [99, 21, 78, 333, 404, 367, 206, 114, 127, 435, 213, 337, 445, 179, 327, 440, 118, 114, 459, 247, 84, 72, 54, 387, 329, 319, 415, 152, 483, 152, 478, 108],
  [279, 428, 477, 324, 287, 14, 189, 85, 100, 53, 383, 418, 341, 69, 403, 386, 101, 20, 240, 219, 374, 401, 57, 159, 6, 51, 39, 212, 427, 56, 143, 306],
  [234, 92, 255, 347, 278, 255, 388, 42, 146, 359, 94, 247, 462, 269, 65, 280, 404, 61, 348, 419, 259, 453, 92, 451, 34, 1]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natBlockC14 : HankelFastNat487.run (mask 5) 1 408 natPrevC13 natCurC13 447 =
    some (natPrevC14, natCurC14, 242) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem natLastC : (HankelFastNat487.run (mask 5) 50 409 natPrevC14 natCurC14 242).isSome = true :=
  by decide +kernel

theorem fastCheckC : (HankelFastNat487.run (mask 5) 450 9 prevNatC curNatC 246).isSome = true :=
  HankelFastNat487.isSome_append (second := 410) natBlockC1
    (HankelFastNat487.isSome_append (second := 370) natBlockC2
    (HankelFastNat487.isSome_append (second := 330) natBlockC3
    (HankelFastNat487.isSome_append (second := 290) natBlockC4
    (HankelFastNat487.isSome_append (second := 250) natBlockC5
    (HankelFastNat487.isSome_append (second := 215) natBlockC6
    (HankelFastNat487.isSome_append (second := 185) natBlockC7
    (HankelFastNat487.isSome_append (second := 158) natBlockC8
    (HankelFastNat487.isSome_append (second := 134) natBlockC9
    (HankelFastNat487.isSome_append (second := 111) natBlockC10
    (HankelFastNat487.isSome_append (second := 90) natBlockC11
    (HankelFastNat487.isSome_append (second := 70) natBlockC12
    (HankelFastNat487.isSome_append (second := 51) natBlockC13
    (HankelFastNat487.isSome_append (second := 50) natBlockC14
    (natLastC))))))))))))))


theorem nonzeroA : ∀ k, 8 ≤ k → k ≤ 459 → (hankel (sequence 3) k).det ≠ 0 :=
  nonzero_from_nat_certificate 3 459 prevNatA curNatA 242
    (initial_checkpoint (sequence 3) (castCoefficients prevNatA) (castCoefficients curNatA) 242
      (det8_ne_zero (sequence 3) inverseA (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      (seed (sequence 3) (castCoefficients prevNatA) 8
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (seed (sequence 3) (castCoefficients curNatA) 9
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)) fastCheckA

theorem nonzeroC : ∀ k, 8 ≤ k → k ≤ 459 → (hankel (sequence 5) k).det ≠ 0 :=
  nonzero_from_nat_certificate 5 459 prevNatC curNatC 246
    (initial_checkpoint (sequence 5) (castCoefficients prevNatC) (castCoefficients curNatC) 246
      (det8_ne_zero (sequence 5) inverseC (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      (seed (sequence 5) (castCoefficients prevNatC) 8
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (seed (sequence 5) (castCoefficients curNatC) 9
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)) fastCheckC


end PrimeSumFast487

namespace PrimeSumMatrix

open HankelRecurrence PrimeSumFast487

private theorem integer_det_ne_zero (k start : ℕ) (hk : k ≤ 459) (hs : start ≤ 5)
    (h : (hankel (sequence start) k).det ≠ 0) : (primeHankel k start).det ≠ 0 := by
  have hmap : (Int.castRingHom (ZMod 487)).mapMatrix (primeHankel k start) =
      hankel (sequence start) k := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    have hbound : 2 * (i.val + j.val) + start < 5000 := by omega
    change (Int.castRingHom (ZMod 487)) (if Nat.Prime (2 * (i.val + j.val) + start) then 1 else 0) =
      (if PrimeMask5000.primeMask5000.testBit (2 * (i.val + j.val) + start) then 1 else 0)
    have hm := PrimeMask5000.primeMask5000_testBit_iff hbound
    by_cases hp : Nat.Prime (2 * (i.val + j.val) + start)
    · rw [if_pos hp, if_pos (hm.mpr hp), map_one]
    · rw [if_neg hp, if_neg (mt hm.mp hp), map_zero]
  intro hz
  apply h
  rw [← hmap, ← RingHom.map_det, hz, map_zero]

theorem a_pos_from_16_through_919 :
    ∀ n : ℕ, 16 ≤ n → n ≤ 919 → 0 < OeisA228552.a n := by
  intro n hl hh
  let k := n / 2
  have hkl : 8 ≤ k := by dsimp [k]; omega
  have hkh : k ≤ 459 := by dsimp [k]; omega
  by_cases hpar : n % 2 = 0
  · have heq : n = 2*k := by dsimp [k]; omega
    rw [heq, prime_sum_sequence_even]
    exact Int.natAbs_pos.mpr (integer_det_ne_zero k 3 hkh (by decide) (nonzeroA k hkl hkh))
  · have heq : n = 2*k+1 := by dsimp [k]; omega
    rw [heq, prime_sum_sequence_odd]
    exact Int.natAbs_pos.mpr (integer_det_ne_zero k 5 hkh (by decide) (nonzeroC k hkl hkh))

end PrimeSumMatrix



theorem OMA.solution : OMA.R_OeisA228552_conjecture_R1.H1 := by
  intro n hlo hhi
  exact PrimeSumMatrix.a_pos_from_16_through_919 n (by omega) (by omega)