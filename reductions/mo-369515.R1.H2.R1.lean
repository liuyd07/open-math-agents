import OMAReductions.R_mo_369515_R1

-- Reduction mo-369515.R1.H2.R1 of step mo-369515.R1.H2
-- Credit: @liuyd07

namespace OMA.R_mo_369515_R1_H2_R1

open Polynomial UniqueFactorizationMonoid
noncomputable section

private theorem base_card : ({X, X - 1, X - 3, X - 7} : Finset ℚ[X]).card = 4 := by
  classical
  have hne (a b : ℚ) (h : a ≠ b) : X - Polynomial.C a ≠ X - Polynomial.C b := by
    intro he
    have hev := congrArg (Polynomial.eval (0 : ℚ)) he
    simp at hev
    exact h hev
  have h0 : (X : ℚ[X]) ≠ X - 1 := by simpa using hne 0 1 (by norm_num)
  have h1 : (X : ℚ[X]) ≠ X - 3 := by simpa [map_ofNat] using hne 0 3 (by norm_num)
  have h2 : (X : ℚ[X]) ≠ X - 7 := by simpa [map_ofNat] using hne 0 7 (by norm_num)
  have h3 : (X : ℚ[X]) - 1 ≠ X - 3 := by simp
  have h4 : (X : ℚ[X]) - 1 ≠ X - 7 := by simp
  have h5 : (X : ℚ[X]) - 3 ≠ X - 7 := by simp
  simp [Finset.card_insert_of_notMem, h0, h1, h2, h3, h4, h5]

private theorem base_bounds {p : ℚ[X]} (hp : p ∈ ({X, X - 1, X - 3, X - 7} : Finset ℚ[X])) :
    0 ≤ -p.nextCoeff ∧ -p.nextCoeff ≤ 7 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num [Polynomial.nextCoeff]
  · have h := nextCoeff_X_sub_C (1 : ℚ)
    rw [map_one] at h
    norm_num [h]
  · have h := nextCoeff_X_sub_C (3 : ℚ)
    rw [map_ofNat] at h
    norm_num [h]
  · have h := nextCoeff_X_sub_C (7 : ℚ)
    rw [map_ofNat] at h
    norm_num [h]

private theorem plus_strict :
    StrictMono (fun m : ℕ => 2 * ((m : ℚ) + 1) + (Nat.fib (2 * m + 2) : ℚ)) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have hf : (Nat.fib (2 * m + 2) : ℚ) ≤ Nat.fib (2 * (m + 1) + 2) := by
    exact_mod_cast Nat.fib_mono (show 2 * m + 2 ≤ 2 * (m + 1) + 2 by omega)
  simp only [Nat.cast_add, Nat.cast_one] at *
  linarith

private theorem minus_strict :
    StrictAnti (fun m : ℕ => 2 * ((m + 2 : ℕ) : ℚ) + 1 - (Nat.fib (2 * (m + 2) + 2) : ℚ)) := by
  apply strictAnti_nat_of_succ_lt
  intro r
  let m := r + 2
  have hrec : Nat.fib (2 * (m + 1) + 2) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, Nat.fib_add_two]
  have hlow : 2 < Nat.fib (2 * m + 3) :=
    (show 2 < Nat.fib 4 by decide).trans_le (Nat.fib_mono (show 4 ≤ 2 * m + 3 by dsimp [m]; omega))
  have hrecQ : (Nat.fib (2 * (m + 1) + 2) : ℚ) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
    exact_mod_cast hrec
  have hlowQ : (2 : ℚ) < Nat.fib (2 * m + 3) := by exact_mod_cast hlow
  change 2 * ((r + 1 + 2 : ℕ) : ℚ) + 1 - (Nat.fib (2 * (r + 1 + 2) + 2) : ℚ) <
    2 * (m : ℚ) + 1 - Nat.fib (2 * m + 2)
  rw [show r + 1 + 2 = m + 1 by dsimp [m]]
  simp only [Nat.cast_add, Nat.cast_one]
  linarith only [hrecQ, hlowQ]

private theorem residual_count (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) (p q : ℕ → ℚ[X])
    (hp : ∀ m ≥ 2, -(p m).nextCoeff = 2 * ((m : ℚ) + 1) + Nat.fib (2 * m + 2))
    (hq : ∀ m ≥ 2, -(q m).nextCoeff = 2 * (m : ℚ) + 1 - Nat.fib (2 * m + 2)) :
    (({X, X - 1, X - 3, X - 7} : Finset ℚ[X]) ∪
      ((Finset.Icc 2 (n / 2)).image p ∪ (Finset.Icc 2 (n / 2)).image q)).card = n + 1 := by
  classical
  let large := Finset.Icc 2 (n / 2)
  have hpeq : Set.InjOn p ↑large := by
    intro a ha b hb h
    apply plus_strict.injective
    change 2 * ((a : ℚ) + 1) + (Nat.fib (2 * a + 2) : ℚ) =
      2 * ((b : ℚ) + 1) + (Nat.fib (2 * b + 2) : ℚ)
    rw [← hp a (Finset.mem_Icc.mp ha).1, ← hp b (Finset.mem_Icc.mp hb).1, h]
  have hqeq : Set.InjOn q ↑large := by
    intro a ha b hb h
    have hl := (Finset.mem_Icc.mp ha).1
    have hr := (Finset.mem_Icc.mp hb).1
    have he := congrArg (fun f : ℚ[X] => -f.nextCoeff) h
    rw [hq a hl, hq b hr] at he
    have hi := minus_strict.injective (by
      change 2 * ((a - 2 + 2 : ℕ) : ℚ) + 1 - (Nat.fib (2 * (a - 2 + 2) + 2) : ℚ) =
        2 * ((b - 2 + 2 : ℕ) : ℚ) + 1 - (Nat.fib (2 * (b - 2 + 2) + 2) : ℚ)
      simpa only [Nat.sub_add_cancel hl, Nat.sub_add_cancel hr] using he)
    omega
  have hpl (m : ℕ) (hm : m ∈ large) : 14 ≤ -(p m).nextCoeff := by
    have h2 := (Finset.mem_Icc.mp hm).1
    rw [hp m h2]
    have hh := plus_strict.monotone h2
    change 2 * ((2 : ℚ) + 1) + (Nat.fib 6 : ℚ) ≤
      2 * ((m : ℚ) + 1) + (Nat.fib (2 * m + 2) : ℚ) at hh
    norm_num [show Nat.fib 6 = 8 by decide] at hh
    linarith only [hh]
  have hqu (m : ℕ) (hm : m ∈ large) : -(q m).nextCoeff ≤ -3 := by
    have h2 := (Finset.mem_Icc.mp hm).1
    rw [hq m h2]
    have hh := minus_strict.antitone (Nat.zero_le (m - 2))
    change 2 * ((m - 2 + 2 : ℕ) : ℚ) + 1 - (Nat.fib (2 * (m - 2 + 2) + 2) : ℚ) ≤
      2 * (2 : ℚ) + 1 - (Nat.fib 6 : ℚ) at hh
    rw [Nat.sub_add_cancel h2, show Nat.fib 6 = 8 by decide] at hh
    norm_num at hh
    linarith only [hh]
  have hdisj : Disjoint (large.image p) (large.image q) := by
    rw [Finset.disjoint_left]
    intro f hpf hqf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpf
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hqf
    have hP := hpl a ha
    have hQ := hqu b hb
    rw [he] at hQ
    linarith
  have hbase : Disjoint ({X, X - 1, X - 3, X - 7} : Finset ℚ[X]) (large.image p ∪ large.image q) := by
    rw [Finset.disjoint_left]
    intro f hf hlarge
    obtain ⟨h0, h7⟩ := base_bounds hf
    rcases Finset.mem_union.mp hlarge with hp' | hq'
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp'
      linarith [hpl m hm]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq'
      linarith [hqu m hm]
  change (({X, X - 1, X - 3, X - 7} : Finset ℚ[X]) ∪ (large.image p ∪ large.image q)).card = n + 1
  rw [Finset.card_union_of_disjoint hbase, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hpeq, Finset.card_image_of_injOn hqeq, base_card]
  simp only [large, Nat.card_Icc]
  have hodd := Nat.odd_iff.mp hn
  omega

/-- Primitive rank subspaces and reversal give the two Pascal factors in each odd degree. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n →
    let p := fun m : ℕ =>
      let a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
        (j.val.choose i.val : ℚ) + ((2 * m + 1 - j.val).choose (2 * m + 1 - i.val) : ℚ)
      let b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
        ((2 * m + 1 - j.val).choose i.val : ℚ) + (j.val.choose (2 * m + 1 - i.val) : ℚ)
      let f := (a + b).charpoly
      f.divByMonic (X ^ f.rootMultiplicity 0)
    let q := fun m : ℕ =>
      let a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
        (j.val.choose i.val : ℚ) + ((2 * m + 1 - j.val).choose (2 * m + 1 - i.val) : ℚ)
      let b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
        ((2 * m + 1 - j.val).choose i.val : ℚ) + (j.val.choose (2 * m + 1 - i.val) : ℚ)
      let f := (a - b).charpoly
      (f.divByMonic (X ^ f.rootMultiplicity 0)).divByMonic (X - 1)
    (normalizedFactors (OMA.S_mo_369515.M n).charpoly).toFinset =
      ({X, X - 1, X - 3, X - 7} : Finset ℚ[X]) ∪
      (Finset.Icc 2 (n / 2)).biUnion (fun m =>
        (normalizedFactors (p m)).toFinset ∪ (normalizedFactors (q m)).toFinset)

/-- Irreducibility of the positive reversal block after removing its zero root. -/
def H2 : Prop :=
  let p := fun m : ℕ =>
    let a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      (j.val.choose i.val : ℚ) + ((2 * m + 1 - j.val).choose (2 * m + 1 - i.val) : ℚ)
    let b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      ((2 * m + 1 - j.val).choose i.val : ℚ) + (j.val.choose (2 * m + 1 - i.val) : ℚ)
    let f := (a + b).charpoly
    f.divByMonic (X ^ f.rootMultiplicity 0)
  ∀ m : ℕ, 2 ≤ m →
    (p m).Monic ∧ Irreducible (p m) ∧ -(p m).nextCoeff = 2 * ((m : ℚ) + 1) + Nat.fib (2 * m + 2)

/-- Irreducibility of the negative reversal block after removing its zero and unit roots. -/
def H3 : Prop :=
  let q := fun m : ℕ =>
    let a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      (j.val.choose i.val : ℚ) + ((2 * m + 1 - j.val).choose (2 * m + 1 - i.val) : ℚ)
    let b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      ((2 * m + 1 - j.val).choose i.val : ℚ) + (j.val.choose (2 * m + 1 - i.val) : ℚ)
    let f := (a - b).charpoly
    (f.divByMonic (X ^ f.rootMultiplicity 0)).divByMonic (X - 1)
  ∀ m : ℕ, 2 ≤ m →
    (q m).Monic ∧ Irreducible (q m) ∧ -(q m).nextCoeff = 2 * (m : ℚ) + 1 - Nat.fib (2 * m + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_369515_R1.H2 := by
  classical
  intro h1 h2 h3 n hn hnOdd
  let p := fun m : ℕ =>
    let a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      (j.val.choose i.val : ℚ) + ((2 * m + 1 - j.val).choose (2 * m + 1 - i.val) : ℚ)
    let b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      ((2 * m + 1 - j.val).choose i.val : ℚ) + (j.val.choose (2 * m + 1 - i.val) : ℚ)
    let f := (a + b).charpoly
    f.divByMonic (X ^ f.rootMultiplicity 0)
  let q := fun m : ℕ =>
    let a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      (j.val.choose i.val : ℚ) + ((2 * m + 1 - j.val).choose (2 * m + 1 - i.val) : ℚ)
    let b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
      ((2 * m + 1 - j.val).choose i.val : ℚ) + (j.val.choose (2 * m + 1 - i.val) : ℚ)
    let f := (a - b).charpoly
    (f.divByMonic (X ^ f.rootMultiplicity 0)).divByMonic (X - 1)
  let large := Finset.Icc 2 (n / 2)
  have h2' (m : ℕ) (hm : 2 ≤ m) :
      (p m).Monic ∧ Irreducible (p m) ∧ -(p m).nextCoeff = 2 * ((m : ℚ) + 1) + Nat.fib (2 * m + 2) :=
    h2 m hm
  have h3' (m : ℕ) (hm : 2 ≤ m) :
      (q m).Monic ∧ Irreducible (q m) ∧ -(q m).nextCoeff = 2 * (m : ℚ) + 1 - Nat.fib (2 * m + 2) :=
    h3 m hm
  have hp (m : ℕ) (hm : m ∈ large) : (normalizedFactors (p m)).toFinset = {p m} := by
    obtain ⟨hmonic, hirr, _⟩ := h2' m (Finset.mem_Icc.mp hm).1
    rw [normalizedFactors_irreducible hirr, hmonic.normalize_eq_self]
    rfl
  have hq (m : ℕ) (hm : m ∈ large) : (normalizedFactors (q m)).toFinset = {q m} := by
    obtain ⟨hmonic, hirr, _⟩ := h3' m (Finset.mem_Icc.mp hm).1
    rw [normalizedFactors_irreducible hirr, hmonic.normalize_eq_self]
    rfl
  have hs : large.biUnion (fun m => (normalizedFactors (p m)).toFinset ∪ (normalizedFactors (q m)).toFinset) =
      large.image p ∪ large.image q := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, hf⟩
      rw [hp m hm, hq m hm] at hf
      rcases hf with hf | hf
      · exact Or.inl ⟨m, hm, (Finset.mem_singleton.mp hf).symm⟩
      · exact Or.inr ⟨m, hm, (Finset.mem_singleton.mp hf).symm⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · refine ⟨m, hm, Or.inl ?_⟩
        rw [hp m hm]
        exact Finset.mem_singleton_self _
      · refine ⟨m, hm, Or.inr ?_⟩
        rw [hq m hm]
        exact Finset.mem_singleton_self _
  have hall := h1 n hn hnOdd
  change (normalizedFactors (OMA.S_mo_369515.M n).charpoly).toFinset =
    ({X, X - 1, X - 3, X - 7} : Finset ℚ[X]) ∪
      large.biUnion (fun m => (normalizedFactors (p m)).toFinset ∪ (normalizedFactors (q m)).toFinset) at hall
  rw [hall, hs]
  exact residual_count n hnOdd hn p q (fun m hm => (h2' m hm).2.2) (fun m hm => (h3' m hm).2.2)

end

end OMA.R_mo_369515_R1_H2_R1
