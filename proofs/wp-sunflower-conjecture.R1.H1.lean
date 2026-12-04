import OMAReductions.R_wp_sunflower_conjecture_R1

/-! Lift the covering version of the sunflower statement by enumerating the union. -/

-- The case split follows the merged proof by @Oceanswave.
-- Use the ordered enumeration of the union and Finset.filter_map to pull back the family.

open Finset in
theorem OMA.solution : OMA.R_wp_sunflower_conjecture_R1.H1 := by
  intro h r hr
  obtain ⟨C, hC⟩ := h r hr
  refine ⟨max C r, fun k n F uniform large => ?_⟩
  by_cases h0 : k = 0
  · subst k
    have small : F.card ≤ 1 := card_le_one.mpr fun A hA B hB => by
      rw [card_eq_zero.mp (uniform A hA), card_eq_zero.mp (uniform B hB)]
    simpa using not_lt_of_ge small (by simpa using large)
  by_cases h1 : k = 1
  · subst k
    have enough := (le_max_right C r).trans (le_of_lt (by simpa using large))
    obtain ⟨G, subG, sizeG⟩ := exists_subset_card_eq enough
    refine ⟨G, subG, sizeG, ∅, fun A hA B hB diff => ?_⟩
    obtain ⟨a, rfl⟩ := card_eq_one.mp (uniform A (subG hA))
    obtain ⟨b, rfl⟩ := card_eq_one.mp (uniform B (subG hB))
    have hab : a ≠ b := fun he => diff (congrArg singleton he)
    simp [hab]
  let U := F.biUnion id
  have into {A : Finset (Fin n)} (hA : A ∈ F) : A ⊆ U := subset_biUnion_of_mem id hA
  have present := card_pos.mp ((Nat.zero_le _).trans_lt large)
  have ground : 1 ≤ U.card := by
    obtain ⟨A, hA⟩ := present
    have := card_le_card (into hA)
    rw [uniform A hA] at this
    exact (Nat.one_le_iff_ne_zero.mpr h0).trans this
  let emb : Fin U.card ↪ Fin n := (U.orderEmbOfFin rfl).toEmbedding
  have enum : univ.map emb = U := U.map_orderEmbOfFin_univ rfl
  let pull (A : Finset (Fin n)) := univ.filter (fun i => emb i ∈ A)
  have recover {A : Finset (Fin n)} (hA : A ∈ F) : (pull A).map emb = A := by
    change (univ.filter ((· ∈ A) ∘ emb)).map emb = A
    rw [← filter_map, enum, filter_mem_eq_inter, inter_eq_right.mpr (into hA)]
  let family := F.image pull
  have size : family.card = F.card := card_image_of_injOn fun A hA B hB e => by
    rw [← recover hA, ← recover hB, e]
  have uniform' : ∀ A ∈ family, A.card = k := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    rw [← card_map emb, recover hB, uniform B hB]
  have cover : family.biUnion id = univ := univ_subset_iff.mp fun i _ => by
    have hi : emb i ∈ U := U.orderEmbOfFin_mem rfl i
    obtain ⟨A, hA, hiA⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨pull A, mem_image_of_mem pull hA, by simpa [pull] using hiA⟩
  have large' : C ^ k < family.card := by
    rw [size]
    exact (Nat.pow_le_pow_left (le_max_left C r) k).trans_lt large
  obtain ⟨G, subG, sizeG, core, eqCore⟩ :=
    hC k U.card (by omega) ground family uniform' cover large'
  let lift : Finset (Fin U.card) ↪ Finset (Fin n) := ⟨map emb, map_injective emb⟩
  refine ⟨G.map lift, ?_, by simpa using sizeG, core.map emb, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hA
    obtain ⟨D, hD, rfl⟩ := mem_image.mp (subG hB)
    change (pull D).map emb ∈ F
    rwa [recover hD]
  · intro A hA B hB neq
    obtain ⟨A', hA', rfl⟩ := mem_map.mp hA
    obtain ⟨B', hB', rfl⟩ := mem_map.mp hB
    change A'.map emb ∩ B'.map emb = core.map emb
    rw [← map_inter, eqCore A' hA' B' hB' (ne_of_apply_ne lift neq)]
