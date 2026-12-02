import Mathlib

/-!
# Subset averaging (the "chain rule" of flag algebras)

For a finite ground set `U` and `k ≤ l`, every `k`-subset of `U` lies in exactly
`(|U| - k).choose (l - k)` of the `l`-subsets of `U`. Hence counting a property of
`k`-subsets inside every `l`-subset and summing equals that binomial times the global count.
-/

namespace FlagAlgebra
open Finset

variable {α : Type*} [DecidableEq α]

/-- The number of `l`-subsets of `U` containing a fixed `k`-subset `T ⊆ U`. -/
theorem card_supersets (U T : Finset α) (hT : T ⊆ U) (l : ℕ) (hkl : T.card ≤ l) :
    ((U.powersetCard l).filter (fun S => T ⊆ S)).card = (U.card - T.card).choose (l - T.card) := by
  rw [← card_sdiff_of_subset hT, ← card_powersetCard]
  refine card_bij (fun S _ => S \ T) ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨hSU, hSl⟩, hTS⟩ := hS
    refine ⟨sdiff_subset_sdiff hSU le_rfl, ?_⟩
    rw [card_sdiff_of_subset hTS, hSl]
  · intro S₁ h₁ S₂ h₂ h
    simp only [mem_filter] at h₁ h₂
    rw [← sdiff_union_of_subset h₁.2, ← sdiff_union_of_subset h₂.2, h]
  · intro R hR
    simp only [mem_powersetCard] at hR
    refine ⟨R ∪ T, ?_, ?_⟩
    · simp only [mem_filter, mem_powersetCard]
      have hd : Disjoint R T := by
        rw [disjoint_iff_ne]; intro a ha b hb hab
        subst hab; exact (mem_sdiff.1 (hR.1 ha)).2 hb
      refine ⟨⟨union_subset (hR.1.trans sdiff_subset) hT, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hd, hR.2]; omega
    · ext a; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
      · intro h; exact ⟨Or.inl h, (mem_sdiff.1 (hR.1 h)).2⟩

/-- **Subset averaging.** Summing, over all `l`-subsets `S` of `U`, the number of `k`-subsets
of `S` with property `P` gives `(|U|-k).choose (l-k)` times the number of `k`-subsets of `U`
with property `P`. -/
theorem sum_count_powersetCard (U : Finset α) {k l : ℕ} (hkl : k ≤ l)
    (P : Finset α → Prop) [DecidablePred P] :
    ∑ S ∈ U.powersetCard l, ((S.powersetCard k).filter P).card
      = (U.card - k).choose (l - k) * ((U.powersetCard k).filter P).card := by
  have key : ∀ S ∈ U.powersetCard l, ((S.powersetCard k).filter P).card
      = ∑ T ∈ (U.powersetCard k).filter P, if T ⊆ S then 1 else 0 := by
    intro S hS
    rw [sum_boole, Nat.cast_id]
    congr 1; ext T
    simp only [mem_filter, mem_powersetCard] at hS ⊢
    constructor
    · rintro ⟨⟨hTS, hTk⟩, hP⟩; exact ⟨⟨⟨hTS.trans hS.1, hTk⟩, hP⟩, hTS⟩
    · rintro ⟨⟨⟨_, hTk⟩, hP⟩, hTS⟩; exact ⟨⟨hTS, hTk⟩, hP⟩
  rw [sum_congr rfl key, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  simp only [mem_filter, mem_powersetCard] at hT
  rw [sum_boole, Nat.cast_id, ← hT.1.2]
  exact card_supersets U T hT.1.1 l (hT.1.2 ▸ hkl)

end FlagAlgebra
