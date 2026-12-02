import Mathlib

/-!
# Finite positivity (the Cauchy–Schwarz step of flag algebras)

Roots `θ` range over a finite set `Θ`; each root has a ground set `U θ` of free vertices, and a
flag `F` is a property `P F θ S` of `m`-subsets `S ⊆ U θ`. The rooted count is
`cnt P θ = #{S ⊆ U θ, |S| = m, P F θ S}`.

Squaring a weighted sum of rooted counts and summing over roots is nonnegative. Expanding,
the product of two rooted counts splits into pairs of *disjoint* extensions (which is what a
flag-algebra product records) and *overlapping* ones, whose number is bounded explicitly.
-/

namespace FlagAlgebra
open Finset

variable {ι α κ : Type*} [DecidableEq α]

/-- Rooted count of a flag: `m`-subsets of the free vertices satisfying the flag property. -/
def cnt (U : ι → Finset α) (m : ℕ) (P : ι → Finset α → Prop) [∀ θ, DecidablePred (P θ)]
    (θ : ι) : ℕ :=
  (((U θ).powersetCard m).filter (P θ)).card

/-- Pairs of extensions, split by whether they are disjoint. -/
def pairs (U : ι → Finset α) (m : ℕ) (P Q : ι → Finset α → Prop)
    [∀ θ, DecidablePred (P θ)] [∀ θ, DecidablePred (Q θ)] (θ : ι) :
    Finset (Finset α × Finset α) :=
  (((U θ).powersetCard m).filter (P θ)) ×ˢ (((U θ).powersetCard m).filter (Q θ))

theorem cnt_mul_cnt (U : ι → Finset α) (m : ℕ) (P Q : ι → Finset α → Prop)
    [∀ θ, DecidablePred (P θ)] [∀ θ, DecidablePred (Q θ)] (θ : ι) :
    cnt U m P θ * cnt U m Q θ
      = ((pairs U m P Q θ).filter (fun p => Disjoint p.1 p.2)).card
        + ((pairs U m P Q θ).filter (fun p => ¬ Disjoint p.1 p.2)).card := by
  rw [card_filter_add_card_filter_not, pairs, card_product]; rfl

/-- Overlapping pairs of `m`-subsets of an `N`-set number at most `C(N,m) · m · C(N-1,m-1)`. -/
theorem card_overlap_le (W : Finset α) (m : ℕ) :
    (((W.powersetCard m) ×ˢ (W.powersetCard m)).filter (fun p => ¬ Disjoint p.1 p.2)).card
      ≤ W.card.choose m * (m * (W.card - 1).choose (m - 1)) := by
  classical
  -- each overlapping pair is (S, T) with some x ∈ S ∩ T; T = insert x T' with T' ⊆ W.erase x
  have hsub : ((W.powersetCard m ×ˢ W.powersetCard m).filter (fun p => ¬ Disjoint p.1 p.2))
      ⊆ (W.powersetCard m).biUnion (fun S => S.biUnion (fun x =>
          (((W.erase x).powersetCard (m - 1)).image (insert x)).image (fun T => (S, T)))) := by
    intro p hp
    simp only [mem_filter, mem_product, mem_powersetCard] at hp
    obtain ⟨⟨⟨hS, hSm⟩, ⟨hT, hTm⟩⟩, hd⟩ := hp
    obtain ⟨x, hxS, hxT⟩ := not_disjoint_iff.1 hd
    simp only [mem_biUnion, mem_image, mem_powersetCard]
    refine ⟨p.1, ⟨hS, hSm⟩, x, hxS, insert x (p.2.erase x), ⟨p.2.erase x, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact erase_subset_erase x hT
    · rw [card_erase_of_mem hxT, hTm]
    · rw [insert_erase hxT]
  refine (card_le_card hsub).trans ?_
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul, ← card_powersetCard m W]
  refine sum_le_card_nsmul _ _ _ fun S hS => ?_
  rw [mem_powersetCard] at hS
  refine card_biUnion_le.trans ?_
  rw [← hS.2, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  refine card_image_le.trans (card_image_le.trans ?_)
  rw [card_powersetCard, card_erase_of_mem (hS.1 hx)]

/-- **Finite positivity.** For real weights `a` on finitely many flags, the quadratic form in the
disjoint-pair counts is bounded below by minus the overlap error. -/
theorem positivity [Fintype κ] (Θ : Finset ι) (U : ι → Finset α) (m : ℕ)
    (P : κ → ι → Finset α → Prop) [∀ F θ, DecidablePred (P F θ)] (a : κ → ℝ) :
    0 ≤ ∑ F, ∑ F', a F * a F' * ∑ θ ∈ Θ,
          (((pairs U m (P F) (P F') θ).filter (fun p => Disjoint p.1 p.2)).card : ℝ)
      + ∑ F, ∑ F', |a F * a F'| * ∑ θ ∈ Θ,
          (((pairs U m (P F) (P F') θ).filter (fun p => ¬ Disjoint p.1 p.2)).card : ℝ) := by
  have hsq : 0 ≤ ∑ θ ∈ Θ, (∑ F, a F * (cnt U m (P F) θ : ℝ)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have expand : ∑ θ ∈ Θ, (∑ F, a F * (cnt U m (P F) θ : ℝ)) ^ 2
      = ∑ F, ∑ F', a F * a F' * ∑ θ ∈ Θ,
          ((((pairs U m (P F) (P F') θ).filter (fun p => Disjoint p.1 p.2)).card : ℝ)
          + (((pairs U m (P F) (P F') θ).filter (fun p => ¬ Disjoint p.1 p.2)).card : ℝ)) := by
    have pt : ∀ θ, (∑ F, a F * (cnt U m (P F) θ : ℝ)) ^ 2
        = ∑ F, ∑ F', a F * a F' * ((cnt U m (P F) θ : ℝ) * cnt U m (P F') θ) := by
      intro θ
      rw [pow_two, sum_mul]
      refine sum_congr rfl fun F _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun F' _ => by ring
    rw [sum_congr rfl fun θ _ => pt θ, sum_comm]
    refine sum_congr rfl fun F _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun F' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun θ _ => ?_
    rw [← Nat.cast_add, ← cnt_mul_cnt, Nat.cast_mul]
  rw [expand] at hsq
  simp only [sum_add_distrib, mul_add] at hsq
  have hO : ∑ F, ∑ F', a F * a F' * ∑ θ ∈ Θ,
        (((pairs U m (P F) (P F') θ).filter (fun p => ¬ Disjoint p.1 p.2)).card : ℝ)
      ≤ ∑ F, ∑ F', |a F * a F'| * ∑ θ ∈ Θ,
        (((pairs U m (P F) (P F') θ).filter (fun p => ¬ Disjoint p.1 p.2)).card : ℝ) :=
    sum_le_sum fun F _ => sum_le_sum fun F' _ =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  linarith

end FlagAlgebra
