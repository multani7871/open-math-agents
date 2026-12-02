import Mathlib
import FlagAlgebra.Averaging

/-!
# Flag products and induced densities

* `disjoint_pairs_eq`: pairs of disjoint `m`-extensions correspond to `2m`-sets `R` with a
  split `S ⊔ (R \ S)`. This turns the disjoint-pair term of `positivity` into a count over
  `2m`-subsets, i.e. a linear combination of densities of larger (merged) flags.
* `indCount`: induced copies of a fixed graph `H` on `Fin k` in `G`, counted by vertex sets.
* `chain_rule`: the chain rule `p(H;G) = Σ_K p(H;K) p(K;G)` in count form, for any finite
  family of representative graphs on `l` vertices covering every induced `l`-subgraph.
-/

namespace FlagAlgebra
open Finset

section Pairs
variable {α : Type*} [DecidableEq α]

theorem disjoint_pairs_eq (W : Finset α) (m : ℕ) (P Q : Finset α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (((W.powersetCard m).filter P ×ˢ (W.powersetCard m).filter Q).filter
        (fun p => Disjoint p.1 p.2)).card
      = ∑ R ∈ W.powersetCard (2 * m),
          ((R.powersetCard m).filter (fun S => P S ∧ Q (R \ S))).card := by
  rw [← card_sigma]
  symm
  refine card_nbij' (fun x => (x.2, x.1 \ x.2)) (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨R, S⟩ h
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_filter, mem_product] at h ⊢
    obtain ⟨⟨hRW, hR⟩, ⟨hSR, hS⟩, hP, hQ⟩ := h
    refine ⟨⟨⟨⟨hSR.trans hRW, hS⟩, hP⟩, ⟨sdiff_subset.trans hRW, ?_⟩, hQ⟩, disjoint_sdiff⟩
    rw [card_sdiff_of_subset hSR, hR, hS]; omega
  · rintro ⟨S, T⟩ h
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_filter, mem_product] at h ⊢
    obtain ⟨⟨⟨⟨hSW, hS⟩, hP⟩, ⟨hTW, hT⟩, hQ⟩, hd⟩ := h
    refine ⟨⟨union_subset hSW hTW, ?_⟩, ⟨subset_union_left, hS⟩, hP, ?_⟩
    · rw [card_union_of_disjoint hd, hS, hT]; omega
    · rwa [union_sdiff_cancel_left hd]
  · rintro ⟨R, S⟩ h
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_filter] at h
    simp [union_sdiff_of_subset h.2.1.1]
  · rintro ⟨S, T⟩ h
    simp only [mem_coe, mem_filter] at h
    simp [union_sdiff_cancel_left h.2]

end Pairs

section Induced
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f` is an induced embedding of `H` into `G`. -/
def IsIndEmb (G : SimpleGraph V) {k : ℕ} (H : SimpleGraph (Fin k)) (f : Fin k → V) : Prop :=
  Function.Injective f ∧ ∀ i j, (G.Adj (f i) (f j) ↔ H.Adj i j)

open Classical in
/-- Induced embeddings of `H` into `G` with image inside `U` (labelled induced copies). -/
noncomputable def embCount (G : SimpleGraph V) {k : ℕ} (H : SimpleGraph (Fin k))
    (U : Finset V) : ℕ :=
  (univ.filter (fun f : Fin k → V => (∀ i, f i ∈ U) ∧ IsIndEmb G H f)).card

/-- Summing embedding counts over all `l`-subsets. -/
theorem sum_embCount (G : SimpleGraph V) {k l : ℕ} (hkl : k ≤ l) (H : SimpleGraph (Fin k)) :
    ∑ S ∈ (univ : Finset V).powersetCard l, embCount G H S
      = (Fintype.card V - k).choose (l - k) * embCount G H univ := by
  classical
  unfold embCount
  simp only [mem_univ, implies_true, true_and]
  have : ∀ S ∈ (univ : Finset V).powersetCard l,
      (univ.filter (fun f : Fin k → V => (∀ i, f i ∈ S) ∧ IsIndEmb G H f)).card
      = ∑ f ∈ univ.filter (IsIndEmb G H), if univ.image f ⊆ S then 1 else 0 := by
    intro S _
    rw [sum_boole, Nat.cast_id, filter_filter]
    congr 1; ext f
    simp only [mem_filter, mem_univ, true_and, image_subset_iff]
    tauto
  rw [sum_congr rfl this, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f hf => ?_
  rw [mem_filter] at hf
  rw [sum_boole, Nat.cast_id]
  have hk : (univ.image f).card = k := by
    rw [card_image_of_injective _ hf.2.1, card_univ, Fintype.card_fin]
  have := card_supersets univ (univ.image f) (subset_univ _) l (by rw [hk]; exact hkl)
  rwa [hk, card_univ] at this

/-- Embedding counts transfer along an isomorphism of an induced subgraph. -/
theorem embCount_iso (G : SimpleGraph V) {k l : ℕ} (H : SimpleGraph (Fin k))
    (K : SimpleGraph (Fin l)) (S : Finset V) (e : G.induce (S : Set V) ≃g K) :
    embCount G H S = embCount K H univ := by
  classical
  unfold embCount
  simp only [mem_univ, implies_true, true_and]
  refine card_bij' (fun f hf => fun i => e ⟨f i, (mem_filter.1 hf).2.1 i⟩)
    (fun g _ => fun i => ((e.symm (g i)).1 : V)) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨-, hS, hinj, hadj⟩ := mem_filter.1 hf
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun i j h => hinj (by simpa using congrArg Subtype.val (e.injective h)), fun i j => ?_⟩
    rw [e.map_adj_iff]; exact hadj i j
  · intro g hg
    obtain ⟨-, hinj, hadj⟩ := mem_filter.1 hg
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun i => (e.symm (g i)).2, fun i j h => hinj ?_, fun i j => ?_⟩
    · exact e.symm.injective (Subtype.ext h)
    · rw [← hadj i j, ← e.symm.map_adj_iff]; rfl
  · intro f hf; funext i; simp
  · intro g hg; funext i; simp

open Classical in
/-- **Chain rule** (count form). If every `l`-subset of `G` induces a graph isomorphic to
exactly one of the representatives `Ks j`, then
`C(n-k, l-k) · emb(H, G) = Σ_j emb(H, Ks j) · #{S : G[S] ≅ Ks j}`. -/
theorem chain_rule (G : SimpleGraph V) {k l : ℕ} (hkl : k ≤ l) (H : SimpleGraph (Fin k))
    {ι : Type*} [Fintype ι] (Ks : ι → SimpleGraph (Fin l))
    (cover : ∀ S : Finset V, S.card = l → ∃! j, Nonempty (G.induce (S : Set V) ≃g Ks j)) :
    (Fintype.card V - k).choose (l - k) * embCount G H univ
      = ∑ j, embCount (Ks j) H univ *
          ((univ : Finset V).powersetCard l |>.filter
            (fun S : Finset V => Nonempty (G.induce (S : Set V) ≃g Ks j))).card := by
  rw [← sum_embCount G hkl H]
  have : ∀ S ∈ (univ : Finset V).powersetCard l, embCount G H S
      = ∑ j, if Nonempty (G.induce (S : Set V) ≃g Ks j) then embCount (Ks j) H univ else 0 := by
    intro S hS
    obtain ⟨j, ⟨e⟩, hu⟩ := cover S (mem_powersetCard.1 hS).2
    rw [sum_eq_single j]
    · rw [if_pos ⟨e⟩]; exact embCount_iso G H _ S e
    · intro b _ hb; rw [if_neg]; exact fun h => hb (hu b h)
    · simp
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

end Induced
end FlagAlgebra
