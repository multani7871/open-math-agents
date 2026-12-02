import Mathlib

/-!
# Bipartization number and the blow-up identity

`mono G c` counts ordered adjacent pairs that a 2-colouring `c` leaves monochromatic
(twice the number of edges that must be deleted for `c` to be proper), and `bip2 G` is its
minimum over all colourings, i.e. `2 β(G)`. The blow-up `G[t]` replaces each vertex by an
independent set of size `t`. We prove `bip2 (G[t]) = t^2 * bip2 G` for `t > 0`.
-/

namespace FlagAlgebra
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered adjacent pairs left monochromatic by the colouring `c`. -/
def mono (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : ℕ :=
  ∑ v, ∑ w, if G.Adj v w ∧ c v = c w then 1 else 0

/-- Twice the bipartization number: the least `mono G c` over all 2-colourings. -/
def bip2 (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  univ.inf' univ_nonempty (mono G)

/-- The blow-up of `G`: each vertex becomes an independent set of size `t`. -/
abbrev blowup (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) :=
  G.comap Prod.fst

/-- Summing a function of the first coordinates over pairs of blown-up vertices. -/
theorem sum_sum_fst {M : Type*} [AddCommMonoid M] (t : ℕ) (F : V → V → M) :
    ∑ p : V × Fin t, ∑ q : V × Fin t, F p.1 q.1 = t ^ 2 • ∑ v, ∑ w, F v w := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, smul_sum, pow_two,
    mul_smul]

theorem bip2_le (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : bip2 G ≤ mono G c :=
  inf'_le _ (mem_univ c)

theorem exists_bip2 (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ c, mono G c = bip2 G := by
  obtain ⟨c, -, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := V → Bool)) (mono G)
  exact ⟨c, h.symm⟩

/-- Lifting a colouring of `G` to `G[t]` multiplies the monochromatic count by `t^2`. -/
theorem mono_blowup_lift (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (c : V → Bool) :
    mono (blowup G t) (fun p => c p.1) = t ^ 2 * mono G c := by
  unfold mono
  exact (sum_sum_fst t (fun v w => if G.Adj v w ∧ c v = c w then 1 else 0)).trans (smul_eq_mul _ _)

/-- Functions `V → Fin t` taking prescribed values at two distinct points. -/
theorem card_fiber_two {v w : V} (hvw : v ≠ w) (t : ℕ) (i j : Fin t) :
    (univ.filter (fun f : V → Fin t => f v = i ∧ f w = j)).card
      = t ^ (Fintype.card V - 2) := by
  classical
  let s : V → Finset (Fin t) := fun x => if x = v then {i} else if x = w then {j} else univ
  have hs : univ.filter (fun f : V → Fin t => f v = i ∧ f w = j) = Fintype.piFinset s := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, s]
    constructor
    · rintro ⟨hv, hw⟩ x
      by_cases h1 : x = v
      · subst h1; simp [hv]
      · by_cases h2 : x = w
        · subst h2; simp [h1, hw]
        · simp [h1, h2]
    · intro h
      exact ⟨by simpa [s] using h v, by simpa [s, hvw.symm] using h w⟩
  rw [hs, Fintype.card_piFinset]
  have hc : ∀ x, (s x).card = if x = v ∨ x = w then 1 else t := by
    intro x; by_cases h1 : x = v
    · simp [s, h1]
    · by_cases h2 : x = w
      · subst h2; simp [s, h1]
      · simp [s, h1, h2]
  simp only [hc]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have h2 : (univ.filter (fun x : V => x = v ∨ x = w)).card = 2 := by
    rw [show univ.filter (fun x : V => x = v ∨ x = w) = {v, w} by ext; simp]
    exact card_pair hvw
  have := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x : V => x = v ∨ x = w)
  rw [card_univ] at this
  omega

/-- Averaging a function of two distinct coordinates over all `f : V → Fin t`. -/
theorem sum_pi_two {v w : V} (hvw : v ≠ w) (t : ℕ) (g : Fin t → Fin t → ℕ) :
    ∑ f : V → Fin t, g (f v) (f w) = t ^ (Fintype.card V - 2) * ∑ i, ∑ j, g i j := by
  have : ∀ f : V → Fin t, g (f v) (f w)
      = ∑ i, ∑ j, if f v = i ∧ f w = j then g i j else 0 := by
    intro f
    rw [sum_eq_single (f v), sum_eq_single (f w)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb; apply sum_eq_zero; intro c _; simp [Ne.symm hb]
    · simp
  rw [sum_congr rfl fun f _ => this f, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, card_fiber_two hvw, smul_eq_mul, mul_comm]

/-- Averaging the monochromatic count over all transversal copies of `G` in `G[t]`. -/
theorem sum_mono_transversal (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (c : V × Fin t → Bool) :
    ∑ f : V → Fin t, mono G (fun v => c (v, f v))
      = t ^ (Fintype.card V - 2) * mono (blowup G t) c := by
  unfold mono
  rw [sum_comm]
  have hrhs : ∑ p : V × Fin t, ∑ q : V × Fin t,
      (if (blowup G t).Adj p q ∧ c p = c q then 1 else 0)
      = ∑ v, ∑ w, ∑ i : Fin t, ∑ j : Fin t,
          (if G.Adj v w ∧ c (v, i) = c (w, j) then 1 else 0) := by
    simp only [Fintype.sum_prod_type, SimpleGraph.comap_adj]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
  rw [hrhs, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hvw : G.Adj v w
  · have hne : v ≠ w := G.ne_of_adj hvw
    simp only [hvw, true_and]
    exact sum_pi_two hne t (fun i j => if c (v, i) = c (w, j) then 1 else 0)
  · simp [hvw]

/-- **Blow-up identity**: `β(G[t]) = t^2 β(G)` for `t > 0`. -/
theorem bip2_blowup (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 0 < t) :
    bip2 (blowup G t) = t ^ 2 * bip2 G := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_bip2 G
    rw [← hc, ← mono_blowup_lift]
    exact bip2_le _ _
  · obtain ⟨c, hc⟩ := exists_bip2 (blowup G t)
    rw [← hc]
    have hsum := sum_mono_transversal G t c
    have hlow : ∑ _f : V → Fin t, bip2 G ≤ ∑ f : V → Fin t, mono G (fun v => c (v, f v)) :=
      sum_le_sum fun f _ => bip2_le G _
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, hsum] at hlow
    by_cases hV : Fintype.card V < 2
    · -- at most one vertex: no edges, everything is zero
      have : mono G (fun _ => true) = 0 := by
        unfold mono
        refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
        have : v = w := by
          by_contra h
          have := Fintype.one_lt_card_iff_nontrivial.2 ⟨v, w, h⟩
          omega
        subst this; simp
      have h0 := bip2_le G (fun _ => true)
      rw [this] at h0
      have : bip2 G = 0 := by omega
      simp [this]
    · have e : t ^ Fintype.card V = t ^ (Fintype.card V - 2) * t ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [e, mul_assoc] at hlow
      have := Nat.le_of_mul_le_mul_left hlow (pow_pos ht _)
      linarith [mul_comm (t ^ 2) (bip2 G)]

end FlagAlgebra
