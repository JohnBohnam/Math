import WorstLists.Statement
import WorstLists.Path

/-! The main theorem. -/
namespace WorstLists
open Finset

theorem numColorings_eq_cnt {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : Type*} [DecidableEq α] (L : V → Finset α) :
    (numColorings G L : ℝ) = cnt G L univ := by
  classical
  unfold numColorings cnt
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  simp [Prp]

theorem main_linear {V : Type*} [Fintype V] [LinearOrder V] {α : Type*} [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D q : ℕ) (L : V → Finset α)
    (hD : ∀ v, G.degree v ≤ D) (hqD : 7 * D ≤ q) (hq : ∀ v, (L v).card = q) :
    numColorings G (fun _ => range q) ≤ numColorings G L := by
  have hcard : (Fintype.piFinset fun _ : V => range q).card = (Fintype.piFinset L).card := by
    simp [Fintype.card_piFinset, hq]
  have hD' : ∀ v, (nb G v).card ≤ D := by
    intro v
    have : nb G v = G.neighborFinset v := by ext u; simp [nb]
    rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    exact hD v
  rcases Nat.eq_zero_or_pos D with rfl | hD1
  · have hno : ∀ u v, ¬ G.Adj u v := by
      intro u v h
      have h1 := card_eq_zero.1 (Nat.le_zero.1 (hD' u))
      have h2 := (mem_nb G).2 h
      rw [h1] at h2; simp at h2
    simp only [numColorings, hno, false_imp_iff, implies_true, filter_true]
    exact hcard.le
  · have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have h : (numColorings G (fun _ => range q) : ℝ) ≤ numColorings G L := by
      rw [numColorings_eq_cnt, numColorings_eq_cnt, cnt_eq_Z G hq0 (by simp), cnt_eq_Z G hq0 hq,
        hcard]
      exact mul_le_mul_of_nonneg_left (Z_mono G hD1 hqD hq hD') (Nat.cast_nonneg _)
    exact_mod_cast h

end WorstLists

theorem equalListsWorst : WorstLists.EqualListsWorst := by
  intro V α _ iV _ G _ D q L hD hqD hq
  let lo : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have h : iV = lo.toDecidableEq := Subsingleton.elim _ _
  subst h
  exact WorstLists.main_linear G D q L hD hqD hq
