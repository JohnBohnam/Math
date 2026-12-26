import WorstLists.Abs
import WorstLists.Coef

/-! The number of list colourings is a block sum. -/
namespace WorstLists
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {α : Type*} [DecidableEq α] (L : V → Finset α)

/-- `w` is proper on `W`. -/
def Prp (W : Finset V) (w : V → α) : Prop := ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → w u ≠ w v

/-- Letters common to the lists of `C`. -/
def LL (C : Finset V) : Finset α := (univ.biUnion L).filter fun c => ∀ v ∈ C, c ∈ L v

open scoped Classical in
noncomputable def cnt (W : Finset V) : ℝ :=
  ∑ w ∈ Fintype.piFinset L, if Prp G W w then 1 else 0

open scoped Classical in
noncomputable def F (C A W : Finset V) : ℝ :=
  ∑ c ∈ LL L C, ∑ w ∈ Fintype.piFinset L, if Prp G W w ∧ ∀ v ∈ A, w v ≠ c then 1 else 0

variable {L}

theorem mem_LL {C : Finset V} (hC : C.Nonempty) {c : α} : c ∈ LL L C ↔ ∀ v ∈ C, c ∈ L v := by
  simp only [LL, mem_filter, mem_biUnion, mem_univ, true_and, and_iff_right_iff_imp]
  obtain ⟨v, hv⟩ := hC
  exact fun h => ⟨v, h v hv⟩

theorem LL_singleton (v : V) : LL L {v} = L v := by
  ext c; rw [mem_LL (singleton_nonempty v)]; simp

theorem upd {q : ℕ} {u : V} (hq : (L u).card = q) (φ : (V → α) → ℝ)
    (hφ : ∀ w c, φ (Function.update w u c) = φ w) {c : α} (hc : c ∈ L u) :
    (q : ℝ) * ∑ w ∈ Fintype.piFinset L, (if w u = c then φ w else 0)
      = ∑ w ∈ Fintype.piFinset L, φ w := by
  have h1 : ∀ c' ∈ L u, ∑ w ∈ Fintype.piFinset L, (if w u = c' then φ w else 0)
      = ∑ w ∈ Fintype.piFinset L, (if w u = c then φ w else 0) := by
    intro c' hc'
    rw [← sum_filter, ← sum_filter]
    have mem : ∀ d ∈ L u, ∀ w ∈ Fintype.piFinset L,
        Function.update w u d ∈ Fintype.piFinset L := by
      intro d hd w hw
      rw [Fintype.mem_piFinset] at hw ⊢
      intro v
      by_cases hv : v = u
      · subst hv; simpa using hd
      · simpa [hv] using hw v
    refine sum_nbij' (fun w => Function.update w u c) (fun w => Function.update w u c')
      ?_ ?_ ?_ ?_ ?_
    · intro w hw
      exact mem_filter.2 ⟨mem c hc w (mem_filter.1 hw).1, by simp⟩
    · intro w hw
      exact mem_filter.2 ⟨mem c' hc' w (mem_filter.1 hw).1, by simp⟩
    · intro w hw
      have := (mem_filter.1 hw).2
      simp [← this]
    · intro w hw
      have := (mem_filter.1 hw).2
      simp [← this]
    · intro w _; exact (hφ w c).symm
  rw [← hq, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_ite_eq, if_pos (Fintype.mem_piFinset.1 hw u)]

/-- Properness on `W` when the letter at `u` is `c`. -/
theorem Prp_iff {W : Finset V} {u : V} (hu : u ∈ W) (w : V → α) :
    Prp G W w ↔ Prp G (W.erase u) w ∧ ∀ v ∈ nb G u ∩ W.erase u, w v ≠ w u := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => h x (mem_of_mem_erase hx) y (mem_of_mem_erase hy), fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hv
    exact (h u hu v (mem_of_mem_erase h2) ((mem_nb G).1 h1)).symm
  · rintro ⟨h1, h2⟩ x hx y hy hxy
    by_cases hxu : x = u
    · subst hxu
      exact (h2 y (mem_inter.2 ⟨(mem_nb G).2 hxy, mem_erase.2 ⟨hxy.ne', hy⟩⟩)).symm
    · by_cases hyu : y = u
      · subst hyu
        exact h2 x (mem_inter.2 ⟨(mem_nb G).2 hxy.symm, mem_erase.2 ⟨hxu, hx⟩⟩)
      · exact h1 x (mem_erase.2 ⟨hxu, hx⟩) y (mem_erase.2 ⟨hyu, hy⟩) hxy

open scoped Classical in
theorem upd_F {q : ℕ} {u : V} (hq0 : (q : ℝ) ≠ 0) (hq : (L u).card = q) {W A : Finset V}
    (huW : u ∉ W) (huA : u ∉ A) {c : α} (hc : c ∈ L u) :
    ∑ w ∈ Fintype.piFinset L,
      (if w u = c then (if Prp G W w ∧ ∀ v ∈ A, w v ≠ c then (1 : ℝ) else 0) else 0)
      = (∑ w ∈ Fintype.piFinset L, if Prp G W w ∧ ∀ v ∈ A, w v ≠ c then (1 : ℝ) else 0) / q := by
  rw [eq_div_iff hq0, mul_comm]
  refine upd hq _ (fun w d => ?_) hc
  have h1 : ∀ v, v ≠ u → Function.update w u d v = w v := fun v hv => by simp [hv]
  have h2 : Prp G W (Function.update w u d) ↔ Prp G W w := by
    unfold Prp
    refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
    rw [h1 x (fun h => huW (h ▸ hx)), h1 y (fun h => huW (h ▸ hy))]
  have h3 : (∀ v ∈ A, Function.update w u d v ≠ c) ↔ ∀ v ∈ A, w v ≠ c := by
    refine forall₂_congr fun x hx => ?_
    rw [h1 x (fun h => huA (h ▸ hx))]
  have h4 := and_congr h2 h3
  simp only [h4]

theorem F_step {q : ℕ} (hq0 : (q : ℝ) ≠ 0) (hq : ∀ v, (L v).card = q) {C A W : Finset V} {u : V}
    (hC : C.Nonempty) (hu : u ∈ A) (hAW : A ⊆ W) :
    F G L C A W = F G L C (A.erase u) W
      - F G L (insert u C) ((A.erase u ∪ nb G u) ∩ W.erase u) (W.erase u) / q := by
  classical
  have huW := hAW hu
  set A' := (A.erase u ∪ nb G u) ∩ W.erase u with hA'
  have huA' : u ∉ A' := by simp [hA']
  have key : ∀ (c : α) (w : V → α),
      (if Prp G W w ∧ ∀ v ∈ A.erase u, w v ≠ c then (1 : ℝ) else 0)
        - (if Prp G W w ∧ ∀ v ∈ A, w v ≠ c then (1 : ℝ) else 0)
      = if w u = c then (if Prp G (W.erase u) w ∧ ∀ v ∈ A', w v ≠ c then (1 : ℝ) else 0) else 0 := by
    intro c w
    by_cases hwc : w u = c
    · have h1 : ¬ (Prp G W w ∧ ∀ v ∈ A, w v ≠ c) := fun h => h.2 u hu hwc
      have h2 : (Prp G W w ∧ ∀ v ∈ A.erase u, w v ≠ c) ↔
          (Prp G (W.erase u) w ∧ ∀ v ∈ A', w v ≠ c) := by
        rw [Prp_iff G huW, hwc, and_assoc]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨h3, h4⟩ v hv
          obtain ⟨h5, h6⟩ := mem_inter.1 hv
          rcases mem_union.1 h5 with h5 | h5
          exacts [h4 v h5, h3 v (mem_inter.2 ⟨h5, h6⟩)]
        · intro h
          refine ⟨fun v hv => ?_, fun v hv => ?_⟩
          · obtain ⟨h5, h6⟩ := mem_inter.1 hv
            exact h v (mem_inter.2 ⟨mem_union_right _ h5, h6⟩)
          · exact h v (mem_inter.2 ⟨mem_union_left _ hv, erase_subset_erase _ hAW hv⟩)
      rw [if_neg h1, if_pos hwc, sub_zero]
      simp only [h2]
    · have h2 : (Prp G W w ∧ ∀ v ∈ A.erase u, w v ≠ c) ↔ (Prp G W w ∧ ∀ v ∈ A, w v ≠ c) := by
        refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => h v (mem_of_mem_erase hv)⟩
        by_cases hvu : v = u
        · rw [hvu]; exact hwc
        · exact h v (mem_erase.2 ⟨hvu, hv⟩)
      rw [if_neg hwc]
      simp only [h2, sub_self]
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  unfold F
  rw [← sum_sub_distrib, sum_div]
  have hsub : LL L (insert u C) ⊆ LL L C := by
    intro c hc
    rw [mem_LL (insert_nonempty _ _)] at hc
    exact (mem_LL hC).2 fun v hv => hc v (mem_insert_of_mem hv)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun c hc => ?_
    rw [← sum_sub_distrib, sum_congr rfl fun w _ => key c w]
    exact (upd_F G hq0 (hq u) (by simp) huA'
      ((mem_LL (insert_nonempty _ _)).1 hc u (mem_insert_self _ _))).symm
  · intro c hc hc'
    rw [← sum_sub_distrib, sum_congr rfl fun w _ => key c w]
    refine sum_eq_zero fun w hw => if_neg ?_
    intro h
    apply hc'
    rw [mem_LL (insert_nonempty _ _)]
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact h ▸ Fintype.mem_piFinset.1 hw v
    · exact (mem_LL hC).1 hc v hv

theorem F_empty (C W : Finset V) : F G L C ∅ W = (LL L C).card * cnt G L W := by
  classical
  have h : ∀ (c : α) (w : V → α), (Prp G W w ∧ ∀ v ∈ (∅ : Finset V), w v ≠ c) ↔ Prp G W w :=
    fun c w => and_iff_left (by simp)
  unfold F cnt
  simp only [h, sum_const, nsmul_eq_mul]

theorem cnt_step {q : ℕ} (hq0 : (q : ℝ) ≠ 0) (hq : ∀ v, (L v).card = q) {W : Finset V} {v : V}
    (hv : v ∈ W) : cnt G L W = F G L {v} (nb G v ∩ W.erase v) (W.erase v) / q := by
  classical
  unfold F cnt
  rw [LL_singleton, sum_div, ← sum_congr rfl fun c hc =>
    upd_F G hq0 (hq v) (W := W.erase v) (A := nb G v ∩ W.erase v) (by simp) (by simp) hc, sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_ite_eq, if_pos (Fintype.mem_piFinset.1 hw v)]
  simp only [Prp_iff G hv]

theorem F_expand {q : ℕ} (hq0 : (q : ℝ) ≠ 0) (hq : ∀ v, (L v).card = q) (C A W : Finset V)
    (hC : C.Nonempty) (hAW : A ⊆ W) :
    F G L C A W = ∑ R ∈ W.powerset,
      a G (A ∩ R) R * ((LL L (C ∪ R)).card * (1 / q : ℝ) ^ R.card * cnt G L (W \ R)) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [F_empty, sum_eq_single ∅]
    · simp [a_empty]
    · intro R _ hR; simp [a_empty, hR]
    · simp
  · obtain ⟨u, hu, hmin⟩ : ∃ u ∈ A, ∀ v ∈ A, u ≤ v :=
      ⟨A.min' hne, A.min'_mem hne, fun v hv => A.min'_le v hv⟩
    have huW := hAW hu
    have huE : u ∉ W.erase u := by simp
    rw [F_step G hq0 hq hC hu hAW,
      F_expand hq0 hq C (A.erase u) W hC ((erase_subset _ _).trans hAW),
      F_expand hq0 hq (insert u C) ((A.erase u ∪ nb G u) ∩ W.erase u) (W.erase u)
        (insert_nonempty _ _) inter_subset_right]
    have e : W.powerset = (insert u (W.erase u)).powerset := by rw [insert_erase huW]
    rw [e, sum_powerset_insert huE, sum_powerset_insert huE, add_sub_assoc]
    congr 1
    · refine sum_congr rfl fun R hR => ?_
      have huR : u ∉ R := fun h => huE (mem_powerset.1 hR h)
      have : A.erase u ∩ R = A ∩ R := by
        ext y; simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => huR (h ▸ h2), h1⟩, h2⟩
      rw [this]
    · rw [sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun R hR => ?_
      have hRW := mem_powerset.1 hR
      have huR : u ∉ R := fun h => huE (hRW h)
      rw [a_step G (A := A ∩ insert u R) (R := insert u R) (u := u) (by simp [hu])
        (fun v hv => hmin v (mem_inter.1 hv).1) (mem_insert_self _ _), erase_insert huR]
      have h1 : (A ∩ insert u R).erase u = A.erase u ∩ insert u R := by
        ext y; simp only [mem_inter, mem_erase, mem_insert]; tauto
      have h2 : ((A ∩ insert u R).erase u ∪ nb G u) ∩ R
          = (A.erase u ∪ nb G u) ∩ W.erase u ∩ R := by
        ext y; simp only [mem_inter, mem_union, mem_erase, mem_insert]
        constructor
        · rintro ⟨h3, h4⟩
          have h5 := mem_erase.1 (hRW h4)
          refine ⟨⟨?_, h5⟩, h4⟩
          rcases h3 with h3 | h3
          exacts [Or.inl ⟨h3.1, h3.2.1⟩, Or.inr h3]
        · rintro ⟨⟨h3, _⟩, h4⟩
          refine ⟨?_, h4⟩
          rcases h3 with h3 | h3
          exacts [Or.inl ⟨h3.1, h3.2, Or.inr h4⟩, Or.inr h3]
      have h3 : W \ insert u R = W.erase u \ R := by
        ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      have h4 : insert u C ∪ R = C ∪ insert u R := by
        ext y; simp only [mem_union, mem_insert]; tauto
      rw [h2, h1, h3, h4, card_insert_of_notMem huR, pow_succ]
      ring
termination_by (W.card, A.card)
decreasing_by
  · exact Prod.Lex.right _ (card_erase_lt_of_mem hu)
  · exact Prod.Lex.left _ _ (card_erase_lt_of_mem huW)

variable (L) in
/-- Block weights of the list problem. -/
noncomputable def wt (q : ℕ) (B : Finset V) : ℝ :=
  aB G B * ((LL L B).card * (1 / q : ℝ) ^ B.card)

theorem cnt_eq_Z {q : ℕ} (hq0 : (q : ℝ) ≠ 0) (hq : ∀ v, (L v).card = q) (W : Finset V) :
    cnt G L W = (Fintype.piFinset L).card * Z (wt G L q) W := by
  induction W using Finset.strongInduction with
  | H W ih =>
  rcases W.eq_empty_or_nonempty with rfl | hne
  · rw [Z_empty]; simp [cnt, Prp]
  · rw [Z_min _ _ hne]
    obtain ⟨hm, hmin⟩ : W.min' hne ∈ W ∧ ∀ v ∈ W, W.min' hne ≤ v :=
      ⟨W.min'_mem hne, fun v hv => W.min'_le v hv⟩
    generalize W.min' hne = m at hm hmin ⊢
    rw [cnt_step G hq0 hq hm, F_expand G hq0 hq _ _ _ (singleton_nonempty m) inter_subset_right,
      sum_div, mul_sum]
    refine sum_congr rfl fun R hR => ?_
    have hRW := mem_powerset.1 hR
    have hmR : m ∉ R := fun h => by simpa using hRW h
    have h1 : nb G m ∩ W.erase m ∩ R = nb G m ∩ R := by
      rw [inter_assoc, inter_eq_right.2 hRW]
    rw [ih _ (lt_of_le_of_lt sdiff_subset (erase_ssubset hm)), h1, wt,
      aB_insert G hmR (fun v hv => hmin v (mem_of_mem_erase (hRW hv))), ← insert_eq,
      card_insert_of_notMem hmR, pow_succ]
    ring

end WorstLists
