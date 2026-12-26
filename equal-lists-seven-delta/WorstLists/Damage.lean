import WorstLists.Count

/-! Damages, sums over trees at a vertex and at an edge. -/
namespace WorstLists
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {α : Type*} [DecidableEq α] (L : V → Finset α)

/-- Damage of a block. -/
noncomputable def dmg (q : ℕ) (B : Finset V) : ℝ := 1 - (LL L B).card / q

variable {L}

theorem LL_sub {B : Finset V} {v : V} (hv : v ∈ B) : LL L B ⊆ L v := fun _ hc =>
  (mem_LL ⟨v, hv⟩).1 hc v hv

theorem dmg_nonneg {q : ℕ} (hq0 : (0 : ℝ) < q) (hq : ∀ v, (L v).card = q) {B : Finset V}
    (hB : B.Nonempty) : 0 ≤ dmg L q B := by
  obtain ⟨v, hv⟩ := hB
  have h := card_le_card (LL_sub (L := L) hv)
  rw [hq] at h
  have h' : ((LL L B).card : ℝ) ≤ q := by exact_mod_cast h
  rw [dmg, sub_nonneg, div_le_one hq0]; exact h'

theorem dmg_le_one {q : ℕ} (B : Finset V) : dmg L q B ≤ 1 := by
  rw [dmg, sub_le_self_iff]; positivity

theorem dmg_singleton {q : ℕ} (hq0 : (0 : ℝ) < q) (hq : ∀ v, (L v).card = q) (v : V) :
    dmg L q {v} = 0 := by
  rw [dmg, LL_singleton, hq, div_self hq0.ne', sub_self]

theorem dmg_step {q : ℕ} (hq0 : (0 : ℝ) < q) (hq : ∀ v, (L v).card = q) {B : Finset V} {x : V}
    (u : V) (hx : x ∈ B) : dmg L q (insert u B) ≤ dmg L q B + dmg L q {x, u} := by
  have h1 : LL L B ∪ LL L {x, u} ⊆ L x := union_subset (LL_sub hx) (LL_sub (by simp))
  have h2 : LL L B ∩ LL L {x, u} ⊆ LL L (insert u B) := by
    intro c hc
    obtain ⟨h3, h4⟩ := mem_inter.1 hc
    rw [mem_LL (insert_nonempty _ _)]
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact LL_sub (by simp) h4
    · exact LL_sub hv h3
  have h3 := card_union_add_card_inter (LL L B) (LL L {x, u})
  have h4 := card_le_card h1
  have h5 := card_le_card h2
  rw [hq] at h4
  have h6 : ((LL L B).card : ℝ) + (LL L {x, u}).card ≤ q + (LL L (insert u B)).card := by
    exact_mod_cast (by omega)
  have h7 := div_le_div_of_nonneg_right h6 hq0.le
  rw [add_div, add_div, div_self hq0.ne'] at h7
  unfold dmg
  linarith

theorem dmg_le_tree {q : ℕ} (hq0 : (0 : ℝ) < q) (hq : ∀ v, (L v).card = q) {v : V}
    {T : Finset (Sym2 V)} {B : Finset V} (h : Grow {v} T B) :
    dmg L q B ≤ ∑ e ∈ T, dmg L q e.toFinset := by
  induction h with
  | base => simp [dmg_singleton hq0 hq]
  | step x u h hx hu ih =>
    rw [sum_insert (h.new_notMem hu), Sym2.toFinset_mk_eq]
    linarith [dmg_step hq0 hq u hx]

/-! ### Edges -/

open scoped Classical in
noncomputable def EE : Finset (Sym2 V) := univ.filter (· ∈ G.edgeSet)

theorem mem_EE {x y : V} : s(x, y) ∈ EE G ↔ G.Adj x y := by simp [EE]

theorem EE_deg {D : ℕ} (hD : ∀ v, (nb G v).card ≤ D) (u : V) :
    ((EE G).filter fun e => u ∈ e).card ≤ D := by
  have : ((EE G).filter fun e => u ∈ e) ⊆ (nb G u).image fun v => s(u, v) := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 h2
    exact mem_image.2 ⟨v, (mem_nb G).2 ((mem_EE G).1 h1), rfl⟩
  exact (card_le_card this).trans (card_image_le.trans (hD u))

theorem cut_vertex {D : ℕ} (hD : ∀ v, (nb G v).card ≤ D) (v : V) :
    (cut (EE G) {v}).card ≤ D := by
  refine (card_le_card ?_).trans (EE_deg G hD v)
  intro e he
  obtain ⟨h1, x, hx, u, _, rfl⟩ := mem_cut.1 he
  rw [mem_singleton.1 hx] at h1 ⊢
  exact mem_filter.2 ⟨h1, Sym2.mem_mk_left _ _⟩

theorem cut_edge {D : ℕ} (hD : ∀ v, (nb G v).card ≤ D) {x y : V} (h : s(x, y) ∈ EE G) :
    (cut (EE G) {x, y}).card ≤ 2 * (D - 1) := by
  have h1 : s(x, y) ∈ (EE G).filter fun e => x ∈ e := mem_filter.2 ⟨h, Sym2.mem_mk_left _ _⟩
  have h2 : s(x, y) ∈ (EE G).filter fun e => y ∈ e := mem_filter.2 ⟨h, Sym2.mem_mk_right _ _⟩
  have : cut (EE G) {x, y} ⊆ ((EE G).filter fun e => x ∈ e).erase s(x, y) ∪
      ((EE G).filter fun e => y ∈ e).erase s(x, y) := by
    intro e he
    obtain ⟨h3, a, ha, u, hu, rfl⟩ := mem_cut.1 he
    have hne : s(a, u) ≠ s(x, y) := by
      intro h4
      have : u ∈ s(x, y) := h4 ▸ Sym2.mem_mk_right a u
      exact hu (by simpa using this)
    rcases mem_insert.1 ha with rfl | ha
    · exact mem_union_left _ (mem_erase.2 ⟨hne, mem_filter.2 ⟨h3, Sym2.mem_mk_left _ _⟩⟩)
    · rw [mem_singleton.1 ha] at hne h3 ⊢
      exact mem_union_right _ (mem_erase.2 ⟨hne, mem_filter.2 ⟨h3, Sym2.mem_mk_left _ _⟩⟩)
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  rw [card_erase_of_mem h1, card_erase_of_mem h2]
  have := EE_deg G hD x
  have := EE_deg G hD y
  omega

theorem sum_fiber {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (P : Finset (κ × ι))
    (f : κ × ι → ℝ) (hf : ∀ p, 0 ≤ f p) (S : Finset ι) (t : ι → Finset κ)
    (h : ∀ B ∈ S, ∀ T ∈ t B, (T, B) ∈ P) :
    ∑ B ∈ S, ∑ T ∈ t B, f (T, B) ≤ ∑ p ∈ P, f p := by
  rw [sum_sigma']
  have hinj : Set.InjOn (fun x : (_ : ι) × κ => (x.2, x.1)) (S.sigma t : Set _) := by
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  rw [← sum_image (f := f) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf _
  intro p hp
  obtain ⟨⟨B, T⟩, hx, rfl⟩ := mem_image.1 hp
  obtain ⟨h1, h2⟩ := mem_sigma.1 hx
  exact h B h1 T h2

theorem mem_TB {H : Finset (Sym2 V)} {B : Finset V} {T : Finset (Sym2 V)} :
    T ∈ TB H B ↔ T ⊆ H ∧ ∃ v, Grow {v} T B := by
  simp [TB]

theorem TB_card {H : Finset (Sym2 V)} {B : Finset V} {T : Finset (Sym2 V)} (h : T ∈ TB H B) :
    B.card = 1 + T.card := by
  obtain ⟨_, v, hv⟩ := mem_TB.1 h
  simpa using hv.card

/-- (A): trees at a vertex. -/
theorem sum_vertex {D : ℕ} (hD : ∀ v, (nb G v).card ≤ D) {z β : ℝ} (hz : 0 ≤ z) (hβ : 1 ≤ β)
    (hzβ : 1 + z * β ^ (D - 1) ≤ β) (v : V) (S : Finset (Finset V))
    (hS : ∀ B ∈ S, v ∈ B ∧ B ≠ {v}) :
    ∑ B ∈ S, ((TB (EE G) B).card : ℝ) * z ^ (B.card - 1) ≤ β ^ D - 1 := by
  have h1 := tree_sum z β D hz hβ hzβ _ (EE G) {v} rfl (EE_deg G hD)
  have h2 := h1.trans (pow_le_pow_right₀ hβ (cut_vertex G hD v))
  have hmem : ((∅, {v}) : Finset (Sym2 V) × Finset V) ∈ trees (EE G) {v} :=
    mem_trees.2 ⟨empty_subset _, .base⟩
  rw [← add_sum_erase _ _ hmem, card_empty, pow_zero] at h2
  have h3 := sum_fiber ((trees (EE G) {v}).erase (∅, {v})) (fun p => z ^ p.1.card)
    (fun _ => by positivity) S (TB (EE G)) (by
      intro B hB T hT
      obtain ⟨hT1, w, hw⟩ := mem_TB.1 hT
      refine mem_erase.2 ⟨fun h => (hS B hB).2 (Prod.ext_iff.1 h).2, mem_trees.2 ⟨hT1, ?_⟩⟩
      exact hw.reroot v (hS B hB).1)
  have h4 : ∑ B ∈ S, ((TB (EE G) B).card : ℝ) * z ^ (B.card - 1)
      = ∑ B ∈ S, ∑ T ∈ TB (EE G) B, z ^ T.card := by
    refine sum_congr rfl fun B _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun T hT => ?_
    rw [TB_card hT, Nat.add_sub_cancel_left]
  rw [h4]
  linarith

/-- (B): trees at an edge. -/
theorem sum_edge {D : ℕ} (hD : ∀ v, (nb G v).card ≤ D) {z β : ℝ} (hz : 0 ≤ z) (hβ : 1 ≤ β)
    (hzβ : 1 + z * β ^ (D - 1) ≤ β) {e : Sym2 V} (he : e ∈ EE G) (S : Finset (Finset V))
    (hS : ∀ B ∈ S, 3 ≤ B.card) :
    ∑ B ∈ S, ∑ T ∈ (TB (EE G) B).filter (fun T => e ∈ T), z ^ (B.card - 2)
      ≤ β ^ (2 * (D - 1)) - 1 := by
  induction e using Sym2.ind with
  | _ x y =>
  have h1 := tree_sum z β D hz hβ hzβ _ (EE G) {x, y} rfl (EE_deg G hD)
  have h2 := h1.trans (pow_le_pow_right₀ hβ (cut_edge G hD he))
  have hmem : ((∅, {x, y}) : Finset (Sym2 V) × Finset V) ∈ trees (EE G) {x, y} :=
    mem_trees.2 ⟨empty_subset _, .base⟩
  rw [← add_sum_erase _ _ hmem, card_empty, pow_zero] at h2
  have h3 := sum_fiber ((trees (EE G) {x, y}).erase (∅, {x, y})) (fun p => z ^ p.1.card)
    (fun _ => by positivity) S
    (fun B => ((TB (EE G) B).filter (fun T => s(x, y) ∈ T)).image (fun T => T.erase s(x, y))) (by
      intro B hB T' hT'
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hT'
      obtain ⟨hT, heT⟩ := mem_filter.1 hT
      obtain ⟨hT1, w, hw⟩ := mem_TB.1 hT
      refine mem_erase.2 ⟨fun h => ?_, mem_trees.2 ⟨(erase_subset _ _).trans hT1, hw.root_edge heT⟩⟩
      have h5 : B = {x, y} := (Prod.ext_iff.1 h).2
      have := hS B hB
      have := card_le_two (a := x) (b := y)
      rw [← h5] at this
      omega)
  have h4 : ∑ B ∈ S, ∑ T ∈ (TB (EE G) B).filter (fun T => s(x, y) ∈ T), z ^ (B.card - 2)
      = ∑ B ∈ S, ∑ T ∈ ((TB (EE G) B).filter (fun T => s(x, y) ∈ T)).image
          (fun T => T.erase s(x, y)), z ^ T.card := by
    refine sum_congr rfl fun B _ => ?_
    rw [sum_image]
    · refine sum_congr rfl fun T hT => ?_
      obtain ⟨hT, heT⟩ := mem_filter.1 hT
      rw [TB_card hT, card_erase_of_mem heT]
      congr 1; omega
    · intro T hT T' hT' h
      have a1 := (mem_filter.1 (mem_coe.1 hT)).2
      have a2 := (mem_filter.1 (mem_coe.1 hT')).2
      simp only at h
      rw [← insert_erase a1, h, insert_erase a2]
  rw [h4]
  linarith

end WorstLists
