import WorstLists.Tree

/-! The block coefficients, defined by a vertex exploration, and their bound by trees. -/
namespace WorstLists
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nb (u : V) : Finset V := univ.filter (G.Adj u)

theorem mem_nb {u v : V} : v ∈ nb G u ↔ G.Adj u v := by simp [nb]

noncomputable def a (A R : Finset V) : ℝ :=
  if h : A.Nonempty then
    a (A.erase (A.min' h)) R -
      if A.min' h ∈ R then
        a ((A.erase (A.min' h) ∪ nb G (A.min' h)) ∩ R.erase (A.min' h)) (R.erase (A.min' h))
      else 0
  else if R = ∅ then 1 else 0
termination_by (R.card, A.card)
decreasing_by
  · exact Prod.Lex.right _ (card_erase_lt_of_mem (A.min'_mem h))
  · rename_i hu
    exact Prod.Lex.left _ _ (card_erase_lt_of_mem hu)

theorem a_empty (R : Finset V) : a G ∅ R = if R = ∅ then 1 else 0 := by
  rw [a]; simp

/-- Recursion at the smallest element `u` of `A`. -/
theorem a_step {A R : Finset V} {u : V} (hu : u ∈ A) (hmin : ∀ v ∈ A, u ≤ v) (hR : u ∈ R) :
    a G A R = a G (A.erase u) R
      - a G ((A.erase u ∪ nb G u) ∩ R.erase u) (R.erase u) := by
  have hne : A.Nonempty := ⟨u, hu⟩
  have hm : A.min' hne = u := le_antisymm (A.min'_le u hu) (hmin _ (A.min'_mem hne))
  rw [a, dif_pos hne, hm, if_pos hR]

open scoped Classical in
theorem abs_a_le (H : Finset (Sym2 V)) (C A R : Finset V) (hAR : A ⊆ R) (hCR : Disjoint C R)
    (hA : ∀ u ∈ A, ∃ x ∈ C, s(x, u) ∈ H) (hR : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → s(u, v) ∈ H) :
    |a G A R| ≤ ((H.powerset.filter fun T => Grow C T (C ∪ R)).card : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [a_empty]
    split_ifs with h
    · subst h
      rw [abs_one, Nat.one_le_cast, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      exact ⟨∅, by simpa using Grow.base⟩
    · simp
  · obtain ⟨u, hu, hmin⟩ : ∃ u ∈ A, ∀ v ∈ A, u ≤ v :=
      ⟨A.min' hne, A.min'_mem hne, fun v hv => A.min'_le v hv⟩
    have huR := hAR hu
    have huC : u ∉ C := fun h => disjoint_left.1 hCR h huR
    rw [a_step G hu hmin huR]
    set H1 := H.filter fun e => ¬ ∃ x ∈ C, e = s(x, u) with hH1
    have b1 := abs_a_le H1 C (A.erase u) R ((erase_subset _ _).trans hAR) hCR
      (by
        intro v hv
        obtain ⟨hvu, hv⟩ := mem_erase.1 hv
        obtain ⟨x, hx, hxH⟩ := hA v hv
        refine ⟨x, hx, mem_filter.2 ⟨hxH, ?_⟩⟩
        rintro ⟨y, hy, he⟩
        rcases Sym2.eq_iff.1 he with ⟨_, h⟩ | ⟨h, _⟩
        · exact hvu h
        · exact huC (h ▸ hx))
      (by
        intro v hv w hw hvw
        refine mem_filter.2 ⟨hR v hv w hw hvw, ?_⟩
        rintro ⟨y, hy, he⟩
        rcases Sym2.eq_iff.1 he with ⟨h, _⟩ | ⟨_, h⟩
        · exact disjoint_left.1 hCR hy (h ▸ hv)
        · exact disjoint_left.1 hCR hy (h ▸ hw))
    have b2 := abs_a_le H (insert u C) ((A.erase u ∪ nb G u) ∩ R.erase u) (R.erase u)
      inter_subset_right
      (by
        rw [disjoint_insert_left]
        exact ⟨by simp, hCR.mono_right (erase_subset _ _)⟩)
      (by
        intro v hv
        obtain ⟨hv, hvR⟩ := mem_inter.1 hv
        rcases mem_union.1 hv with hv | hv
        · obtain ⟨x, hx, hxH⟩ := hA v (mem_of_mem_erase hv)
          exact ⟨x, mem_insert_of_mem hx, hxH⟩
        · exact ⟨u, mem_insert_self _ _, hR u huR v (mem_of_mem_erase hvR) ((mem_nb G).1 hv)⟩)
      (fun v hv w hw => hR v (mem_of_mem_erase hv) w (mem_of_mem_erase hw))
    have hun : insert u C ∪ R.erase u = C ∪ R := by
      ext y; simp only [mem_union, mem_insert, mem_erase]
      by_cases hy : y = u
      · subst hy; simp [huR]
      · simp [hy]
    rw [hun] at b2
    obtain ⟨x, hx, hxH⟩ := hA u hu
    set T1 := H1.powerset.filter fun T => Grow C T (C ∪ R)
    set T2 := H.powerset.filter fun T => Grow (insert u C) T (C ∪ R)
    have notin : ∀ T ∈ T2, s(x, u) ∉ T := by
      intro T hT he
      obtain ⟨y, hy, hyC⟩ := (mem_filter.1 hT).2.not_inside _ he
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact hyC (mem_insert_of_mem hx)
      · exact hyC (mem_insert_self _ _)
    have hinj : Set.InjOn (insert s(x, u)) (T2 : Set (Finset (Sym2 V))) := by
      intro T hT T' hT' h
      rw [← erase_insert (notin T hT), h, erase_insert (notin T' hT')]
    have hdis : Disjoint T1 (T2.image (insert s(x, u))) := by
      rw [disjoint_left]
      intro T hT hT'
      obtain ⟨T', _, rfl⟩ := mem_image.1 hT'
      have := mem_powerset.1 (mem_filter.1 hT).1 (mem_insert_self _ _)
      exact (mem_filter.1 this).2 ⟨x, hx, rfl⟩
    have hsub : T1 ∪ T2.image (insert s(x, u)) ⊆
        H.powerset.filter fun T => Grow C T (C ∪ R) := by
      intro T hT
      rcases mem_union.1 hT with hT | hT
      · obtain ⟨h1, h2⟩ := mem_filter.1 hT
        exact mem_filter.2 ⟨mem_powerset.2 ((mem_powerset.1 h1).trans (filter_subset _ _)), h2⟩
      · obtain ⟨T', hT', rfl⟩ := mem_image.1 hT
        obtain ⟨h1, h2⟩ := mem_filter.1 hT'
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hxH (mem_powerset.1 h1)), ?_⟩
        have := (Grow.base.step x u hx huC).trans h2
        rwa [insert_empty_eq, union_comm, ← insert_eq] at this
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdis, card_image_of_injOn hinj] at hcard
    have hcard' : (T1.card : ℝ) + T2.card ≤
        ((H.powerset.filter fun T => Grow C T (C ∪ R)).card : ℝ) := by exact_mod_cast hcard
    exact (abs_sub _ _).trans ((add_le_add b1 b2).trans hcard')
termination_by (R.card, A.card)
decreasing_by
  · exact Prod.Lex.right _ (card_erase_lt_of_mem hu)
  · exact Prod.Lex.left _ _ (card_erase_lt_of_mem huR)

noncomputable def aB (B : Finset V) : ℝ :=
  if h : B.Nonempty then a G (nb G (B.min' h) ∩ B.erase (B.min' h)) (B.erase (B.min' h)) else 0

theorem aB_insert {m : V} {R : Finset V} (hm : m ∉ R) (hmin : ∀ v ∈ R, m ≤ v) :
    aB G (insert m R) = a G (nb G m ∩ R) R := by
  have hne : (insert m R).Nonempty := insert_nonempty _ _
  have h1 : (insert m R).min' hne = m := by
    refine le_antisymm (min'_le _ _ (mem_insert_self _ _)) (le_min' _ _ _ ?_)
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, hmin y hy]
  rw [aB, dif_pos hne, h1, erase_insert hm]

theorem aB_singleton (v : V) : aB G {v} = 1 := by
  have := aB_insert G (m := v) (R := ∅) (by simp) (by simp)
  simpa [a_empty] using this

theorem aB_pair {x y : V} (hxy : x ≠ y) : aB G {x, y} = if G.Adj x y then -1 else 0 := by
  wlog h : x < y generalizing x y
  · rw [Finset.pair_comm, this hxy.symm (lt_of_le_of_ne (not_lt.1 h) hxy.symm)]
    simp only [G.adj_comm]
  rw [aB_insert G (by simpa using hxy) (by simpa using h.le)]
  split_ifs with hadj
  · have : nb G x ∩ {y} = {y} := by
      ext z; simp only [mem_inter, mem_nb, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hadj, rfl⟩
    rw [this, a_step G (u := y) (by simp) (by simp) (by simp)]
    simp [a_empty]
  · have : nb G x ∩ {y} = ∅ := by
      ext z; simp only [mem_inter, mem_nb, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h1, rfl⟩; exact hadj h1
    rw [this, a_empty]; simp

open scoped Classical in
/-- Trees of `H` with vertex set `B`, no root chosen. -/
noncomputable def TB (H : Finset (Sym2 V)) (B : Finset V) : Finset (Finset (Sym2 V)) :=
  H.powerset.filter fun T => ∃ v, Grow {v} T B

theorem abs_aB_le (H : Finset (Sym2 V)) (hH : ∀ u v, G.Adj u v → s(u, v) ∈ H) (B : Finset V) :
    |aB G B| ≤ ((TB H B).card : ℝ) := by
  classical
  by_cases h : B.Nonempty
  · rw [aB, dif_pos h]
    have hm := B.min'_mem h
    generalize B.min' h = m at hm ⊢
    have := abs_a_le G H {m} (nb G m ∩ B.erase m) (B.erase m) inter_subset_right (by simp)
      (fun u hu => ⟨m, by simp, hH _ _ ((mem_nb G).1 (mem_inter.1 hu).1)⟩)
      (fun u _ v _ => hH u v)
    refine this.trans ?_
    rw [← insert_eq, insert_erase hm]
    exact_mod_cast card_le_card fun T hT => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hT
      exact mem_filter.2 ⟨h1, m, h2⟩
  · rw [aB, dif_neg h]; simp

end WorstLists
