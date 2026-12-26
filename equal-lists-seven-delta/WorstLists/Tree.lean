import Mathlib

/-! Trees as edge sets that grow a vertex set, and the weighted count of them. -/
namespace WorstLists
open Finset

variable {V : Type*} [DecidableEq V]

/-- `T` grows `C` to `B`: every edge of `T` adds exactly one new vertex. -/
inductive Grow (C : Finset V) : Finset (Sym2 V) → Finset V → Prop
  | base : Grow C ∅ C
  | step {T B} (x u : V) : Grow C T B → x ∈ B → u ∉ B → Grow C (insert s(x, u) T) (insert u B)

namespace Grow
variable {C C' B : Finset V} {T : Finset (Sym2 V)}

theorem subset (h : Grow C T B) : C ⊆ B := by
  induction h with
  | base => exact Subset.refl _
  | step x u _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem mem_of_mem (h : Grow C T B) : ∀ e ∈ T, ∀ a ∈ e, a ∈ B := by
  induction h with
  | base => simp
  | step x u _ hx hu ih =>
    intro e he a ha
    rcases mem_insert.1 he with rfl | he
    · rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact mem_insert_of_mem hx
      · exact mem_insert_self _ _
    · exact mem_insert_of_mem (ih e he a ha)

theorem new_notMem (h : Grow C T B) {x u : V} (hu : u ∉ B) : s(x, u) ∉ T :=
  fun he => hu (h.mem_of_mem _ he u (Sym2.mem_mk_right _ _))

theorem card (h : Grow C T B) : B.card = C.card + T.card := by
  induction h with
  | base => simp
  | step x u h hx hu ih =>
    rw [card_insert_of_notMem hu, card_insert_of_notMem (h.new_notMem hu), ih]; ring

/-- No edge of `T` lies inside `C`. -/
theorem not_inside (h : Grow C T B) : ∀ e ∈ T, ∃ a ∈ e, a ∉ C := by
  induction h with
  | base => simp
  | step x u h hx hu ih =>
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact ⟨u, Sym2.mem_mk_right _ _, fun hc => hu (h.subset hc)⟩
    · exact ih e he

theorem trans {T' : Finset (Sym2 V)} {B' : Finset V} (h : Grow C T B) (h' : Grow B T' B') :
    Grow C (T' ∪ T) B' := by
  induction h' with
  | base => simpa using h
  | step x u _ hx hu ih => rw [insert_union]; exact ih.step x u hx hu

theorem mono (h : Grow C T B) {u : V} (hu : u ∉ B) : Grow (insert u C) T (insert u B) := by
  induction h with
  | base => exact .base
  | step x v h hx hv ih =>
    have h1 : u ≠ v := fun e => hu (e ▸ mem_insert_self _ _)
    rw [Finset.insert_comm]
    exact (ih fun h => hu (mem_insert_of_mem h)).step x v (mem_insert_of_mem hx)
      (by simp [Ne.symm h1, hv])

theorem absorb (h : Grow C T B) {x u : V} (hx : x ∈ C) (hu : u ∉ C) (he : s(x, u) ∈ T) :
    Grow (insert u C) (T.erase s(x, u)) B := by
  induction h with
  | base => simp at he
  | @step T B x' u' h hx' hu' ih =>
    by_cases heq : s(x, u) = s(x', u')
    · rw [heq, erase_insert (h.new_notMem hu')]
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.mono hu'
      · exact absurd (h.subset hx) hu'
    · have := ih ((mem_insert.1 he).resolve_left heq)
      rw [erase_insert_of_ne (Ne.symm heq)]
      exact this.step x' u' hx' hu'

theorem reroot {v : V} (h : Grow {v} T B) : ∀ w ∈ B, Grow {w} T B := by
  induction h with
  | base => intro w hw; rw [mem_singleton.1 hw]; exact .base
  | @step T B x u h hx hu ih =>
    intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · have h1 : Grow {w} {s(w, x)} {x, w} := by
        have := (Grow.base (C := {w})).step w x (mem_singleton_self _)
          (by rw [mem_singleton]; rintro rfl; exact hu hx)
        simpa using this
      have h2 := (ih x hx).mono hu
      rw [Finset.pair_comm] at h1
      have := h1.trans h2
      rwa [union_comm, Sym2.eq_swap, ← insert_eq] at this
    · exact (ih w hw).step x u hx hu

theorem root_edge {v : V} (h : Grow {v} T B) {x y : V} (he : s(x, y) ∈ T) :
    Grow {x, y} (T.erase s(x, y)) B := by
  have hx : x ∈ B := h.mem_of_mem _ he x (Sym2.mem_mk_left _ _)
  have h1 := h.reroot x hx
  have hne : y ∉ ({x} : Finset V) := by
    obtain ⟨a, ha, hac⟩ := h1.not_inside _ he
    rcases Sym2.mem_iff.1 ha with rfl | rfl
    · simp at hac
    · exact hac
  have := h1.absorb (mem_singleton_self x) hne he
  rwa [Finset.pair_comm]

/-- A growing non-empty edge set uses an edge leaving `C`. -/
theorem exists_cut (h : Grow C T B) :
    (T = ∅ ∧ B = C) ∨ ∃ e ∈ T, ∃ x ∈ C, ∃ u, u ∉ C ∧ e = s(x, u) := by
  induction h with
  | base => exact Or.inl ⟨rfl, rfl⟩
  | step x u h hx hu ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨e, he, h'⟩
    · exact ⟨_, mem_insert_self _ _, x, hx, u, hu, rfl⟩
    · exact ⟨e, mem_insert_of_mem he, h'⟩

end Grow

open scoped Classical in
/-- Edges of `H` leaving `C`. -/
noncomputable def cut (H : Finset (Sym2 V)) (C : Finset V) : Finset (Sym2 V) :=
  H.filter fun e => ∃ x ∈ C, ∃ u, u ∉ C ∧ e = s(x, u)

theorem mem_cut {H : Finset (Sym2 V)} {C : Finset V} {e} :
    e ∈ cut H C ↔ e ∈ H ∧ ∃ x ∈ C, ∃ u, u ∉ C ∧ e = s(x, u) := by
  simp only [cut, mem_filter]

open scoped Classical in
/-- Pairs (tree inside `H`, its vertex set) grown from `C`. -/
noncomputable def trees [Fintype V] (H : Finset (Sym2 V)) (C : Finset V) :
    Finset (Finset (Sym2 V) × Finset V) :=
  univ.filter fun p => p.1 ⊆ H ∧ Grow C p.1 p.2

theorem mem_trees [Fintype V] {H : Finset (Sym2 V)} {C : Finset V} {p} :
    p ∈ trees H C ↔ p.1 ⊆ H ∧ Grow C p.1 p.2 := by
  simp [trees]

theorem tree_sum_base [Fintype V] (z β : ℝ) (hz : 0 ≤ z) (hβ : 1 ≤ β)
    (H : Finset (Sym2 V)) (C : Finset V) (hc : cut H C = ∅) :
    ∑ p ∈ trees H C, z ^ p.1.card ≤ β ^ (cut H C).card := by
  have : trees H C ⊆ {(∅, C)} := by
    rintro ⟨T, B⟩ hp
    obtain ⟨h1, h2⟩ := mem_trees.1 hp
    rcases h2.exists_cut with ⟨h, h'⟩ | ⟨e, he, h'⟩
    · simp_all
    · have := mem_cut.2 ⟨h1 he, h'⟩
      rw [hc] at this; simp at this
  refine (sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity).trans ?_
  simpa using one_le_pow₀ hβ

theorem tree_sum [Fintype V] (z β : ℝ) (D : ℕ) (hz : 0 ≤ z) (hβ : 1 ≤ β)
    (hzβ : 1 + z * β ^ (D - 1) ≤ β) (n : ℕ) : ∀ (H : Finset (Sym2 V)) (C : Finset V), H.card = n →
    (∀ u, (H.filter fun e => u ∈ e).card ≤ D) →
    ∑ p ∈ trees H C, z ^ p.1.card ≤ β ^ (cut H C).card := by
  induction n with
  | zero =>
    intro H C hn _
    obtain rfl := card_eq_zero.1 hn
    exact tree_sum_base z β hz hβ _ _ (by simp [cut])
  | succ n ih =>
    intro H C hn hD
    rcases (cut H C).eq_empty_or_nonempty with hc | ⟨e, he⟩
    · exact tree_sum_base z β hz hβ _ _ hc
    obtain ⟨heH, x, hx, u, hu, hexu⟩ := mem_cut.1 he
    have hue : u ∈ e := hexu ▸ Sym2.mem_mk_right _ _
    have hcard : (H.erase e).card = n := by rw [card_erase_of_mem heH, hn]; rfl
    have hD' : ∀ v, ((H.erase e).filter fun e => v ∈ e).card ≤ D := fun v =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hD v)
    have i1 := ih (H.erase e) C hcard hD'
    have i2 := ih (H.erase e) (insert u C) hcard hD'
    have hk : 1 ≤ (cut H C).card := card_pos.2 ⟨e, he⟩
    have c1 : (cut (H.erase e) C).card ≤ (cut H C).card - 1 := by
      rw [← card_erase_of_mem he]
      apply card_le_card
      intro f hf
      rw [mem_cut, mem_erase] at hf
      rw [mem_erase, mem_cut]
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    have c2 : (cut (H.erase e) (insert u C)).card ≤ ((cut H C).card - 1) + (D - 1) := by
      have hue' : e ∈ H.filter fun e => u ∈ e := mem_filter.2 ⟨heH, hue⟩
      have : cut (H.erase e) (insert u C) ⊆
          (cut H C).erase e ∪ (H.filter fun e => u ∈ e).erase e := by
        intro f hf
        rw [mem_cut, mem_erase] at hf
        rw [mem_union, mem_erase, mem_erase, mem_cut, mem_filter]
        obtain ⟨⟨h1, h2⟩, a, ha, v, hv, rfl⟩ := hf
        rw [mem_insert] at ha hv
        push Not at hv
        rcases ha with rfl | ha
        · right; exact ⟨h1, h2, Sym2.mem_mk_left _ _⟩
        · left; exact ⟨h1, h2, a, ha, v, hv.2, rfl⟩
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      rw [card_erase_of_mem he, card_erase_of_mem hue']
      have := hD u
      omega
    have hsplit := sum_filter_add_sum_filter_not (trees H C) (fun p => e ∈ p.1)
      (fun p => z ^ p.1.card)
    have s1 : ∑ p ∈ (trees H C).filter (fun p => ¬ e ∈ p.1), z ^ p.1.card
        ≤ ∑ p ∈ trees (H.erase e) C, z ^ p.1.card := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      obtain ⟨hp, hep⟩ := mem_filter.1 hp
      obtain ⟨h1, h2⟩ := mem_trees.1 hp
      exact mem_trees.2 ⟨subset_erase.2 ⟨h1, hep⟩, h2⟩
    have s2 : ∑ p ∈ (trees H C).filter (fun p => e ∈ p.1), z ^ p.1.card
        ≤ z * ∑ p ∈ trees (H.erase e) (insert u C), z ^ p.1.card := by
      have hinj : Set.InjOn (fun p : Finset (Sym2 V) × Finset V => (p.1.erase e, p.2))
          ((trees H C).filter (fun p => e ∈ p.1) : Finset _) := by
        rintro ⟨T, B⟩ hp ⟨T', B'⟩ hp' h
        have a1 : e ∈ T := (mem_filter.1 (mem_coe.1 hp)).2
        have a2 : e ∈ T' := (mem_filter.1 (mem_coe.1 hp')).2
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨by rw [← insert_erase a1, h.1, insert_erase a2], h.2⟩
      calc _ = ∑ p ∈ (trees H C).filter (fun p => e ∈ p.1), z * z ^ (p.1.erase e).card := by
            refine sum_congr rfl fun p hp => ?_
            have := (mem_filter.1 hp).2
            rw [← pow_succ', card_erase_add_one this]
        _ = z * ∑ p ∈ ((trees H C).filter (fun p => e ∈ p.1)).image
              (fun p => (p.1.erase e, p.2)), z ^ p.1.card := by
            rw [sum_image hinj, mul_sum]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hz
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro p' hp'
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
            obtain ⟨hpt, hep⟩ := mem_filter.1 hp
            obtain ⟨h1, h2⟩ := mem_trees.1 hpt
            refine mem_trees.2 ⟨erase_subset_erase _ h1, ?_⟩
            subst hexu
            exact h2.absorb hx hu hep
    have p1 := pow_le_pow_right₀ hβ c1
    have p2 := pow_le_pow_right₀ hβ c2
    rw [pow_add] at p2
    have p3 : β ^ (cut H C).card = β ^ ((cut H C).card - 1) * β := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have p4 : 0 ≤ β ^ ((cut H C).card - 1) := by positivity
    have p5 := mul_le_mul_of_nonneg_left (i2.trans p2) hz
    have p6 := mul_le_mul_of_nonneg_left hzβ p4
    rw [p3]
    linarith

end WorstLists
