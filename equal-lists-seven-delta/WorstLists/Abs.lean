import Mathlib

/-! Abstract block sums: recursion, positivity, derivative. -/
namespace WorstLists
open Finset

variable {V : Type*} [LinearOrder V]

noncomputable def Z (w : Finset V → ℝ) (W : Finset V) : ℝ :=
  if h : W.Nonempty then
    ∑ R ∈ (W.erase (W.min' h)).powerset, w (insert (W.min' h) R) * Z w ((W.erase (W.min' h)) \ R)
  else 1
termination_by W.card
decreasing_by
  exact lt_of_le_of_lt (card_le_card sdiff_subset) (card_erase_lt_of_mem (W.min'_mem h))

theorem Z_empty (w : Finset V → ℝ) : Z w ∅ = 1 := by
  rw [Z]; simp

theorem Z_min (w : Finset V → ℝ) (W : Finset V) (h : W.Nonempty) :
    Z w W = ∑ R ∈ (W.erase (W.min' h)).powerset,
      w (insert (W.min' h) R) * Z w ((W.erase (W.min' h)) \ R) := by
  rw [Z]; simp [h]

theorem swap_sum (U : Finset V) (f : Finset V → Finset V → ℝ) :
    ∑ R ∈ U.powerset, ∑ S ∈ (U \ R).powerset, f R S
      = ∑ S ∈ U.powerset, ∑ R ∈ (U \ S).powerset, f R S := by
  apply sum_comm'
  intro R S
  simp only [mem_powerset, subset_sdiff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3.symm⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, h2.symm⟩

/-- Expansion over subsets of `insert v U`. -/
theorem split_sum (w g : Finset V → ℝ) (m v : V) (U : Finset V) (hv : v ∉ U) :
    ∑ R ∈ (insert v U).powerset, w (insert m R) * g ((insert v U) \ R)
      = ∑ R ∈ U.powerset, w (insert m R) * g (insert v (U \ R))
        + ∑ R ∈ U.powerset, w (insert m (insert v R)) * g (U \ R) := by
  rw [sum_powerset_insert hv]
  congr 1
  · refine sum_congr rfl fun R hR => ?_
    rw [insert_sdiff_of_notMem _ (fun h => hv (mem_powerset.1 hR h))]
  · refine sum_congr rfl fun R hR => ?_
    congr 2
    ext x; simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩; push Not at h2; exact ⟨h1.resolve_left h2.1, h2.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, by rintro (rfl | h); exacts [hv h1, h2 h]⟩

theorem Z_rec (w : Finset V → ℝ) (W : Finset V) : ∀ v ∈ W,
    Z w W = ∑ R ∈ (W.erase v).powerset, w (insert v R) * Z w ((W.erase v) \ R) := by
  induction W using Finset.strongInduction with
  | H W ih =>
  intro v hv
  have hne : W.Nonempty := ⟨v, hv⟩
  rw [Z_min w W hne]
  have hmW : W.min' hne ∈ W := W.min'_mem hne
  generalize W.min' hne = m at hmW ⊢
  by_cases hmv : m = v
  · rw [hmv]
  set U := (W.erase m).erase v with hU
  have hvU : v ∉ U := by simp [hU]
  have hmU : m ∉ U := by simp [hU]
  have e1 : W.erase m = insert v U := by
    rw [hU, insert_erase]; exact mem_erase.2 ⟨Ne.symm hmv, hv⟩
  have e2 : W.erase v = insert m U := by
    rw [hU, erase_right_comm, insert_erase]; exact mem_erase.2 ⟨hmv, hmW⟩
  rw [e1, e2, split_sum w (Z w) m v U hvU, split_sum w (Z w) v m U hmU]
  have key : ∀ x ∈ W, x ∉ U → ∀ y ∈ W, y ∉ insert x U → ∀ R ∈ U.powerset,
      Z w (insert x (U \ R)) = ∑ S ∈ (U \ R).powerset, w (insert x S) * Z w ((U \ R) \ S) := by
    intro x hx hxU y hy hyU R _
    have hss : insert x (U \ R) ⊂ W := by
      refine (ssubset_iff_of_subset ?_).2 ⟨y, hy, ?_⟩
      · intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · exact hx
        · exact mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.1 ha).1)
      · intro h
        exact hyU (insert_subset_insert _ sdiff_subset h)
    have := ih _ hss x (mem_insert_self _ _)
    rwa [erase_insert (fun h => hxU (mem_sdiff.1 h).1)] at this
  congr 1
  · rw [sum_congr rfl fun R hR => by
      rw [key v hv hvU m hmW (by simp [hmv, hmU]) R hR, mul_sum]]
    conv_rhs => rw [sum_congr rfl fun R hR => by
      rw [key m hmW hmU v hv (by simp [Ne.symm hmv, hvU]) R hR, mul_sum]]
    rw [swap_sum]
    refine sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
    rw [sdiff_right_comm]; ring
  · refine sum_congr rfl fun R _ => ?_
    rw [Finset.insert_comm]

theorem Z_lower [Fintype V] (w : Finset V → ℝ) (b : ℝ) (hb : 1 ≤ b) (h1 : ∀ v, w {v} = 1)
    (hA : ∀ v, ∑ R ∈ (univ.erase v).powerset.erase ∅, |w (insert v R)| * b ^ R.card ≤ 1 - 1 / b)
    (W : Finset V) : 0 < Z w W ∧ ∀ v ∈ W, Z w (W.erase v) ≤ b * Z w W := by
  induction W using Finset.strongInduction with
  | H W ih =>
  have hb0 : 0 < b := by linarith
  -- removing a set from a smaller set
  have rem : ∀ X, X ⊂ W → ∀ S ⊆ X, Z w (X \ S) ≤ b ^ S.card * Z w X := by
    intro X hX S
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ihS =>
      intro hS
      have hS' := (insert_subset_iff.1 hS)
      have hmem : x ∈ X \ S := mem_sdiff.2 ⟨hS'.1, hx⟩
      have h2 := (ih (X \ S) (lt_of_le_of_lt sdiff_subset hX)).2 x hmem
      have h3 : X \ insert x S = (X \ S).erase x := by
        ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [h3, card_insert_of_notMem hx, pow_succ]
      have := mul_le_mul_of_nonneg_left (ihS hS'.2) hb0.le
      linarith
  have main : ∀ v ∈ W, Z w (W.erase v) ≤ b * Z w W := by
    intro v hv
    have hss := erase_ssubset hv
    have hpos := (ih _ hss).1
    rw [Z_rec w W v hv]
    have hE : (∅ : Finset V) ∈ (W.erase v).powerset := by simp
    rw [← add_sum_erase _ _ hE]
    simp only [insert_empty_eq, h1, one_mul, sdiff_empty]
    have hbd : |∑ R ∈ (W.erase v).powerset.erase ∅, w (insert v R) * Z w ((W.erase v) \ R)|
        ≤ (1 - 1 / b) * Z w (W.erase v) := by
      calc _ ≤ ∑ R ∈ (W.erase v).powerset.erase ∅,
              |w (insert v R)| * b ^ R.card * Z w (W.erase v) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R hR => ?_)
            have hR' := mem_powerset.1 (mem_of_mem_erase hR)
            rw [abs_mul, abs_of_pos (ih _ (lt_of_le_of_lt sdiff_subset hss)).1, mul_assoc]
            exact mul_le_mul_of_nonneg_left (rem _ hss R hR') (abs_nonneg _)
        _ ≤ (1 - 1 / b) * Z w (W.erase v) := by
            rw [← sum_mul]
            refine mul_le_mul_of_nonneg_right (le_trans ?_ (hA v)) hpos.le
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            exact erase_subset_erase _ (powerset_mono.2 (erase_subset_erase _ (subset_univ _)))
    have h4 := neg_le_of_abs_le hbd
    have h5 : b * (Z w (W.erase v) + -((1 - 1 / b) * Z w (W.erase v))) = Z w (W.erase v) := by
      field_simp; ring
    calc _ = _ := h5.symm
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hb0.le; linarith
  refine ⟨?_, main⟩
  rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [Z_empty]; norm_num
  · have h6 := main v hv
    have h7 := (ih _ (erase_ssubset hv)).1
    by_contra h8
    push Not at h8
    nlinarith

theorem Z_remove [Fintype V] (w : Finset V → ℝ) (b : ℝ) (hb : 1 ≤ b) (h1 : ∀ v, w {v} = 1)
    (hA : ∀ v, ∑ R ∈ (univ.erase v).powerset.erase ∅, |w (insert v R)| * b ^ R.card ≤ 1 - 1 / b)
    (X S : Finset V) (hS : S ⊆ X) : Z w (X \ S) ≤ b ^ S.card * Z w X := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ihS =>
    have hS' := (insert_subset_iff.1 hS)
    have hmem : x ∈ X \ S := mem_sdiff.2 ⟨hS'.1, hx⟩
    have h2 := (Z_lower w b hb h1 hA (X \ S)).2 x hmem
    have h3 : X \ insert x S = (X \ S).erase x := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [h3, card_insert_of_notMem hx, pow_succ]
    have := mul_le_mul_of_nonneg_left (ihS hS'.2) (by linarith : (0:ℝ) ≤ b)
    linarith

theorem Z_deriv (w : ℝ → Finset V → ℝ) (w' : Finset V → ℝ) (t : ℝ)
    (hw : ∀ B, HasDerivAt (fun s => w s B) (w' B) t) (h0 : w' ∅ = 0) (W : Finset V) :
    HasDerivAt (fun s => Z (w s) W) (∑ B ∈ W.powerset, w' B * Z (w t) (W \ B)) t := by
  induction W using Finset.strongInduction with
  | H W ih =>
  rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp only [Z_empty, powerset_empty, sum_singleton, h0, zero_mul]
    exact hasDerivAt_const _ _
  · have hfun : (fun s => Z (w s) W) = fun s => ∑ R ∈ (W.erase v).powerset,
        w s (insert v R) * Z (w s) ((W.erase v) \ R) := by
      funext s; exact Z_rec (w s) W v hv
    rw [hfun]
    have hd := HasDerivAt.fun_sum (u := (W.erase v).powerset) (x := t)
      (A := fun R s => w s (insert v R) * Z (w s) ((W.erase v) \ R))
      (fun R _ => (hw (insert v R)).mul
        (ih ((W.erase v) \ R) (lt_of_le_of_lt sdiff_subset (erase_ssubset hv))))
    refine hd.congr_deriv ?_
    have hvU : v ∉ W.erase v := by simp
    conv_rhs => rw [← insert_erase hv]
    rw [sum_powerset_insert hvU, sum_add_distrib, add_comm]
    congr 1
    · simp_rw [mul_sum]
      rw [swap_sum]
      refine sum_congr rfl fun S hS => ?_
      have hvS : v ∉ S := fun h => hvU (mem_powerset.1 hS h)
      rw [insert_sdiff_of_notMem _ hvS, Z_rec (w t) (insert v (W.erase v \ S)) v
        (mem_insert_self _ _), erase_insert (fun h => hvU (mem_sdiff.1 h).1), mul_sum]
      refine sum_congr rfl fun R _ => ?_
      rw [sdiff_right_comm]; ring
    · refine sum_congr rfl fun S _ => ?_
      congr 2
      ext x; simp only [mem_sdiff, mem_insert, mem_erase]
      by_cases hx : x = v
      · simp [hx]
      · simp [hx]

end WorstLists
