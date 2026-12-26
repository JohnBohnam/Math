import WorstLists.Damage
import WorstLists.Num

/-! The interpolation from equal lists to `L`, and its monotonicity. -/
namespace WorstLists
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {α : Type*} [DecidableEq α] (L : V → Finset α)

/-- Interpolated weights: `t = 0` is equal lists, `t = 1` is `L`. -/
noncomputable def wp (q : ℕ) (t : ℝ) (B : Finset V) : ℝ :=
  aB G B * (1 / q : ℝ) ^ (B.card - 1) * (1 - t * dmg L q B)

noncomputable def wp' (q : ℕ) (B : Finset V) : ℝ :=
  -(aB G B * (1 / q : ℝ) ^ (B.card - 1) * dmg L q B)

theorem aB_empty : aB G ∅ = 0 := by simp [aB]

theorem wp_deriv (q : ℕ) (t : ℝ) (B : Finset V) :
    HasDerivAt (fun s => wp G L q s B) (wp' G L q B) t := by
  have h := (((hasDerivAt_id t).mul_const (dmg L q B)).const_sub 1).const_mul
    (aB G B * (1 / q : ℝ) ^ (B.card - 1))
  refine h.congr_deriv ?_
  rw [wp']; ring

variable {L}

theorem wp_one {q : ℕ} (hq0 : (0 : ℝ) < q) : wp G L q 1 = wt G L q := by
  funext B
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [wp, wt, aB_empty]
  · have h : (1 / q : ℝ) ^ B.card = (1 / q : ℝ) ^ (B.card - 1) * (1 / q) := by
      rw [← pow_succ, Nat.sub_add_cancel (card_pos.2 hB)]
    rw [wp, wt, dmg, h]; ring

theorem wp_zero {q : ℕ} (hq0 : (0 : ℝ) < q) :
    wp G L q 0 = wt G (fun _ => range q) q := by
  funext B
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [wp, wt, aB_empty]
  · have h : (1 / q : ℝ) ^ B.card = (1 / q : ℝ) ^ (B.card - 1) * (1 / q) := by
      rw [← pow_succ, Nat.sub_add_cancel (card_pos.2 hB)]
    have h2 : LL (fun _ : V => range q) B = range q := by
      ext c; rw [mem_LL hB]
      obtain ⟨v, hv⟩ := hB
      exact ⟨fun h => h v hv, fun h _ _ => h⟩
    rw [wp, wt, h, h2, card_range]
    field_simp; ring

section
variable {q D : ℕ} (hq0 : (0 : ℝ) < q) (hq : ∀ v, (L v).card = q)
  (hD : ∀ v, (nb G v).card ≤ D) {β : ℝ} (hβ : 1 ≤ β)
  (hzβ : 1 + (17 / 10 / q : ℝ) * β ^ (D - 1) ≤ β)
include hq0 hq

theorem abs_wp_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {B : Finset V} (hB : B.Nonempty) :
    |wp G L q t B| ≤ ((TB (EE G) B).card : ℝ) * (1 / q : ℝ) ^ (B.card - 1) := by
  have h2 := dmg_nonneg hq0 hq hB
  have h3 := dmg_le_one (L := L) (q := q) B
  have h4 : |1 - t * dmg L q B| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have h5 := abs_aB_le G (EE G) (fun u v h => (mem_EE G).2 h) B
  have h6 : (0 : ℝ) ≤ (1 / q : ℝ) ^ (B.card - 1) := by positivity
  rw [wp, abs_mul, abs_mul, abs_of_nonneg h6]
  calc _ ≤ |aB G B| * (1 / q : ℝ) ^ (B.card - 1) * 1 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h5 h6

theorem wp_singleton (t : ℝ) (v : V) : wp G L q t {v} = 1 := by
  simp [wp, aB_singleton, dmg_singleton hq0 hq]

include hD hβ hzβ

theorem wp_A (hA : β ^ D ≤ 1.41) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (v : V) :
    ∑ R ∈ (univ.erase v).powerset.erase ∅, |wp G L q t (insert v R)| * (17 / 10 : ℝ) ^ R.card
      ≤ 1 - 1 / (17 / 10) := by
  have hz : (0 : ℝ) ≤ 17 / 10 / q := by positivity
  have hnot : ∀ R ∈ (univ.erase v).powerset.erase ∅, v ∉ R ∧ R ≠ ∅ := by
    intro R hR
    obtain ⟨h2, h3⟩ := mem_erase.1 hR
    exact ⟨fun h => by simpa using mem_powerset.1 h3 h, h2⟩
  have hinj : Set.InjOn (insert v) ((univ.erase v).powerset.erase ∅ : Set (Finset V)) := by
    intro R hR R' hR' h
    rw [← erase_insert (hnot R (mem_coe.1 hR)).1, h, erase_insert (hnot R' (mem_coe.1 hR')).1]
  have key := sum_vertex G hD hz hβ hzβ v (((univ.erase v).powerset.erase ∅).image (insert v)) (by
    intro B hB
    obtain ⟨R, hR, rfl⟩ := mem_image.1 hB
    obtain ⟨h2, h3⟩ := hnot R hR
    refine ⟨mem_insert_self _ _, fun h => h3 ?_⟩
    rw [← erase_insert h2, h]; simp)
  rw [sum_image hinj] at key
  refine le_trans (sum_le_sum fun R hR => ?_) (key.trans (by norm_num at hA ⊢; linarith))
  have h4 := abs_wp_le G hq0 hq h0 h1 (insert_nonempty v R)
  rw [card_insert_of_notMem (hnot R hR).1, Nat.add_sub_cancel] at h4 ⊢
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- The derivative of the block sum along the path is non-negative. -/
theorem deriv_nonneg (hA : β ^ D ≤ 1.41) (hB2 : β ^ (2 * (D - 1)) ≤ 2) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) :
    0 ≤ ∑ B ∈ (univ : Finset V).powerset, wp' G L q B * Z (wp G L q t) (univ \ B) := by
  classical
  have hz : (0 : ℝ) ≤ 17 / 10 / q := by positivity
  have hs := wp_singleton G hq0 hq t
  have hAA := wp_A G hq0 hq hD hβ hzβ hA h0 h1
  set z : ℝ := 17 / 10 / q with hzdef
  set ZZ := Z (wp G L q t) with hZZ
  have hpos : ∀ W, 0 < ZZ W := fun W => (Z_lower _ (17 / 10) (by norm_num) hs hAA W).1
  have hrem : ∀ X S : Finset V, S ⊆ X → ZZ (X \ S) ≤ (17 / 10 : ℝ) ^ S.card * ZZ X :=
    Z_remove _ (17 / 10) (by norm_num) hs hAA
  set g : Sym2 V → ℝ := fun e => dmg L q e.toFinset * ZZ (univ \ e.toFinset) / q with hg
  have hene : ∀ e : Sym2 V, e.toFinset.Nonempty := by
    intro e; induction e using Sym2.ind with
    | _ x y => exact ⟨x, by simp⟩
  have hg0 : ∀ e, 0 ≤ g e := fun e =>
    div_nonneg (mul_nonneg (dmg_nonneg hq0 hq (hene e)) (hpos _).le) hq0.le
  have hec : ∀ e ∈ EE G, e.toFinset.card = 2 := by
    intro e he; induction e using Sym2.ind with
    | _ x y => rw [Sym2.toFinset_mk_eq, card_pair ((mem_EE G).1 he).ne]
  -- one block
  have block : ∀ B : Finset V,
      (∑ e ∈ EE G, if e.toFinset = B then g e else 0) -
        (if 3 ≤ B.card then ∑ T ∈ TB (EE G) B, ∑ e ∈ T, g e * z ^ (B.card - 2) else 0)
      ≤ wp' G L q B * ZZ (univ \ B) := by
    intro B
    by_cases h3 : 3 ≤ B.card
    · have hBne : B.Nonempty := card_pos.1 (by omega)
      rw [if_pos h3, sum_eq_zero (fun e he => if_neg fun h => by
        have := hec e he; rw [h] at this; omega), zero_sub]
      have hy := dmg_nonneg hq0 hq hBne
      have hZB := (hpos (univ \ B)).le
      have habs := abs_aB_le G (EE G) (fun u v h => (mem_EE G).2 h) B
      have hK : 0 ≤ (1 / q : ℝ) ^ (B.card - 1) * dmg L q B * ZZ (univ \ B) := by positivity
      have tree : ∀ T ∈ TB (EE G) B,
          (1 / q : ℝ) ^ (B.card - 1) * dmg L q B * ZZ (univ \ B)
            ≤ ∑ e ∈ T, g e * z ^ (B.card - 2) := by
        intro T hT
        obtain ⟨hTE, v, hv⟩ := mem_TB.1 hT
        have hd := dmg_le_tree hq0 hq hv
        calc _ ≤ (1 / q : ℝ) ^ (B.card - 1) * (∑ e ∈ T, dmg L q e.toFinset) * ZZ (univ \ B) := by
              gcongr
          _ = ∑ e ∈ T, (1 / q : ℝ) ^ (B.card - 1) * dmg L q e.toFinset * ZZ (univ \ B) := by
              rw [mul_sum, sum_mul]
          _ ≤ _ := by
              refine sum_le_sum fun e he => ?_
              have heB : e.toFinset ⊆ B := fun a ha =>
                hv.mem_of_mem e he a (Sym2.mem_toFinset.1 ha)
              have hr := hrem (univ \ e.toFinset) (B \ e.toFinset)
                (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
              have e1 : (univ \ e.toFinset) \ (B \ e.toFinset) = univ \ B := by
                ext a
                simp only [mem_sdiff, mem_univ, true_and]
                constructor
                · rintro ⟨h4, h5⟩ h6; exact h5 ⟨h6, h4⟩
                · exact fun h => ⟨fun h4 => h (heB h4), fun h4 => h h4.1⟩
              rw [e1, card_sdiff_of_subset heB, hec e (hTE he)] at hr
              have hde := dmg_nonneg hq0 hq (hene e)
              have e2 : (1 / q : ℝ) ^ (B.card - 1) = (1 / q : ℝ) ^ (B.card - 2) * (1 / q) := by
                rw [← pow_succ]; congr 1; omega
              have e3 : z ^ (B.card - 2) = (17 / 10 : ℝ) ^ (B.card - 2) *
                  (1 / q : ℝ) ^ (B.card - 2) := by
                rw [← mul_pow, hzdef]; congr 1; ring
              calc _ ≤ (1 / q : ℝ) ^ (B.card - 1) * dmg L q e.toFinset *
                    ((17 / 10 : ℝ) ^ (B.card - 2) * ZZ (univ \ e.toFinset)) :=
                    mul_le_mul_of_nonneg_left hr (by positivity)
                _ = _ := by rw [e2, e3, hg]; ring
      have hsum := sum_le_sum tree
      rw [sum_const, nsmul_eq_mul] at hsum
      have h5 : aB G B * ((1 / q : ℝ) ^ (B.card - 1) * dmg L q B * ZZ (univ \ B))
          ≤ ((TB (EE G) B).card : ℝ) * ((1 / q : ℝ) ^ (B.card - 1) * dmg L q B * ZZ (univ \ B)) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans habs) hK
      have h6 : wp' G L q B * ZZ (univ \ B)
          = -(aB G B * ((1 / q : ℝ) ^ (B.card - 1) * dmg L q B * ZZ (univ \ B))) := by
        rw [wp']; ring
      rw [h6]; linarith
    · rw [if_neg h3, sub_zero]
      by_cases h2 : B.card = 2
      · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
        have huniq : ∀ e : Sym2 V, e.toFinset = {x, y} → e = s(x, y) := by
          intro e he
          apply Sym2.ext
          intro a
          rw [← Sym2.mem_toFinset, he]; simp
        rw [wp', aB_pair G hxy, h2]
        by_cases hadj : G.Adj x y
        · rw [if_pos hadj, sum_eq_single_of_mem s(x, y) ((mem_EE G).2 hadj)
            (fun e _ hne => if_neg fun h => hne (huniq e h)), if_pos (Sym2.toFinset_mk_eq)]
          rw [hg]
          simp only [Sym2.toFinset_mk_eq]
          apply le_of_eq; ring
        · rw [if_neg hadj, sum_eq_zero (fun e he => if_neg fun h => hadj
            ((mem_EE G).1 (huniq e h ▸ he)))]
          simp
      · rw [sum_eq_zero (fun e he => if_neg fun h => h2 (by rw [← h]; exact hec e he))]
        rcases B.eq_empty_or_nonempty with rfl | hBne
        · simp [wp', aB_empty]
        · have : B.card = 1 := by have := card_pos.2 hBne; omega
          obtain ⟨v, rfl⟩ := card_eq_one.1 this
          simp [wp', dmg_singleton hq0 hq]
  refine le_trans ?_ (sum_le_sum fun B _ => block B)
  rw [sum_sub_distrib, sum_comm, ← sum_filter]
  have s1 : ∑ e ∈ EE G, ∑ B ∈ (univ : Finset V).powerset, (if e.toFinset = B then g e else 0)
      = ∑ e ∈ EE G, g e := by
    refine sum_congr rfl fun e _ => ?_
    rw [sum_ite_eq, if_pos (by simp)]
  have s2 : ∑ B ∈ (univ : Finset V).powerset.filter (fun B => 3 ≤ B.card),
        ∑ T ∈ TB (EE G) B, ∑ e ∈ T, g e * z ^ (B.card - 2)
      = ∑ e ∈ EE G, g e * ∑ B ∈ (univ : Finset V).powerset.filter (fun B => 3 ≤ B.card),
          ∑ T ∈ (TB (EE G) B).filter (fun T => e ∈ T), z ^ (B.card - 2) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext e; rw [mem_filter]
    exact ⟨fun h => ⟨(mem_TB.1 hT).1 h, h⟩, fun h => h.2⟩
  rw [s1, s2, ← sum_sub_distrib]
  refine sum_nonneg fun e he => ?_
  have h7 := sum_edge G hD hz hβ hzβ he
    ((univ : Finset V).powerset.filter (fun B => 3 ≤ B.card)) (fun B hB => (mem_filter.1 hB).2)
  have h8 := mul_le_mul_of_nonneg_left (h7.trans (by linarith : _ ≤ (1 : ℝ))) (hg0 e)
  linarith

end

theorem Z_mono {q D : ℕ} (hD1 : 1 ≤ D) (hqD : 7 * D ≤ q) (hq : ∀ v, (L v).card = q)
    (hD : ∀ v, (nb G v).card ≤ D) :
    Z (wt G (fun _ => range q) q) univ ≤ Z (wt G L q) univ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨β, hβ, hzβ, hA, hB2⟩ := beta_exists hD1 hqD
  have hd : ∀ t, HasDerivAt (fun s => Z (wp G L q s) univ)
      (∑ B ∈ (univ : Finset V).powerset, wp' G L q B * Z (wp G L q t) (univ \ B)) t := fun t =>
    Z_deriv (wp G L q) (wp' G L q) t (wp_deriv G L q t) (by simp [wp', aB_empty]) univ
  have hm : MonotoneOn (fun s => Z (wp G L q s) univ) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hd t).deriv]
    exact deriv_nonneg G hq0 hq hD hβ hzβ hA hB2 ht'.1 ht'.2
  have := hm (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simpa only [wp_one G hq0, wp_zero G hq0] using this

end WorstLists
