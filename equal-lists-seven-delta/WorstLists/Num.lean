import Mathlib

/-! The numeric constants: `b = 17/10`, `β = 1 + 1.41 * b / q`. -/
namespace WorstLists

theorem exp_bound : Real.exp (0.3425 : ℝ) ≤ 1.41 := by
  have h := Real.exp_bound' (x := 0.3425) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem beta_exists {D q : ℕ} (hD : 1 ≤ D) (hq : 7 * D ≤ q) :
    ∃ β : ℝ, 1 ≤ β ∧ 1 + (17 / 10 / q : ℝ) * β ^ (D - 1) ≤ β ∧ β ^ D ≤ 1.41 ∧
      β ^ (2 * (D - 1)) ≤ 2 := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hq' : (7 : ℝ) * D ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set z : ℝ := 17 / 10 / q with hz
  have hz0 : 0 ≤ z := by positivity
  have hzD : z * D ≤ 17 / 70 := by
    rw [hz, div_mul_eq_mul_div, div_le_iff₀ hq0]; linarith
  have h1 : (1 : ℝ) ≤ 1 + z * 1.41 := by nlinarith
  have hpow : (1 + z * 1.41) ^ D ≤ 1.41 := by
    calc (1 + z * 1.41) ^ D ≤ (Real.exp (z * 1.41)) ^ D := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          linarith [Real.add_one_le_exp (z * 1.41)]
      _ = Real.exp (D * (z * 1.41)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp 0.3425 := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 1.41 := exp_bound
  have hpow' : (1 + z * 1.41) ^ (D - 1) ≤ 1.41 :=
    (pow_le_pow_right₀ h1 (Nat.sub_le _ _)).trans hpow
  refine ⟨1 + z * 1.41, h1, ?_, hpow, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hpow' hz0]
  · calc (1 + z * 1.41) ^ (2 * (D - 1)) = ((1 + z * 1.41) ^ (D - 1)) ^ 2 := by
          rw [← pow_mul, mul_comm 2]
      _ ≤ (1.41 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hpow' 2
      _ ≤ 2 := by norm_num

end WorstLists
