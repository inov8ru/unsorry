import Mathlib

set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/-!
AMC 12A 2016, Problem 2:
`10^x * 100^(2x) = 1000^5` ⇒ `x = 3`.

Математика: `100 = 10^2`, `1000 = 10^3`, поэтому
`10^x * 100^(2x) = 10^x * 10^(4x) = 10^(5x)` и `1000^5 = 10^15`.
Степень по основанию `10 > 1` инъективна ⇒ `5x = 15` ⇒ `x = 3`.
-/

theorem amc12a_2016_p2 (x : ℝ) (h₀ : (10 : ℝ) ^ x * 100 ^ (2 * x) = 1000 ^ 5) : x = 3 := by
  have hbase : (0 : ℝ) ≤ 10 := by norm_num
  have hp10 : (0 : ℝ) < 10 := by norm_num
  have h100r : (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
  -- 100^(2x) = 10^(2*(2x))
  have h100pow : (100 : ℝ) ^ (2 * x) = (10 : ℝ) ^ ((2 : ℝ) * (2 * x)) := by
    rw [h100r]
    exact (Real.rpow_mul hbase (2 : ℝ) (2 * x)).symm
  -- LHS = 10^(5x)
  have hLHS : (10 : ℝ) ^ x * (100 : ℝ) ^ (2 * x) = (10 : ℝ) ^ (5 * x) := by
    rw [h100pow, ← Real.rpow_add hp10 x ((2 : ℝ) * (2 * x))]
    congr 1
    ring
  -- RHS = 10^15
  have hRHS : (1000 : ℝ) ^ (5 : ℕ) = (10 : ℝ) ^ (15 : ℝ) := by norm_num
  -- 10^(5x) = 10^15, отсюда 5x = 15
  have h₀' : (10 : ℝ) ^ (5 * x) = (10 : ℝ) ^ (15 : ℝ) := by
    rw [hLHS, hRHS] at h₀
    exact h₀
  have h5 : (5 : ℝ) * x = 15 :=
    (Real.rpow_right_inj hp10 (by norm_num : (10 : ℝ) ≠ 1)).mp h₀'
  linarith
