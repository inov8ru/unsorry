import Mathlib

set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

/-!
AMC 12A 2017, Problem 2:
`x + y = 4 * (x * y)` ⇒ `1 / x + 1 / y = 4` (при `x, y ≠ 0`).

Математика: разделим обе части `x + y = 4 * (x * y)` на `x * y` (корректно,
т.к. `x ≠ 0`, `y ≠ 0`): `(x + y) / (x * y) = 4`. Левая часть раскладывается в
`x / (x * y) + y / (x * y) = 1 / y + 1 / x`, что по коммутативности сложения
даёт `1 / x + 1 / y`. Детерминированно закрывается `field_simp` + `ring`.
-/

theorem amc12a_2017_p2 (x y : ℝ) (h₀ : x ≠ 0) (h₁ : y ≠ 0) (h₂ : x + y = 4 * (x * y)) :
    1 / x + 1 / y = 4 := by
  -- 1/x + 1/y к общему знаменателю x*y (знаменатели ненулевые)
  have hxy : x * y ≠ 0 := mul_ne_zero h₀ h₁
  have hfrac : 1 / x + 1 / y = (x + y) / (x * y) := by
    field_simp [h₀, h₁, hxy]
    ring
  -- (x+y)/(x*y) = 4 по условию h₂
  have hdiv : (x + y) / (x * y) = 4 := by
    rw [h₂]
    field_simp [hxy]
  rw [hfrac, hdiv]
