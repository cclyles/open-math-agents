import OMAStatements.S_mo_454834
import Mathlib

-- Problem mo-454834: for real a, b, c, d with a d - b c = 1,
-- sqrt((c^2 + d^2) / (a^2 + b^2)) * |(a i + b) / (c i + d)| = 1.
-- Upstream: statements/mo-454834.lean (declaration OMA.S_mo_454834.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. |a i + b| = sqrt(a^2 + b^2) and |c i + d| = sqrt(c^2 + d^2). Both are positive, because
-- (a^2 + b^2)(c^2 + d^2) = (a d - b c)^2 + (a c + b d)^2 >= 1. So the product is
-- (sqrt(c^2 + d^2) / sqrt(a^2 + b^2)) * (sqrt(a^2 + b^2) / sqrt(c^2 + d^2)) = 1.

theorem OMA.solution : type_of% @OMA.S_mo_454834.main := by
  intro a b c d h
  have hPQ : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 1 + (a * c + b * d) ^ 2 := by
    linear_combination (a * d - b * c + 1) * h
  have hP0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hQ0 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hP : 0 < a ^ 2 + b ^ 2 := by
    by_contra hneg
    have h0 : a ^ 2 + b ^ 2 = 0 := le_antisymm (not_lt.mp hneg) hP0
    rw [h0, zero_mul] at hPQ
    nlinarith [sq_nonneg (a * c + b * d)]
  have hQ : 0 < c ^ 2 + d ^ 2 := by
    by_contra hneg
    have h0 : c ^ 2 + d ^ 2 = 0 := le_antisymm (not_lt.mp hneg) hQ0
    rw [h0, mul_zero] at hPQ
    nlinarith [sq_nonneg (a * c + b * d)]
  have n1 : ‖(a : ℂ) * Complex.I + b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [add_comm, Complex.norm_add_mul_I, add_comm]
  have n2 : ‖(c : ℂ) * Complex.I + d‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [add_comm, Complex.norm_add_mul_I, add_comm]
  have sP : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hP
  have sQ : 0 < Real.sqrt (c ^ 2 + d ^ 2) := Real.sqrt_pos.mpr hQ
  rw [norm_div, n1, n2, Real.sqrt_div hQ0]
  field_simp
