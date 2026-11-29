import OMAStatements.S_mo_82440
import Mathlib

-- Problem mo-82440: there is a rational sequence, and also an integer sequence, in which every difference of
-- consecutive cubes u(n+1)^3 - u(n)^3 is the square of a positive number.
-- Upstream: statements/mo-82440.lean (declaration OMA.S_mo_82440.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Example (the same for both): u(n) = 63 * 4^n. Then u(n+1)^3 - u(n)^3 = 63^3 * 4^(3n) * (64 - 1)
-- = 63^4 * 2^(6n) = (63^2 * 2^(3n))^2.

theorem OMA.solution : type_of% @OMA.S_mo_82440.main := by
  refine ⟨⟨fun n => 63 * 2 ^ (2 * n), fun n => ⟨63 ^ 2 * 2 ^ (3 * n), by positivity, ?_⟩⟩,
    ⟨fun n => 63 * 2 ^ (2 * n), fun n => ⟨63 ^ 2 * 2 ^ (3 * n), by positivity, ?_⟩⟩⟩
  · show (63 * 2 ^ (2 * (n + 1)) : ℚ) ^ 3 - (63 * 2 ^ (2 * n)) ^ 3 = (63 ^ 2 * 2 ^ (3 * n)) ^ 2
    ring
  · show (63 * 2 ^ (2 * (n + 1)) : ℤ) ^ 3 - (63 * 2 ^ (2 * n)) ^ 3 = (63 ^ 2 * 2 ^ (3 * n)) ^ 2
    ring
