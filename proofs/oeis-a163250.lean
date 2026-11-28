import OMAStatements.S_oeis_a163250
import Mathlib

-- Problem oeis-a163250: a(n) = F(n+6) - (n^2 + 4n + 8) satisfies a(n) = (n-1)^2 + a(n-1) + a(n-2) for n > 2.
-- Upstream: statements/oeis-a163250.lean (declaration OMA.S_oeis_a163250.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof: F(n+6) = F(n+5) + F(n+4), and the polynomial parts satisfy
-- (n-1)^2 - ((n-1)^2 + 4(n-1) + 8) - ((n-2)^2 + 4(n-2) + 8) = -(n^2 + 4n + 8).

open OMA.S_oeis_a163250

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  rw [e1, e2]
  unfold a
  have hf : Nat.fib (m + 3 + 6) = Nat.fib (m + 2 + 6) + Nat.fib (m + 1 + 6) := by
    rw [show m + 3 + 6 = (m + 7) + 2 by ring, Nat.fib_add_two, show m + 2 + 6 = m + 7 + 1 by ring,
      show m + 1 + 6 = m + 7 by ring]
    ring
  rw [hf]
  push_cast
  ring
