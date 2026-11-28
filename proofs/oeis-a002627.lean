import OMAStatements.S_oeis_a002627

-- Problem oeis-a002627: the sequence a(0) = 0, a(n+1) = (n+1) a(n) + 1 satisfies
-- a(n) - (n+1) a(n-1) + (n-1) a(n-2) = 0 for n >= 2.
-- Upstream: statements/oeis-a002627.lean (declaration OMA.S_oeis_a002627.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof: with n = m + 2, a(m+2) = (m+2) a(m+1) + 1 and a(m+1) = (m+1) a(m) + 1; subtracting the second
-- relation from the first gives the claim.

open OMA.S_oeis_a002627

theorem OMA.solution : type_of% @OMA.S_oeis_a002627.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h2 : a (m + 2) = (m + 2) * a (m + 1) + 1 := rfl
  have h1 : a (m + 1) = (m + 1) * a m + 1 := rfl
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2]
  have h2' : (a (m + 2) : ℤ) = ((m : ℤ) + 2) * a (m + 1) + 1 := by exact_mod_cast h2
  have h1' : (a (m + 1) : ℤ) = ((m : ℤ) + 1) * a m + 1 := by exact_mod_cast h1
  push_cast
  linear_combination h2' - h1'
