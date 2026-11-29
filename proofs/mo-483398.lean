import OMAStatements.S_mo_483398
import Mathlib

-- Problem mo-483398: for every N there is a finite non-abelian group G with at least N elements in which
-- every element has order at most 10 * log_2 |G|.
-- Upstream: statements/mo-483398.lean (declaration OMA.S_mo_483398.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Example: G = S_3 x (Z/2)^N. It has 6 * 2^N >= N elements, it is not abelian (two transpositions of S_3 do
-- not commute), and g^6 = 1 for every g, so every order is at most 6 <= 10 <= 10 * log_2 |G| (as |G| >= 2).

private theorem card_G (N : ℕ) :
    Fintype.card (Equiv.Perm (Fin 3) × Multiplicative (Fin N → ZMod 2)) = 6 * 2 ^ N := by
  simp [Fintype.card_perm, Nat.factorial]

private theorem pow_six (N : ℕ) (g : Equiv.Perm (Fin 3) × Multiplicative (Fin N → ZMod 2)) : g ^ 6 = 1 := by
  have h2 : ∀ a : ZMod 2, (6 : ℕ) • a = 0 := by decide
  have h3 : ∀ s : Equiv.Perm (Fin 3), s ^ 6 = 1 := by decide +kernel
  refine Prod.ext (h3 g.1) ?_
  show g.2 ^ 6 = 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  funext i
  exact h2 _

theorem OMA.solution : type_of% @OMA.S_mo_483398.main := by
  intro N
  refine ⟨Equiv.Perm (Fin 3) × Multiplicative (Fin N → ZMod 2), inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [card_G]
    have h := Nat.lt_two_pow_self (n := N)
    omega
  · refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun h => ?_⟩
    have h1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 :=
      congrArg Prod.fst h
    revert h1
    decide
  · intro g
    have ho : orderOf g ≤ 6 := orderOf_le_of_pow_eq_one (by norm_num) (pow_six N g)
    have h2 : (2 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin 3) × Multiplicative (Fin N → ZMod 2)) : ℝ) := by
      have h3 : 2 ≤ Fintype.card (Equiv.Perm (Fin 3) × Multiplicative (Fin N → ZMod 2)) := by
        rw [card_G]
        have h := Nat.one_le_two_pow (n := N)
        omega
      exact_mod_cast h3
    have hl : (1 : ℝ) ≤
        Real.logb 2 (Fintype.card (Equiv.Perm (Fin 3) × Multiplicative (Fin N → ZMod 2)) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      simpa using h2
    have h6 : (orderOf g : ℝ) ≤ 6 := by exact_mod_cast ho
    linarith
