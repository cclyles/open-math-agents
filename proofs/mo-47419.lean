import OMAStatements.S_mo_47419
import Mathlib

-- Problem mo-47419: it is not true that in every union-closed family, a nonempty member S of minimum size
-- contains an element that lies in at least half of the sets.
-- Upstream: statements/mo-47419.lean (declaration OMA.S_mo_47419.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Counterexample on {0, ..., 6}: S = {0, 1, 2}, U = {3, 4, 5, 6}, B_y = U minus the element 3 + y (y = 0, 1, 2).
-- The family consists of the empty set, S, the sets B_0, B_1, B_2, U, the sets {y} + B_y and {y} + U, the sets
-- {y, z} + U, and S + B_y, S + U: 19 sets, closed under union, with S of minimum size 3 among the nonempty ones.
-- Each of 0, 1, 2 lies in exactly 9 of the 19 sets, and 19 > 2 * 9. All of this is checked by computation.

private def fam : Finset (Finset (Fin 7)) :=
  {∅,
    {0, 1, 2},
    {3, 4, 6},
    {3, 5, 6},
    {4, 5, 6},
    {0, 4, 5, 6},
    {1, 3, 5, 6},
    {2, 3, 4, 6},
    {3, 4, 5, 6},
    {0, 3, 4, 5, 6},
    {1, 3, 4, 5, 6},
    {2, 3, 4, 5, 6},
    {0, 1, 2, 3, 4, 6},
    {0, 1, 2, 3, 5, 6},
    {0, 1, 2, 4, 5, 6},
    {0, 1, 3, 4, 5, 6},
    {0, 2, 3, 4, 5, 6},
    {1, 2, 3, 4, 5, 6},
    {0, 1, 2, 3, 4, 5, 6}}

theorem OMA.solution : type_of% @OMA.S_mo_47419.main := by
  intro h
  have h1 := h 7 fam (by decide +kernel) {0, 1, 2} (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  revert h1
  decide +kernel
