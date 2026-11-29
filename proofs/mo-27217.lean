import OMAStatements.S_mo_27217
import Mathlib

-- Problem mo-27217: the stated claim (in a weighted digraph with the given degree conditions, every arc joins
-- a vertex of O and a vertex outside O) is false.
-- Upstream: statements/mo-27217.lean (declaration OMA.S_mo_27217.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Counterexample: n = 1, two vertices 0 and 1, O = {0}, arcs 0 -> 0, 0 -> 1 and 1 -> 1 of weight 1 each.
-- Vertex 0 (in O) has out-weight 2 = n + 1; vertex 1 (not in O) has in-weight 2 and out-weight 1. But the arc
-- 0 -> 0 joins two vertices of O.

private def E0 : Fin 2 → Fin 2 → ℕ := fun u v => if u = 1 ∧ v = 0 then 0 else 1

private def O0 : Finset (Fin 2) := {0}

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27217.main) := by
  intro h
  have h1 := h 1 E0 O0 (by decide) (by decide) (by decide) (0 : Fin 2) (0 : Fin 2) (by decide)
  exact absurd h1 (by decide)
