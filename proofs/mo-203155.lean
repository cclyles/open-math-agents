import OMAStatements.S_mo_203155
import Mathlib

-- Problem mo-203155: if f_j is L_j-Lipschitz and L_(2n+2) L_(2n+1) <= K for all n, then the compositions
-- f_(2n+2) o f_(2n+1) are uniformly equicontinuous.
-- Upstream: statements/mo-203155.lean (declaration OMA.S_mo_203155.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. The composition f_(2n+2) o f_(2n+1) is Lipschitz with constant L_(2n+2) L_(2n+1) <= K, so all the
-- compositions are K-Lipschitz, and a family of K-Lipschitz maps is uniformly equicontinuous.

open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_203155.main := by
  intro X _ _ f L K hL hK
  exact LipschitzWith.uniformEquicontinuous _ K
    (fun n => ((hL (2 * n + 2)).comp (hL (2 * n + 1))).weaken (hK n))
