import OMAStatements.S_mo_149163
import Mathlib

-- Problem mo-149163: for a real n x T matrix X with n <= T,
-- (1) charpoly (X^T X) = x^(T - n) * charpoly (X X^T);
-- (2) for mu > 0 the map v -> mu^(-1/2) X^T v is a linear isomorphism from the mu-eigenspace of X X^T onto the
--     mu-eigenspace of X^T X, with inverse w -> mu^(-1/2) X w, and it preserves the dot product.
-- Upstream: statements/mo-149163.lean (declaration OMA.S_mo_149163.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof: (1) is Mathlib's Matrix.charpoly_mul_comm_of_le. (2) If X X^T v = mu v then
-- X^T X (X^T v) = X^T (X X^T v) = mu X^T v, so the map lands in the right eigenspace, and symmetrically for the
-- inverse. The two composites are mu^(-1) X X^T = id and mu^(-1) X^T X = id on the eigenspaces. Finally
-- <X^T v, X^T w> = <v, X X^T w> = mu <v, w>, and the two factors mu^(-1/2) cancel mu.

open scoped Matrix
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_149163.main := by
  intro n T X hnT
  refine ⟨?_, ?_⟩
  · have h := Matrix.charpoly_mul_comm_of_le Xᵀ X (by simpa using hnT)
    simpa using h
  · intro μ hμ
    have hss : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ = μ⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hμ.le]
    have hmemS : ∀ v : Fin n → ℝ,
        v ∈ OMA.S_mo_149163.spatialModes X μ ↔ (X * Xᵀ) *ᵥ v = μ • v := by
      intro v
      unfold OMA.S_mo_149163.spatialModes
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    have hmemT : ∀ w : Fin T → ℝ,
        w ∈ OMA.S_mo_149163.temporalModes X μ ↔ (Xᵀ * X) *ᵥ w = μ • w := by
      intro w
      unfold OMA.S_mo_149163.temporalModes
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    have hf : ∀ v ∈ OMA.S_mo_149163.spatialModes X μ,
        (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v) ∈ OMA.S_mo_149163.temporalModes X μ := by
      intro v hv
      rw [hmemS] at hv
      rw [hmemT, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v X Xᵀ, hv,
        Matrix.mulVec_smul, smul_comm]
    have hg : ∀ w ∈ OMA.S_mo_149163.temporalModes X μ,
        (Real.sqrt μ)⁻¹ • (X *ᵥ w) ∈ OMA.S_mo_149163.spatialModes X μ := by
      intro w hw
      rw [hmemT] at hw
      rw [hmemS, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec w Xᵀ X, hw,
        Matrix.mulVec_smul, smul_comm]
    let f : OMA.S_mo_149163.spatialModes X μ →ₗ[ℝ] OMA.S_mo_149163.temporalModes X μ :=
      (((Real.sqrt μ)⁻¹ • Xᵀ.mulVecLin).domRestrict (OMA.S_mo_149163.spatialModes X μ)).codRestrict
        (OMA.S_mo_149163.temporalModes X μ) (fun v => hf v.1 v.2)
    let g : OMA.S_mo_149163.temporalModes X μ →ₗ[ℝ] OMA.S_mo_149163.spatialModes X μ :=
      (((Real.sqrt μ)⁻¹ • X.mulVecLin).domRestrict (OMA.S_mo_149163.temporalModes X μ)).codRestrict
        (OMA.S_mo_149163.spatialModes X μ) (fun w => hg w.1 w.2)
    have hfg : f.comp g = LinearMap.id := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      show (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ (w : Fin T → ℝ)))) = (w : Fin T → ℝ)
      have hw := (hmemT w.1).mp w.2
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hw, smul_smul, smul_smul, hss,
        inv_mul_cancel₀ hμ.ne', one_smul]
    have hgf : g.comp f = LinearMap.id := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      show (Real.sqrt μ)⁻¹ • (X *ᵥ ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ (v : Fin n → ℝ)))) = (v : Fin n → ℝ)
      have hv := (hmemS v.1).mp v.2
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul, smul_smul, hss,
        inv_mul_cancel₀ hμ.ne', one_smul]
    refine ⟨LinearEquiv.ofLinear f g hfg hgf, fun v => rfl, fun w => rfl, ?_⟩
    intro v w
    show dotProduct ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ (v : Fin n → ℝ)))
        ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ (w : Fin n → ℝ))) = dotProduct (v : Fin n → ℝ) (w : Fin n → ℝ)
    have hw := (hmemS w.1).mp w.2
    rw [smul_dotProduct, dotProduct_smul, Matrix.mulVec_transpose X (v : Fin n → ℝ),
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hw, dotProduct_smul]
    simp only [smul_eq_mul]
    have e : (Real.sqrt μ)⁻¹ * ((Real.sqrt μ)⁻¹ * (μ * dotProduct (v : Fin n → ℝ) (w : Fin n → ℝ))) =
        ((Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹) * μ * dotProduct (v : Fin n → ℝ) (w : Fin n → ℝ) := by ring
    rw [e, hss, inv_mul_cancel₀ hμ.ne', one_mul]
