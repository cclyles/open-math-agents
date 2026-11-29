import OMAStatements.S_mo_394047
import Mathlib

-- Problem mo-394047: every metric space X with at least two points embeds isometrically into a real normed
-- space in such a way that the image avoids 0 and is not linearly independent.
-- Upstream: statements/mo-394047.lean (declaration OMA.S_mo_394047.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Construction (a shifted Kuratowski embedding into the bounded continuous functions on X). Fix x0 != x1
-- and put F(x)(y) = (d(x, y) - d(x0, y)) + (d(x1, y) - d(x0, y)).
--  * F(x) - F(x') is the function y |-> d(x, y) - d(x', y), of sup norm d(x, x') (attained at y = x').
--  * F(x)(x0) = d(x, x0) + d(x1, x0) > 0, so F(x) != 0.
--  * F(x1) = 2 F(x0), a nontrivial linear relation between the images of two different points.

theorem OMA.solution : type_of% @OMA.S_mo_394047.main := by
  intro X _ _
  obtain ⟨x0, x1, h01⟩ := exists_pair_ne X
  let F : X → BoundedContinuousFunction X ℝ := fun x =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => (dist x y - dist x0 y) + (dist x1 y - dist x0 y))
      (by fun_prop) (dist x x0 + dist x1 x0)
      (fun y => by
        rw [Real.norm_eq_abs]
        have h1 := abs_le.mp (abs_dist_sub_le x x0 y)
        have h2 := abs_le.mp (abs_dist_sub_le x1 x0 y)
        exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩)
  have hF : ∀ x y, F x y = (dist x y - dist x0 y) + (dist x1 y - dist x0 y) := fun x y => rfl
  refine ⟨BoundedContinuousFunction X ℝ, inferInstance, inferInstance, F, ?_, ?_, ?_⟩
  · refine Isometry.of_dist_eq (fun x x' => le_antisymm ?_ ?_)
    · rw [BoundedContinuousFunction.dist_le dist_nonneg]
      intro y
      rw [hF, hF, Real.dist_eq]
      have e : dist x y - dist x0 y + (dist x1 y - dist x0 y) -
          (dist x' y - dist x0 y + (dist x1 y - dist x0 y)) = dist x y - dist x' y := by ring
      rw [e]
      exact abs_dist_sub_le x x' y
    · have h := BoundedContinuousFunction.dist_coe_le_dist (f := F x) (g := F x') x'
      rw [hF, hF, Real.dist_eq] at h
      have e : dist x x' - dist x0 x' + (dist x1 x' - dist x0 x') -
          (dist x' x' - dist x0 x' + (dist x1 x' - dist x0 x')) = dist x x' := by
        rw [dist_self]
        ring
      rw [e, abs_of_nonneg dist_nonneg] at h
      exact h
  · rintro ⟨x, hx⟩
    have h : F x x0 = (0 : BoundedContinuousFunction X ℝ) x0 := by rw [hx]
    rw [hF, dist_self] at h
    have h1 : 0 < dist x1 x0 := dist_pos.mpr (Ne.symm h01)
    have h2 := dist_nonneg (x := x) (y := x0)
    have h3 : (0 : BoundedContinuousFunction X ℝ) x0 = 0 := rfl
    rw [h3] at h
    linarith
  · intro hli
    classical
    have hrel : (2 : ℝ) • F x0 + (-1 : ℝ) • F x1 = 0 := by
      ext y
      have e0 : ((2 : ℝ) • F x0 + (-1 : ℝ) • F x1) y = 2 * F x0 y + (-1) * F x1 y := rfl
      rw [e0, hF, hF]
      have h3 : (0 : BoundedContinuousFunction X ℝ) y = 0 := rfl
      rw [h3]
      ring
    rw [linearIndependent_iff'] at hli
    have h := hli {x0, x1} (fun x => if x = x0 then 2 else -1) (by
      rw [Finset.sum_pair h01, if_pos rfl, if_neg (Ne.symm h01)]
      exact hrel) x1 (by simp)
    rw [if_neg (Ne.symm h01)] at h
    norm_num at h
