import OMAStatements.S_mse_2908755
import Mathlib

-- Problem mse-2908755: a number p in [0, infinity] is the probability of the set of favorable centers under
-- some probability measure on the plane if and only if p <= 1.
-- Upstream: statements/mse-2908755.lean (declaration OMA.S_mse_2908755.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. A probability is at most 1. Conversely, for p <= 1 take the measure p * (point mass at (1, 1)) +
-- (1 - p) * (point mass at (0, 0)): the point (1, 1) is a favorable center and (0, 0) is not, so the set of
-- favorable centers has measure p, and the total mass is p + (1 - p) = 1.

open MeasureTheory OMA.S_mse_2908755
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mse_2908755.main := by
  intro p
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact prob_le_one
  · intro hp
    refine ⟨p • Measure.dirac ((1 : ℝ), (1 : ℝ)) + (1 - p) • Measure.dirac ((0 : ℝ), (0 : ℝ)), ⟨?_⟩, ?_⟩
    · simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      exact add_tsub_cancel_of_le hp
    · have h1 : ((1 : ℝ), (1 : ℝ)) ∈ favorableCenters := by
        simp only [favorableCenters, Set.mem_prod, Set.mem_Icc]
        norm_num
      have h0 : ((0 : ℝ), (0 : ℝ)) ∉ favorableCenters := by
        simp only [favorableCenters, Set.mem_prod, Set.mem_Icc]
        norm_num
      have hm : MeasurableSet favorableCenters := measurableSet_Icc.prod measurableSet_Icc
      simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply_of_mem h1, Measure.dirac_apply' _ hm, Set.indicator_of_notMem h0]
      simp
