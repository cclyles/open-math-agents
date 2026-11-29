import OMAStatements.S_mo_296521
import Mathlib

-- Problem mo-296521: for a nonzero element a of a commutative ring R, the condition "whenever a = b + c, a is
-- a multiple of b or of c" holds if and only if there is a largest ideal not containing a.
-- Upstream: statements/mo-296521.lean (declaration OMA.S_mo_296521.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. If the condition holds, J = {x | a is not a multiple of x} is an ideal: it contains 0 since a != 0,
-- it is closed under multiples, and if a = r (x + y) = r x + r y then a is a multiple of r x or of r y, hence
-- of x or of y. J does not contain a, and an ideal K without a lies in J (a multiple of x in K is in K).
-- Conversely, if J is the largest ideal without a and a = b + c is a multiple of neither b nor c, then the
-- ideals (b) and (c) do not contain a, so b and c lie in J and a = b + c is in J, a contradiction.

theorem OMA.solution : type_of% @OMA.S_mo_296521.main := by
  intro R _ a ha
  constructor
  · intro h
    refine ⟨{ carrier := {x | ∀ r : R, a ≠ r * x}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, ?_, ?_⟩
    · intro x y hx hy r hr
      rw [mul_add] at hr
      obtain ⟨s, hs | hs⟩ := h (r * x) (r * y) hr
      · exact hx (s * r) (by rw [hs, mul_assoc])
      · exact hy (s * r) (by rw [hs, mul_assoc])
    · intro r hr
      rw [mul_zero] at hr
      exact ha hr
    · intro c x hx r hr
      exact hx (r * c) (by rw [hr, smul_eq_mul, mul_assoc])
    · intro hmem
      have hmem' : ∀ r : R, a ≠ r * a := hmem
      exact hmem' 1 (by rw [one_mul])
    · intro K hK x hx
      show ∀ r : R, a ≠ r * x
      intro r hr
      apply hK
      rw [hr]
      exact K.mul_mem_left r hx
  · rintro ⟨J, haJ, hJ⟩ b c hbc
    by_contra hcon
    push_neg at hcon
    have hb : b ∈ J := hJ (Ideal.span {b}) (fun hmem => by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
      exact (hcon r).1 hr.symm) (Ideal.subset_span (Set.mem_singleton b))
    have hc : c ∈ J := hJ (Ideal.span {c}) (fun hmem => by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
      exact (hcon r).2 hr.symm) (Ideal.subset_span (Set.mem_singleton c))
    apply haJ
    rw [hbc]
    exact J.add_mem hb hc
