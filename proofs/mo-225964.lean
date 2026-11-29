import OMAStatements.S_mo_225964
import Mathlib

-- Problem mo-225964: for group homomorphisms f, g : G -> H, the equalizer {x | f x = g x} is a normal subgroup
-- of G if and only if (g a)^(-1) f a commutes with f x for all a and all x with f x = g x.
-- Upstream: statements/mo-225964.lean (declaration OMA.S_mo_225964.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. For x in the equalizer, a x a^(-1) lies in the equalizer iff f a f x (f a)^(-1) = g a g x (g a)^(-1)
-- = g a f x (g a)^(-1), and multiplying by (g a)^(-1) on the left and f a on the right this says exactly that
-- (g a)^(-1) f a commutes with f x.

theorem OMA.solution : type_of% @OMA.S_mo_225964.main := by
  intro G H _ _ f g
  constructor
  · intro hN a x hx
    have h1 : a * x * a⁻¹ ∈ f.eqLocus g := hN.conj_mem x hx a
    have h2 : f (a * x * a⁻¹) = g (a * x * a⁻¹) := h1
    simp only [map_mul, map_inv] at h2
    rw [← hx] at h2
    show (g a)⁻¹ * f a * f x = f x * ((g a)⁻¹ * f a)
    calc (g a)⁻¹ * f a * f x = (g a)⁻¹ * (f a * f x * (f a)⁻¹) * f a := by group
      _ = (g a)⁻¹ * (g a * f x * (g a)⁻¹) * f a := by rw [h2]
      _ = f x * ((g a)⁻¹ * f a) := by group
  · intro h
    refine ⟨fun x hx a => ?_⟩
    have hx' : f x = g x := hx
    show f (a * x * a⁻¹) = g (a * x * a⁻¹)
    simp only [map_mul, map_inv]
    rw [← hx']
    have hc : (g a)⁻¹ * f a * f x = f x * ((g a)⁻¹ * f a) := h a x hx'
    calc f a * f x * (f a)⁻¹ = g a * ((g a)⁻¹ * f a * f x) * (f a)⁻¹ := by group
      _ = g a * (f x * ((g a)⁻¹ * f a)) * (f a)⁻¹ := by rw [hc]
      _ = g a * f x * (g a)⁻¹ := by group
