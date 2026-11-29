import OMAStatements.S_mo_164034
import Mathlib

-- Problem mo-164034: if x |-> A x is injective, then x |-> A^T sigmoid(A x + b) is injective.
-- Upstream: statements/mo-164034.lean (declaration OMA.S_mo_164034.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Write s(x) = sigmoid(A x + b), applied in each coordinate. If A^T s(x) = A^T s(y), then
-- 0 = <A^T (s(x) - s(y)), x - y> = <s(x) - s(y), A x - A y> = sum_i (sigmoid(u_i + b_i) - sigmoid(v_i + b_i))
-- ((u_i + b_i) - (v_i + b_i)) with u = A x, v = A y. Since the sigmoid is strictly increasing, every term is
-- >= 0 and vanishes only if u_i = v_i. So A x = A y, and x = y because x |-> A x is injective.

open Matrix

private theorem term (a c : ℝ) : 0 ≤ (Real.sigmoid a - Real.sigmoid c) * (a - c) ∧
    ((Real.sigmoid a - Real.sigmoid c) * (a - c) = 0 → a = c) := by
  rcases lt_trichotomy a c with h | h | h
  · have hs := Real.sigmoid_strictMono h
    have hp : 0 < (Real.sigmoid a - Real.sigmoid c) * (a - c) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hs) (sub_neg.mpr h)
    exact ⟨hp.le, fun h0 => absurd h0 hp.ne'⟩
  · exact ⟨by rw [h]; simp, fun _ => h⟩
  · have hs := Real.sigmoid_strictMono h
    have hp : 0 < (Real.sigmoid a - Real.sigmoid c) * (a - c) :=
      mul_pos (sub_pos.mpr hs) (sub_pos.mpr h)
    exact ⟨hp.le, fun h0 => absurd h0 hp.ne'⟩

theorem OMA.solution : type_of% @OMA.S_mo_164034.main := by
  intro n p _ A B hA hB b x y hxy
  subst hB
  apply hA
  have hxy' : A.transpose.mulVec (fun i => Real.sigmoid (A.mulVec x i + b i)) =
      A.transpose.mulVec (fun i => Real.sigmoid (A.mulVec y i + b i)) := hxy
  have hd : A.transpose.mulVec
      (fun i => Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)) = 0 := by
    have hfun : (fun i => Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)) =
        (fun i => Real.sigmoid (A.mulVec x i + b i)) - (fun i => Real.sigmoid (A.mulVec y i + b i)) := rfl
    rw [hfun, Matrix.mulVec_sub, hxy', sub_self]
  have h1 : (fun i => Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)) ⬝ᵥ
      A.mulVec (x - y) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hd, zero_dotProduct]
  rw [Matrix.mulVec_sub] at h1
  have key : ∑ i, (Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)) *
      ((A.mulVec x i + b i) - (A.mulVec y i + b i)) = 0 := by
    rw [← h1]
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.sub_apply]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (term _ _).1)).mp key
  funext i
  have h2 := (term _ _).2 (hall i (Finset.mem_univ i))
  linarith
