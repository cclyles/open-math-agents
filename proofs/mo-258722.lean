import OMAStatements.S_mo_258722
import Mathlib

-- Problem mo-258722: for partitions l of r and m of s, the sum over parts a of l and b of m of
-- min(a, b) equals the sum over i = 1..r of l'_i * m'_i, where l'_i counts the parts of l that
-- are at least i (the dual partition).
-- Upstream: https://mathoverflow.net/questions/258722
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch.  For a <= r, min(a, b) is the number of i in 1..r with i <= a and i <= b (`key`).
-- Summing over the parts b of m (`lemB`) and then over the parts a of l (`lemA`), by induction on
-- the multisets, exchanges the sums; every part of l is at most r because the parts add up to r.

namespace OMA.Proof258722

theorem key (r a b : ℕ) (ha : a ≤ r) :
    ∑ i ∈ Finset.Icc 1 r, (if i ≤ a ∧ i ≤ b then 1 else 0) = min a b := by
  rw [← Finset.card_filter]
  have h : (Finset.Icc 1 r).filter (fun i => i ≤ a ∧ i ≤ b) = Finset.Icc 1 (min a b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, h3⟩
      exact ⟨h1, le_min h2 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans (le_trans h2 (min_le_left _ _)) ha⟩,
        le_trans h2 (min_le_left _ _), le_trans h2 (min_le_right _ _)⟩
  rw [h, Nat.card_Icc, Nat.add_sub_cancel]

theorem lemB (r a : ℕ) (ha : a ≤ r) (T : Multiset ℕ) :
    (T.map (fun b => min a b)).sum =
      ∑ i ∈ Finset.Icc 1 r, (if i ≤ a then (T.filter (fun b => i ≤ b)).card else 0) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons b T ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, ← key r a b ha, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Multiset.filter_cons]
    by_cases h1 : i ≤ a <;> by_cases h2 : i ≤ b <;> simp [h1, h2] <;> omega

theorem lemA (r : ℕ) (T S : Multiset ℕ) (hS : ∀ a ∈ S, a ≤ r) :
    (S.map (fun a => (T.map (fun b => min a b)).sum)).sum =
      ∑ i ∈ Finset.Icc 1 r,
        (S.filter (fun a => i ≤ a)).card * (T.filter (fun b => i ≤ b)).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have ha : a ≤ r := hS a (Multiset.mem_cons_self a S)
    have ih' := ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.sum_cons, ih', lemB r a ha T, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Multiset.filter_cons]
    by_cases h1 : i ≤ a <;> simp [h1, Nat.add_mul] <;> ring

end OMA.Proof258722

theorem OMA.solution : type_of% @OMA.S_mo_258722.main := by
  intro r s l m
  have hS : ∀ a ∈ l.parts, a ≤ r := by
    intro a ha
    have h1 := Multiset.le_sum_of_mem ha
    rwa [l.parts_sum] at h1
  exact OMA.Proof258722.lemA r m.parts l.parts hS
