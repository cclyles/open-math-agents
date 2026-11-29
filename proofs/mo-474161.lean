import OMAStatements.S_mo_474161
import Mathlib

-- Problem mo-474161 (as stated: any 9 odd permutations of {0,..,4} contain a non-empty
-- sub-collection which, in some order, multiplies to the identity).  The statement is false; this
-- file refutes it.
-- Upstream: https://mathoverflow.net/questions/474161
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Counterexample: five copies of g = (0 1 3)(2 4), three copies of c = (1 2 3 4) and one copy of
-- d = (1 2 4 3), all odd.  A sub-collection in some order is a word with at most 5 letters g,
-- 3 letters c and 1 letter d.  `Q n i j k` lists the products of all words of length n with exactly
-- i, j, k letters g, c, d; the kernel checks that the identity is in none of the 47 non-trivial
-- lists (`table`), and `mem_Q` shows that the product of every such word is in its list.

namespace OMA.Proof474161

abbrev G := Equiv.Perm (Fin 5)

def g : G := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 4
def c : G := Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
def d : G := Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3

/-- Products of all words of length `n` with exactly `i`, `j`, `k` letters `g`, `c`, `d`. -/
def Q : ℕ → ℕ → ℕ → ℕ → List G
  | 0, _, _, _ => [1]
  | n + 1, i, j, k =>
      (if 0 < i then (Q n (i - 1) j k).map (fun x => g * x) else []) ++
      (if 0 < j then (Q n i (j - 1) k).map (fun x => c * x) else []) ++
      (if 0 < k then (Q n i j (k - 1)).map (fun x => d * x) else [])

theorem hgc : g ≠ c := by decide
theorem hgd : g ≠ d := by decide
theorem hcd : c ≠ d := by decide

/-- The finite check, as a Boolean computation. -/
def check : Bool :=
  (List.range 6).all fun i => (List.range 4).all fun j => (List.range 2).all fun k =>
    decide (i + j + k = 0) || !decide ((1 : G) ∈ Q (i + j + k) i j k)

theorem check_true : check = true := by decide +kernel

theorem table : ∀ i < 6, ∀ j < 4, ∀ k < 2, i + j + k ≠ 0 → (1 : G) ∉ Q (i + j + k) i j k := by
  intro i hi j hj k hk h0 hmem
  have h := check_true
  unfold check at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_range.mpr hj)
  rw [List.all_eq_true] at h2
  have h3 := h2 k (List.mem_range.mpr hk)
  simp [hmem] at h3
  omega

theorem mem_Q : ∀ b : List G, (∀ x ∈ b, x = g ∨ x = c ∨ x = d) →
    b.prod ∈ Q b.length (b.count g) (b.count c) (b.count d) := by
  intro b
  induction b with
  | nil => intro _; simp [Q]
  | cons x b ih =>
    intro hb
    have ih' := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    rcases hb x (List.mem_cons_self ..) with rfl | rfl | rfl
    · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne hgc,
        List.count_cons_of_ne hgd, List.prod_cons, Q]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [if_pos (Nat.succ_pos _), Nat.add_sub_cancel]
      exact List.mem_map.mpr ⟨b.prod, ih', rfl⟩
    · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne hgc.symm,
        List.count_cons_of_ne hcd, List.prod_cons, Q]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [if_pos (Nat.succ_pos _), Nat.add_sub_cancel]
      exact List.mem_map.mpr ⟨b.prod, ih', rfl⟩
    · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne hgd.symm,
        List.count_cons_of_ne hcd.symm, List.prod_cons, Q]
      refine List.mem_append_right _ ?_
      rw [if_pos (Nat.succ_pos _), Nat.add_sub_cancel]
      exact List.mem_map.mpr ⟨b.prod, ih', rfl⟩

theorem len_eq : ∀ b : List G, (∀ x ∈ b, x = g ∨ x = c ∨ x = d) →
    b.length = b.count g + b.count c + b.count d := by
  intro b
  induction b with
  | nil => intro _; simp
  | cons x b ih =>
    intro hb
    have ih' := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    rcases hb x (List.mem_cons_self ..) with rfl | rfl | rfl
    · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne hgc,
        List.count_cons_of_ne hgd, ih']; omega
    · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne hgc.symm,
        List.count_cons_of_ne hcd, ih']; omega
    · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne hgd.symm,
        List.count_cons_of_ne hcd.symm, ih']; omega

/-- The counterexample. -/
def a : List G := List.replicate 5 g ++ List.replicate 3 c ++ [d]

theorem sign_g : Equiv.Perm.sign g = -1 := by
  simp [g, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
theorem sign_c : Equiv.Perm.sign c = -1 := by
  simp [c, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
theorem sign_d : Equiv.Perm.sign d = -1 := by
  simp [d, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

theorem mem_a {x : G} (hx : x ∈ a) : x = g ∨ x = c ∨ x = d := by
  simp only [a, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem count_a : a.count g = 5 ∧ a.count c = 3 ∧ a.count d = 1 := by
  decide +kernel

end OMA.Proof474161

open OMA.Proof474161 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474161.main) := by
  intro h
  have hsign : ∀ x ∈ a, Equiv.Perm.sign x = -1 := by
    intro x hx
    rcases mem_a hx with rfl | rfl | rfl
    · exact sign_g
    · exact sign_c
    · exact sign_d
  obtain ⟨b, hb0, hsub, hprod⟩ := h a (by decide) hsign
  have hletters : ∀ x ∈ b, x = g ∨ x = c ∨ x = d := fun x hx => mem_a (hsub.subset hx)
  have h1 := mem_Q b hletters
  have h2 := len_eq b hletters
  have hi : b.count g < 6 := by
    have := hsub.count_le g; rw [count_a.1] at this; omega
  have hj : b.count c < 4 := by
    have := hsub.count_le c; rw [count_a.2.1] at this; omega
  have hk : b.count d < 2 := by
    have := hsub.count_le d; rw [count_a.2.2] at this; omega
  have hlen : b.length ≠ 0 := by
    intro h0
    exact hb0 (List.length_eq_zero_iff.mp h0)
  rw [hprod, h2] at h1
  exact table _ hi _ hj _ hk (by omega) h1
