import OMAStatements.S_mo_392520
import Mathlib

-- Problem mo-392520: on N^(n+2) there is a partial order with least element 0 that is compatible with addition
-- but not cancellative (a + c <= b + c does not imply a <= b).
-- Upstream: statements/mo-392520.lean (declaration OMA.S_mo_392520.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Construction. Write |a| for the sum of the coordinates. Put a <= b when a <= b coordinatewise, or when
-- |a| < |b| and |b| >= 3. This is a partial order, 0 is least, and it is compatible with addition. With
-- a = e_0, b = 2 e_1, c = e_0: |a + c| = 2 < 3 = |b + c|, so a + c <= b + c, but a <= b fails (not
-- coordinatewise, and |b| = 2 < 3).

private def S {m : ℕ} (a : Fin m → ℕ) : ℕ := ∑ i, a i

private theorem S_add {m : ℕ} (a b : Fin m → ℕ) : S (a + b) = S a + S b := by
  simp [S, Finset.sum_add_distrib]

private theorem S_mono {m : ℕ} {a b : Fin m → ℕ} (h : ∀ i, a i ≤ b i) : S a ≤ S b :=
  Finset.sum_le_sum (fun i _ => h i)

private theorem S_single {m : ℕ} (j : Fin m) (c : ℕ) : S (Pi.single j c) = c := by
  simp [S]

private def ord (m : ℕ) : PartialOrder (Fin m → ℕ) where
  le a b := (∀ i, a i ≤ b i) ∨ (S a < S b ∧ 3 ≤ S b)
  lt a b := ((∀ i, a i ≤ b i) ∨ (S a < S b ∧ 3 ≤ S b)) ∧ ¬ ((∀ i, b i ≤ a i) ∨ (S b < S a ∧ 3 ≤ S a))
  lt_iff_le_not_ge a b := Iff.rfl
  le_refl a := Or.inl (fun i => le_rfl)
  le_trans a b c hab hbc := by
    rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
    · exact Or.inl (fun i => (h1 i).trans (h2 i))
    · exact Or.inr ⟨lt_of_le_of_lt (S_mono h1) h2.1, h2.2⟩
    · exact Or.inr ⟨lt_of_lt_of_le h1.1 (S_mono h2), h1.2.trans (S_mono h2)⟩
    · exact Or.inr ⟨h1.1.trans h2.1, h2.2⟩
  le_antisymm a b hab hba := by
    rcases hab with h1 | h1 <;> rcases hba with h2 | h2
    · exact funext (fun i => le_antisymm (h1 i) (h2 i))
    · exact absurd (S_mono h1) (not_le.mpr h2.1)
    · exact absurd (S_mono h2) (not_le.mpr h1.1)
    · exact absurd h1.1 (not_lt.mpr h2.1.le)

theorem OMA.solution : type_of% @OMA.S_mo_392520.main := by
  intro n
  refine ⟨ord (n + 2), ?_, ?_, ?_⟩
  · intro a
    exact Or.inl (fun i => Nat.zero_le _)
  · intro a b c d hab hcd
    have e1 := S_add a c
    have e2 := S_add b d
    rcases hab with h1 | h1 <;> rcases hcd with h2 | h2
    · exact Or.inl (fun i => Nat.add_le_add (h1 i) (h2 i))
    · have := S_mono h1
      exact Or.inr ⟨by omega, by omega⟩
    · have := S_mono h2
      exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · have e1 : S (Pi.single 0 1 + Pi.single 0 1 : Fin (n + 2) → ℕ) = 2 := by simp [S_add, S_single]
    have e2 : S (Pi.single 1 2 + Pi.single 0 1 : Fin (n + 2) → ℕ) = 3 := by simp [S_add, S_single]
    have e3 : S (Pi.single 1 2 : Fin (n + 2) → ℕ) = 2 := S_single _ _
    have e4 : S (Pi.single 0 1 : Fin (n + 2) → ℕ) = 1 := S_single _ _
    refine ⟨Pi.single 0 1, Pi.single 1 2, Pi.single 0 1, Or.inr ⟨by omega, by omega⟩, ?_⟩
    rintro (h | h)
    · have h0 := h 0
      simp at h0
    · omega
