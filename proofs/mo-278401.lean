import OMAStatements.S_mo_278401
import Mathlib

-- Problem mo-278401: the least n such that every r-colouring of the edges of K_n has a
-- monochromatic cycle is 2r + 1.
-- Upstream: https://mathoverflow.net/questions/278401
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch.
-- n = 2r + 1 forces a cycle: K_{2r+1} has r(2r+1) edges, so some colour has more than 2r edges;
-- an acyclic graph extends to a spanning tree, which has exactly 2r edges.
-- n <= 2r does not: pair the vertices as {2c, 2c+1}.  Colour the edge between a < b by a/2 if
-- they are in the same pair, by the pair of b if a and b have the same parity, and by the pair of
-- a otherwise.  In colour c every vertex outside the pair c has at most one neighbour (`nbr_unique`),
-- so colour c is a double star with centres 2c, 2c+1; a cycle would contain a vertex outside the
-- pair, and a vertex on a cycle has two different neighbours.

namespace OMA.Proof278401

/-- Colour of the pair `a ≤ b`. -/
def colNat (a b : ℕ) : ℕ :=
  if a / 2 = b / 2 then a / 2 else if a % 2 = b % 2 then b / 2 else a / 2

def colSym (i j : ℕ) : ℕ := colNat (min i j) (max i j)

theorem colSym_comm (i j : ℕ) : colSym i j = colSym j i := by
  unfold colSym; rw [min_comm, max_comm]

theorem colSym_lt {n r : ℕ} (hn : n ≤ 2 * r) {i j : ℕ} (hi : i < n) (hj : j < n) :
    colSym i j < r := by
  unfold colSym colNat
  have h1 : min i j < n := lt_of_le_of_lt (min_le_left _ _) hi
  have h2 : max i j < n := max_lt hi hj
  split_ifs <;> omega

theorem nbr_unique (c w x : ℕ) (hw : w / 2 ≠ c) (hwx : w ≠ x) (h : colSym w x = c) :
    x = if w / 2 < c then 2 * c + w % 2 else 2 * c + 1 - w % 2 := by
  unfold colSym colNat at h
  rcases le_total w x with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at h
    split_ifs at h <;> split_ifs <;> omega
  · rw [min_eq_right hle, max_eq_left hle] at h
    split_ifs at h <;> split_ifs <;> omega

/-- The colouring of `K_n` for `n ≤ 2 r`. -/
def col (n r : ℕ) (hn : n ≤ 2 * r) : Sym2 (Fin n) → Fin r :=
  Sym2.lift ⟨fun i j => ⟨colSym i.val j.val, colSym_lt hn i.isLt j.isLt⟩, fun i j => by
    apply Fin.ext
    exact colSym_comm _ _⟩

theorem acyclic (n r : ℕ) (hn : n ≤ 2 * r) (c : Fin r) :
    (SimpleGraph.fromEdgeSet {e | col n r hn e = c}).IsAcyclic := by
  intro v p hp
  have h3 := hp.three_le_length
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen : p.support.tail.length = p.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
  obtain ⟨w, hw, hwc⟩ : ∃ w ∈ p.support.tail, w.val / 2 ≠ c.val := by
    by_contra hall
    push_neg at hall
    have hsub : p.support.tail.toFinset ⊆
        Finset.univ.filter (fun w : Fin n => w.val / 2 = c.val) := by
      intro w hw
      rw [List.mem_toFinset] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall w hw⟩
    have hcard : (Finset.univ.filter (fun w : Fin n => w.val / 2 = c.val)).card ≤ 2 := by
      have hinj : Set.InjOn (fun w : Fin n => w.val % 2)
          (Finset.univ.filter (fun w : Fin n => w.val / 2 = c.val) : Set (Fin n)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have hab' : a.val % 2 = b.val % 2 := hab
        apply Fin.ext
        omega
      have h5 := Finset.card_le_card_of_injOn (fun w : Fin n => w.val % 2)
        (s := Finset.univ.filter (fun w : Fin n => w.val / 2 = c.val)) (t := Finset.range 2)
        (fun w _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))) hinj
      simpa using h5
    have h4 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, hlen] at h4
    omega
  have hwsupp : w ∈ p.support := List.mem_of_mem_tail hw
  obtain ⟨q, hq⟩ : ∃ q : (SimpleGraph.fromEdgeSet {e | col n r hn e = c}).Walk w w, q.IsCycle :=
    ⟨_, hp.rotate hwsupp⟩
  have hadj1 := q.adj_snd hq.not_nil
  have hadj2 := q.adj_penultimate hq.not_nil
  have hne := hq.snd_ne_penultimate
  rw [SimpleGraph.fromEdgeSet_adj] at hadj1 hadj2
  have e1 : colSym w.val q.snd.val = c.val := congrArg Fin.val hadj1.1
  have e2 : colSym w.val q.penultimate.val = c.val := by
    rw [colSym_comm]
    exact congrArg Fin.val hadj2.1
  have n1 : w.val ≠ q.snd.val := fun h => hadj1.2 (Fin.ext h)
  have n2 : w.val ≠ q.penultimate.val := fun h => hadj2.2 (Fin.ext h).symm
  have u1 := nbr_unique c.val w.val q.snd.val hwc n1 e1
  have u2 := nbr_unique c.val w.val q.penultimate.val hwc n2 e2
  exact hne (Fin.ext (u1.trans u2.symm))

theorem not_forces (r n : ℕ) (hn : n ≤ 2 * r) : ¬ OMA.S_mo_278401.ForcesMonoCycle r n := by
  intro h
  obtain ⟨c, hc⟩ := h (col n r hn)
  exact hc (acyclic n r hn c)

theorem forces (r : ℕ) (hr : 1 ≤ r) : OMA.S_mo_278401.ForcesMonoCycle r (2 * r + 1) := by
  intro col
  by_contra hcon
  push_neg at hcon
  have hcard : (⊤ : SimpleGraph (Fin (2 * r + 1))).edgeFinset.card = r * (2 * r + 1) := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.choose_two_right]
    have h2 : (2 * r + 1) * (2 * r + 1 - 1) = r * (2 * r + 1) * 2 := by
      rw [Nat.add_sub_cancel]; ring
    rw [h2, Nat.mul_div_cancel _ (by norm_num)]
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (⊤ : SimpleGraph (Fin (2 * r + 1))).edgeFinset) (t := (Finset.univ : Finset (Fin r)))
    (f := col) (n := 2 * r) (fun e _ => Finset.mem_univ _)
    (by rw [hcard, Finset.card_univ, Fintype.card_fin]; nlinarith)
  obtain ⟨T, hFT, _, hT⟩ :=
    (SimpleGraph.connected_top (V := Fin (2 * r + 1))).exists_isTree_le_of_le_of_isAcyclic
      le_top (hcon c)
  have hTcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_fin] at hTcard
  have h1 : ((Finset.filter (fun e => col e = c)
      (⊤ : SimpleGraph (Fin (2 * r + 1))).edgeFinset : Finset _) :
        Set (Sym2 (Fin (2 * r + 1)))).ncard ≤
      (SimpleGraph.fromEdgeSet {e | col e = c}).edgeSet.ncard := by
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro e he
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨he.2, fun hd =>
      (⊤ : SimpleGraph (Fin (2 * r + 1))).not_isDiag_of_mem_edgeSet he.1 hd⟩
  have h2 : (SimpleGraph.fromEdgeSet {e | col e = c}).edgeSet.ncard ≤ T.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr hFT) (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h1
  have h3 : Nat.card T.edgeSet = T.edgeSet.ncard := by
    first
      | exact Set.Nat.card_coe_set_eq _
      | exact Nat.card_coe_set_eq _
      | rfl
  omega

end OMA.Proof278401

theorem OMA.solution : type_of% @OMA.S_mo_278401.main := by
  intro r hr
  refine ⟨OMA.Proof278401.forces r hr, ?_⟩
  intro n hn
  by_contra hlt
  exact OMA.Proof278401.not_forces r n (by omega) hn
