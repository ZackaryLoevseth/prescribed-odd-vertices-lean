module

public import OreTree.Extend

/-!
# Trees known by their degrees

`Tr G U d` says that `G` has a tree with vertex set `U` in which each `v ∈ U` has degree `d v`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V]

/-- `G` has a tree on the vertex set `U` with the degrees `d`. -/
def Tr (G : SimpleGraph V) (U : Finset V) (d : V → ℕ) : Prop :=
  ∃ par r, RT G par U r ∧ ∀ v ∈ U, dg par U r v = d v

variable {G : SimpleGraph V} {U W : Finset V} {d e : V → ℕ}

namespace Tr

theorem congr (h : Tr G U d) (he : ∀ v ∈ U, d v = e v) : Tr G U e := by
  obtain ⟨p, r, h1, h2⟩ := h
  exact ⟨p, r, h1, fun v hv => (h2 v hv).trans (he v hv)⟩

theorem single (v : V) (h : d v = 0) : Tr G {v} d := by
  refine ⟨id, v, RT.single v, fun w hw => ?_⟩
  have := mem_singleton.1 hw; subst this
  have : kids id {w} w w = ∅ := by ext x; simp only [mem_kids, mem_singleton, notMem_empty]; tauto
  simp [dg, this, h]

theorem root (h : Tr G U d) {p : V} (hp : p ∈ U) : ∃ par, RT G par U p ∧ ∀ v ∈ U, dg par U p v = d v := by
  obtain ⟨q, r, h1, h2⟩ := h
  obtain ⟨g, h3, h4, -⟩ := h1.reroot hp
  exact ⟨g, h3, fun v hv => (h4 v hv).trans (h2 v hv)⟩

theorem sum (h : Tr G U d) : ∑ v ∈ U, d v + 2 = 2 * #U := by
  obtain ⟨p, r, h1, h2⟩ := h
  rw [← h1.sum_dg, sum_congr rfl h2]

/-- Join two disjoint trees by an edge. -/
theorem join (h : Tr G U d) (h' : Tr G W d) (hd : Disjoint U W) {u w : V} (hu : u ∈ U) (hw : w ∈ W)
    (a : G.Adj w u) : Tr G (U ∪ W) (fun x => d x + if x = u ∨ x = w then 1 else 0) := by
  obtain ⟨p, r, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'.root hw
  obtain ⟨g, k1, k2, k3⟩ := h1.join h1' hd hu a
  refine ⟨g, r, k1, fun x hx => ?_⟩
  rcases mem_union.1 hx with hx | hx
  · have : x ≠ w := fun e => (disjoint_left.1 hd) hx (e ▸ hw)
    rw [k2 x hx, h2 x hx]; simp [this]
  · have : x ≠ u := fun e => (disjoint_left.1 hd) hu (e ▸ hx)
    rw [k3 x hx, h2' x hx]; simp [this]

/-- Hang a new leaf `y` on `u`. -/
theorem leaf (h : Tr G U d) {u y : V} (hu : u ∈ U) (hy : y ∉ U) (a : G.Adj y u) :
    Tr G (insert y U) (fun x => if x = y then 1 else d x + if x = u then 1 else 0) := by
  obtain ⟨p, r, h1, h2⟩ := h
  obtain ⟨k1, k2, k3⟩ := h1.leaf hu hy a
  refine ⟨_, r, k1, fun x hx => ?_⟩
  rcases mem_insert.1 hx with rfl | hx
  · simp [k3]
  · have : x ≠ y := fun e => hy (e ▸ hx)
    rw [k2 x hx, h2 x hx]; simp [this]

theorem pos (h : Tr G U d) (h2 : 2 ≤ #U) {v : V} (hv : v ∈ U) : 1 ≤ d v := by
  obtain ⟨p, r, k1, k2⟩ := h
  rw [← k2 v hv]; exact k1.dg_pos h2 hv

variable [Fintype V] [DecidableRel G.Adj]

theorem deg_split (U : Finset V) (y : V) :
    G.degree y = #{v ∈ U | G.Adj y v} + #{v ∈ Uᶜ | G.Adj y v} := by
  rw [← G.card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · congr 1; ext v; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_compl]; tauto
  · rw [disjoint_left]; simp only [mem_filter, mem_compl]; tauto

/-- `b_U(y)` of Section 1. -/
def b (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : V → ℕ) (y : V) : ℤ :=
  ∑ v ∈ U with G.Adj y v, (2 - (d v : ℤ))

/-- The number of omitted neighbours. -/
def dR (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (y : V) : ℕ := #{v ∈ Uᶜ | G.Adj y v}

/-- Section 1: the rooted insertion. -/
theorem insertion (h : Tr G U d) {p y : V} (hp : p ∈ U) (hy : y ∉ U)
    (hO : ¬ G.Adj p y → Fintype.card V + 1 ≤ G.degree p + G.degree y)
    (hc : G.Adj p y ∨ (dR G U p : ℤ) + dR G U y + b G U d y < #Uᶜ + 2) :
    Tr G (insert y U) (fun x => if x = y then 1 else d x + if x = p then 1 else 0) := by
  by_cases a : G.Adj p y
  · exact h.leaf hp hy a.symm
  replace hc := hc.resolve_left a
  replace hO := hO a
  obtain ⟨par, h1, h2⟩ := h.root hp
  by_contra hn
  have no : ∀ u ∈ U, u ≠ p → G.Adj p u → ¬ G.Adj y (par u) := by
    intro u hu hup a1 a2
    obtain ⟨g, k1, k2, k3⟩ := h1.insertAt hu hup a1.symm hy a2
    refine hn ⟨g, p, k1, fun x hx => ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · simp [k3]
    · have : x ≠ y := fun e => hy (e ▸ hx)
      rw [k2 x hx, h2 x hx]; simp [this]
  have e1 := deg_split (G := G) U p
  have e2 := deg_split (G := G) U y
  have e3 : #U + #Uᶜ = Fintype.card V := card_add_card_compl U
  have e4 : (∑ v ∈ U with G.Adj y v, (#(kids par U p v) : ℤ)) = #{v ∈ U | G.Adj y v} - b G U d y := by
    rw [b, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨hv, av⟩ := mem_filter.1 hv
    have : v ≠ p := fun e => a (e ▸ av.symm)
    rw [← h2 v hv]; simp only [dg, ite_eq_right this]; push_cast; ring
  have e5 := RT.sum_kids (par := par) (U := U) (r := p) {v ∈ U | G.Adj y v}
  have e6 : #{v ∈ U | G.Adj p v} + #{w ∈ U | w ≠ p ∧ par w ∈ U.filter (G.Adj y ·)} ≤ #(U.erase p) := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun x hx => ?_
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨k1, k2⟩ := mem_filter.1 hx; exact mem_erase.2 ⟨k2.ne.symm, k1⟩
      · obtain ⟨k1, k2, -⟩ := mem_filter.1 hx; exact mem_erase.2 ⟨k2, k1⟩
    · rw [disjoint_left]; intro x hx hx'
      obtain ⟨k1, k2⟩ := mem_filter.1 hx
      obtain ⟨-, k3, k4⟩ := mem_filter.1 hx'
      exact no x k1 k3 k2 (mem_filter.1 k4).2
  rw [card_erase_of_mem hp] at e6
  have e7 := card_pos.2 ⟨p, hp⟩
  have e8 : (#{w ∈ U | w ≠ p ∧ par w ∈ U.filter (G.Adj y ·)} : ℤ) = #{v ∈ U | G.Adj y v} - b G U d y := by
    rw [← e4, ← e5]; push_cast; rfl
  simp only [dR] at hc
  omega

end Tr
end OreTree
