module

public import OreTree.Start

/-!
# The starting position, one path

The path is changed until its free end has a neighbour in `A`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- `l` is a Hamilton path of `X` with last vertex `z`. -/
structure HP (G : SimpleGraph V) (X : Finset V) (z : V) (l : List V) : Prop where
  chain : l.IsChain G.Adj
  nodup : l.Nodup
  mem : ∀ v, v ∈ l ↔ v ∈ X
  last : l.getLast? = some z

theorem HP.perm {X : Finset V} {z : V} {l m : List V} (h : HP G X z l) (e : l.Perm m) (h1 : m.IsChain G.Adj)
    (h2 : m.getLast? = some z) : HP G X z m :=
  ⟨h1, e.nodup_iff.1 h.nodup, fun v => e.mem_iff.symm.trans (h.mem v), h2⟩

theorem last_app {l : List V} {b : V} {m : List V} : (l ++ b :: m).getLast? = (b :: m).getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil (l := b :: m) (by simp)]; rfl

variable [Fintype V] [DecidableRel G.Adj]

theorem HP.count {X : Finset V} {z : V} {l : List V} (h : HP G X z l) (w : V) : cn G w l = #{x ∈ X | G.Adj w x} := by
  have eX : l.toFinset = X := by ext v; rw [List.mem_toFinset, h.mem]
  rw [cn, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.nodup.filter _), List.toFinset_filter, eX]
  simp

theorem HP.length {X : Finset V} {z : V} {l : List V} (h : HP G X z l) : l.length = #X := by
  have eX : l.toFinset = X := by ext v; rw [List.mem_toFinset, h.mem]
  rw [← eX, List.toFinset_card_of_nodup h.nodup]

/-- A Hamilton path of the complement of `A` from `z` to a vertex with a neighbour in `A`. -/
theorem HP.good (hO : Ore G) {A : Finset V} {z : V} (hz : z ∉ A) (hA : A.Nonempty) {l : List V} (h : HP G Aᶜ z l) :
    ∃ u p, HP G Aᶜ z (u :: p) ∧ ∃ a ∈ A, G.Adj u a := by
  by_contra hn
  push Not at hn
  have hc := card_add_card_compl A
  -- the first vertex never has a neighbour in `A`
  have first : ∀ u p, HP G Aᶜ z (u :: p) → G.degree u = #{v ∈ Aᶜ | G.Adj u v} := fun u p hp => by
    rw [Tr.deg_split A u, card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => hn u p hp v hv), zero_add]
  have low : ∀ u p, HP G Aᶜ z (u :: p) → #{v ∈ Aᶜ | G.Adj u v} + 1 ≤ #(Aᶜ) := fun u p hp => by
    have : #{v ∈ Aᶜ | G.Adj u v} ≤ #((Aᶜ).erase u) := card_le_card fun v hv => by
      simp only [mem_filter] at hv; exact mem_erase.2 ⟨hv.2.ne.symm, hv.1⟩
    have hu : u ∈ Aᶜ := (hp.mem u).1 (by simp)
    rw [card_erase_of_mem hu] at this
    have := card_pos.2 ⟨u, hu⟩
    omega
  have sumO : ∀ u p, HP G Aᶜ z (u :: p) → ∀ w, u ≠ w → ¬ G.Adj u w →
      #(Aᶜ) + 1 ≤ #{v ∈ Aᶜ | G.Adj u v} + #{v ∈ Aᶜ | G.Adj w v} := fun u p hp w hne hna => by
    have o := hO u w hne hna
    rw [first u p hp, Tr.deg_split A w] at o
    have : #{v ∈ A | G.Adj w v} ≤ #A := card_le_card (filter_subset _ _)
    omega
  -- a Hamilton cycle
  obtain ⟨u, p, rfl⟩ : ∃ u p, l = u :: p := by
    cases l with
    | nil => have := h.last; simp at this
    | cons u p => exact ⟨u, p, rfl⟩
  obtain ⟨a, ha⟩ := hA
  have uX : u ∉ A := by simpa using (h.mem u).1 (by simp)
  have huz : u ≠ z := by
    rintro rfl
    have hp : p = [] := by
      cases p with
      | nil => rfl
      | cons b p =>
        exfalso
        have k := h.last
        rw [List.getLast?_cons_cons] at k
        exact (List.nodup_cons.1 h.nodup).1 (List.mem_of_mem_getLast? k)
    subst hp
    have o := hO u a (fun e => uX (e ▸ ha)) (hn u [] h a ha)
    rw [first u [] h] at o
    have c := h.length
    have := low u [] h
    have := G.degree_lt_card_verts a
    simp at c; omega
  have cyc : ∃ c q, HP G Aᶜ z (c :: q) ∧ G.Adj c z := by
    by_cases uz : G.Adj u z
    · exact ⟨u, p, h, uz⟩
    have o := sumO u p h z huz uz
    rw [← h.count, ← h.count] at o
    have hl : u :: p ≠ [] := by simp
    have la : (u :: p).getLast hl = z := by
      have := h.last; rw [List.getLast?_eq_getLast_of_ne_nil hl] at this; simpa using this
    obtain ⟨l1, x, y, l2, e, h1, h2⟩ := exists_split (G.Adj z) (G.Adj u) (u :: p) hl (by
      rw [la]
      simp only [List.head_cons, G.irrefl, ite_false, h.length]
      simp only [cn] at o; omega)
    have e' : u :: p = (l1 ++ [x]) ++ y :: l2 := by rw [e]; simp
    have ch := h.chain
    rw [e'] at ch
    obtain ⟨ch1, ch2, -⟩ := List.isChain_append.1 ch
    have hd : (l1 ++ [x]).head? = some u := by
      have := congrArg List.head? e
      cases l1 <;> simp at this ⊢ <;> exact this.symm
    have k : HP G Aᶜ z ((l1 ++ [x]).reverse ++ y :: l2) := by
      refine h.perm ?_ (chain_append (chain_reverse ch1) ch2 ?_) ?_
      · rw [e']; exact (List.reverse_perm (l1 ++ [x])).symm.append_right _
      · rw [List.getLast?_reverse, hd]; simpa using h2
      · rw [last_app, ← h.last, e', last_app]
    have e3 : (l1 ++ [x]).reverse ++ y :: l2 = x :: (l1.reverse ++ y :: l2) := by simp
    rw [e3] at k
    exact ⟨x, _, k, h1.symm⟩
  obtain ⟨c, q, hq, cz⟩ := cyc
  have cX : c ∉ A := by simpa using (hq.mem c).1 (by simp)
  -- a vertex other than `z` with a neighbour in `A`
  obtain ⟨x, hx, hxz, b, hb, xb⟩ : ∃ x ∈ c :: q, x ≠ z ∧ ∃ b ∈ A, G.Adj x b := by
    by_contra hno
    push Not at hno
    have o := hO c a (fun e => cX (e ▸ ha)) (hn c q hq a ha)
    rw [first c q hq] at o
    have := low c q hq
    have : G.degree a ≤ #A := by
      rw [← G.card_neighborFinset_eq_degree]
      calc #(G.neighborFinset a) ≤ #(insert z (A.erase a)) := card_le_card fun v hv => by
            rw [SimpleGraph.mem_neighborFinset] at hv
            by_cases vz : v = z
            · simp [vz]
            · refine mem_insert_of_mem (mem_erase.2 ⟨hv.ne.symm, ?_⟩)
              by_contra vA
              exact hno v ((hq.mem v).2 (by simpa using vA)) vz a ha hv.symm
        _ ≤ #(A.erase a) + 1 := card_insert_le _ _
        _ = #A := by rw [card_erase_of_mem ha]; have := card_pos.2 ⟨a, ha⟩; omega
    omega
  obtain ⟨l1, l2, e⟩ := List.append_of_mem hx
  cases l1 with
  | nil =>
    rw [List.nil_append] at e
    exact hn x l2 (e ▸ hq) b hb xb
  | cons c' m =>
    have : c = c' := by simpa using congrArg List.head? e
    subst this
    cases l2 with
    | nil =>
      have := hq.last
      rw [e, last_app] at this
      exact hxz (by simpa using this)
    | cons y m2 =>
      have e' : c :: q = (c :: m ++ [x]) ++ y :: m2 := by rw [e]; simp
      have ch := hq.chain
      rw [e'] at ch
      obtain ⟨ch1, ch2, ch3⟩ := List.isChain_append.1 ch
      have xy : G.Adj x y := ch3 x (by rw [List.getLast?_append]; rfl) y rfl
      have cm : (c :: m).IsChain G.Adj := (List.isChain_append.1 ch1).1
      have xm : (x :: (c :: m).reverse).IsChain G.Adj := by
        have := chain_reverse ch1
        simpa using this
      have lz : (y :: m2).getLast? = some z := by rw [← hq.last, e', last_app]
      have nd := hq.nodup
      rw [e'] at nd
      have cy : c ≠ y := (List.nodup_append.1 nd).2.2 c (by simp) y (by simp)
      by_cases hcy : G.Adj c y
      · have k : HP G Aᶜ z (x :: (c :: m).reverse ++ y :: m2) := by
          refine hq.perm ?_ (chain_append xm ch2 ?_) (by rw [last_app, lz])
          · rw [e']
            refine List.Perm.append_right _ ?_
            have := (List.reverse_perm (c :: m ++ [x])).symm
            simpa using this
          · have : (x :: (c :: m).reverse).getLast? = some c := by
              rw [List.reverse_cons, ← List.cons_append, List.getLast?_append]; rfl
            rw [this]; simpa using hcy
        exact hn x _ k b hb xb
      · have o := sumO c q hq y cy hcy
        have lcq := hq.length
        rw [← hq.count, ← hq.count, ← lcq, e'] at o
        simp only [cn, List.countP_append, List.length_append] at o
        have hl1 : c :: m ++ [x] ≠ [] := by simp
        have hl2 : y :: m2 ≠ [] := by simp
        have g1 : (c :: m ++ [x]).getLast hl1 = x := by simp
        have g2 : (y :: m2).getLast hl2 = z := by
          rw [List.getLast?_eq_getLast_of_ne_nil hl2] at lz; simpa using lz
        have hd1 : (c :: m ++ [x]).head hl1 = c := rfl
        by_cases big : (c :: m ++ [x]).length + 1 ≤ (c :: m ++ [x]).countP (fun v => G.Adj c v) +
            (c :: m ++ [x]).countP (fun v => G.Adj y v)
        · obtain ⟨r1, s, t, r2, f, h1, h2⟩ := exists_split (G.Adj y) (G.Adj c) _ hl1 (by
            rw [g1, hd1]; simp only [G.irrefl, ite_false]
            have : (if G.Adj y x then 1 else 0) ≤ 1 := by split_ifs <;> simp
            omega)
          have f' : c :: m ++ [x] = (r1 ++ [s]) ++ t :: r2 := by rw [f]; simp
          rw [f'] at ch1
          obtain ⟨d1, d2, -⟩ := List.isChain_append.1 ch1
          have hd : (r1 ++ [s]).head? = some c := by
            have := congrArg List.head? f
            cases r1 <;> simp at this ⊢ <;> exact this.symm
          have hr : (t :: r2).reverse.head? = some x := by
            have k := congrArg List.getLast? f'
            rw [last_app, last_app] at k
            rw [List.head?_reverse, ← k]; rfl
          have k : HP G Aᶜ z ((t :: r2).reverse ++ (r1 ++ [s]) ++ y :: m2) := by
            refine hq.perm ?_ (chain_append (chain_append (chain_reverse d2) d1 ?_) ch2 ?_) (by rw [last_app, lz])
            · rw [e', f']
              refine List.Perm.append_right _ ?_
              exact List.perm_append_comm.trans ((List.reverse_perm (t :: r2)).symm.append_right _)
            · rw [List.getLast?_reverse, hd]; simpa using h2.symm
            · rw [List.getLast?_append]; simpa using h1.symm
          obtain ⟨w, hw⟩ : ∃ w, (t :: r2).reverse = x :: w := by
            cases k : (t :: r2).reverse with
            | nil => rw [k] at hr; simp at hr
            | cons a w => rw [k] at hr; simp at hr; exact ⟨w, by rw [hr]⟩
          rw [hw] at k
          exact hn x _ k b hb xb
        · simp only [List.countP_append, List.length_append] at big
          obtain ⟨r1, s, t, r2, f, h1, h2⟩ := exists_split (G.Adj c) (G.Adj y) _ hl2 (by
            rw [g2]; simp only [List.head_cons, G.irrefl, ite_false]
            have : (if G.Adj c z then 1 else 0) ≤ 1 := by split_ifs; simp
            omega)
          have f' : y :: m2 = (r1 ++ [s]) ++ t :: r2 := by rw [f]; simp
          rw [f'] at ch2
          obtain ⟨d1, d2, -⟩ := List.isChain_append.1 ch2
          have hd : (r1 ++ [s]).head? = some y := by
            have := congrArg List.head? f
            cases r1 <;> simp at this ⊢ <;> exact this.symm
          have k : HP G Aᶜ z (x :: (c :: m).reverse ++ ((r1 ++ [s]).reverse ++ t :: r2)) := by
            refine hq.perm ?_ (chain_append xm (chain_append (chain_reverse d1) d2 ?_) ?_) ?_
            · rw [e', f']
              refine List.Perm.append ?_ ((List.reverse_perm (r1 ++ [s])).symm.append_right _)
              have := (List.reverse_perm (c :: m ++ [x])).symm
              simpa using this
            · rw [List.getLast?_reverse, hd]; simpa using h2
            · have : (x :: (c :: m).reverse).getLast? = some c := by
                rw [List.reverse_cons, ← List.cons_append, List.getLast?_append]; rfl
              rw [this]; simpa using h1
            · rw [← List.append_assoc, last_app, ← lz, f', last_app]
          exact hn x _ k b hb xb

end OreTree
