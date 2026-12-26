module

public import OreTree.Moves

/-!
# Adding two vertices with many neighbours to a tree
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

namespace RT
variable {par : V → V} {U : Finset V} {r : V}

theorem dg_pos (h : RT G par U r) (h2 : 2 ≤ #U) {v : V} (_hv : v ∈ U) : 1 ≤ dg par U r v := by
  by_cases e : v = r
  · subst e
    by_contra h0
    have h0 : kids par U v v = ∅ := by simpa [dg] using h0
    have : ∀ k, ∀ x ∈ U, par^[k] x = v → x = v := by
      intro k
      induction k with
      | zero => intro x _ hx; exact hx
      | succ k ih =>
        intro x hx hk
        have h1 := ih (par x) (h.par_mem x hx) (by simpa using hk)
        by_contra hne
        have : x ∈ kids par U v v := mem_kids.2 ⟨hx, hne, h1⟩
        rw [h0] at this; exact absurd this (notMem_empty x)
    have h3 : U ⊆ {v} := fun x hx => by
      obtain ⟨k, hk⟩ := h.reach x hx
      exact mem_singleton.2 (this k x hx hk)
    have := card_le_card h3
    simp at this; omega
  · simp [dg, e]

/-- `d` is the degree function of a tree on `U` together with `y`, `z`, one of them with degree 3 and one a leaf. -/
def Ext (G : SimpleGraph V) (U : Finset V) (d : V → ℕ) (y z : V) : Prop :=
  ∃ g r, RT G g (insert y (insert z U)) r ∧ (∀ x ∈ U, dg g (insert y (insert z U)) r x = d x) ∧
    dg g (insert y (insert z U)) r z = 3 ∧ dg g (insert y (insert z U)) r y = 1

/-- The case of a tree edge inside the neighbourhood of `z`. -/
theorem two_aux (h : RT G par U r) {Y Z : Finset V} {y z : V} (hY : ∀ v ∈ Y, v ∈ U ∧ G.Adj y v)
    (hZ : ∀ v ∈ Z, v ∈ U ∧ G.Adj z v) (hy : y ∉ U) (hz : z ∉ U) (hyz : y ≠ z)
    (hM : ∀ v ∈ Y ∩ Z, 2 ≤ dg par U r v)
    (n1 : ¬ Ext G U (dg par U r) y z) (n2 : ¬ Ext G U (dg par U r) z y)
    {b : V} (hb : b ∈ Z) (hbr : b ≠ r) (hpb : par b ∈ Z) : #Y + #Z ≤ #U + 1 := by
  have hbU := (hZ b hb).1
  obtain ⟨g, h1, h2, h3, -⟩ := h.reroot (h.par_mem b hbU)
  set a := par b with ha
  have hab : b ≠ a := (h.par_ne hbU hbr).symm
  have gb : g b = a := h3 b hbU (fun k hk => hbr (h.periodic hbU (Nat.succ_pos k) (by simpa using hk)))
  -- no child in Z has its parent in Y
  have c1 : ∀ w ∈ U, w ≠ a → w ≠ b → g w ∈ Y → w ∉ Z := by
    intro w hw hwa hwb hp hwZ
    obtain ⟨g', k1, k2, k3, k4⟩ := h1.extend hbU hab gb hw hwa hwb hy hz hyz (hZ a hpb).2 (hZ b hb).2 (hZ w hwZ).2
      (hY _ hp).2
    exact n1 ⟨g', a, k1, fun x hx => (k2 x hx).trans (h2 x hx), k3, k4⟩
  have c2' : ∀ w1 ∈ U, ∀ w2 ∈ U, w1 ≠ w2 → w1 ≠ a → w2 ≠ a → w1 ∈ Y → w2 ∈ Y → w2 ∉ Z → g w1 ∈ Y ∩ Z →
      g w2 ∈ Y ∩ Z → ∃ k, g^[k] (g w1) = w2 := by
    intro w1 hw1 w2 hw2 hne ha1 ha2 y1 y2 z2 p1 p2
    by_contra hk
    push Not at hk
    obtain ⟨g', k1, k2, k3, -⟩ := h1.reroot (h1.par_mem w1 hw1)
    have e1 : g' w1 = g w1 :=
      k3 w1 hw1 (fun k hk => ha1 (h1.periodic hw1 (Nat.succ_pos k) (by simpa using hk)))
    have e2 : g' w2 = g w2 := k3 w2 hw2 hk
    have m1 := mem_inter.1 p1
    have m2 := mem_inter.1 p2
    obtain ⟨g'', l1, l2, l3, l4⟩ := k1.extend hw1 (h1.par_ne hw1 ha1).symm e1 hw2 (fun e => z2 (e ▸ m1.2)) hne.symm
      hz hy hyz.symm (hY _ m1.1).2 (hY _ y1).2 (hY _ y2).2 (by rw [e2]; exact (hZ _ m2.2).2)
    exact n2 ⟨g'', _, l1, fun x hx => ((l2 x hx).trans (k2 x hx)).trans (h2 x hx), l3, l4⟩
  have c2 : ∀ w1 ∈ U, ∀ w2 ∈ U, w1 ≠ a → w2 ≠ a → w1 ∈ Y → w2 ∈ Y → w1 ∉ Z → w2 ∉ Z → g w1 ∈ Y ∩ Z →
      g w2 ∈ Y ∩ Z → w1 = w2 := by
    intro w1 hw1 w2 hw2 a1 a2 y1 y2 z1 z2 p1 p2
    by_contra hne
    obtain ⟨k, hk⟩ := c2' w1 hw1 w2 hw2 hne a1 a2 y1 y2 z2 p1 p2
    obtain ⟨l, hl⟩ := c2' w2 hw2 w1 hw1 (Ne.symm hne) a2 a1 y2 y1 z1 p2 p1
    refine a1 (h1.periodic hw1 (m := (l + 1) + (k + 1)) (by omega) ?_)
    rw [Function.iterate_add_apply, Function.iterate_succ_apply g k, hk, Function.iterate_succ_apply, hl]
  have c3 : ∀ u ∈ Y ∩ Z, ∃ w ∈ U, w ≠ a ∧ w ≠ b ∧ g w = u := by
    intro u hu
    have hu1 := hM u hu
    have huU := (hY u (mem_inter.1 hu).1).1
    rw [← h2 u huU] at hu1
    by_cases e : u = a
    · rw [e] at hu1
      have : 2 ≤ #(kids g U a a) := by simpa [dg] using hu1
      obtain ⟨w, hw, hwb⟩ := exists_mem_ne this b
      obtain ⟨k1, k2, k3⟩ := mem_kids.1 hw
      exact ⟨w, k1, k2, hwb, k3.trans e.symm⟩
    · have : 0 < #(kids g U a u) := by simp only [dg, ite_eq_right e] at hu1; omega
      obtain ⟨w, hw⟩ := card_pos.1 this
      obtain ⟨k1, k2, k3⟩ := mem_kids.1 hw
      exact ⟨w, k1, k2, fun h => e (by rw [← k3, h, gb]), k3⟩
  choose! c k1 k2 k3 k4 using c3
  have inj : Set.InjOn c (Y ∩ Z : Finset V) := fun u hu v hv e => by rw [← k4 u hu, ← k4 v hv, e]
  have sub : (Y ∩ Z).image c ⊆ (U \ (Y ∪ Z)) ∪ ((Y ∩ Z).image c).filter (· ∈ Y) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
    have := c1 _ (k1 u hu) (k2 u hu) (k3 u hu) (by rw [k4 u hu]; exact (mem_inter.1 hu).1)
    by_cases e : c u ∈ Y
    · exact mem_union_right _ (mem_filter.2 ⟨hw, e⟩)
    · exact mem_union_left _ (by simp [k1 u hu, e, this])
  have one : #(((Y ∩ Z).image c).filter (· ∈ Y)) ≤ 1 := by
    refine card_le_one.2 fun w1 hw1 w2 hw2 => ?_
    obtain ⟨m1, y1⟩ := mem_filter.1 hw1
    obtain ⟨m2, y2⟩ := mem_filter.1 hw2
    obtain ⟨u, hu, rfl⟩ := mem_image.1 m1
    obtain ⟨v, hv, rfl⟩ := mem_image.1 m2
    have z1 := c1 _ (k1 u hu) (k2 u hu) (k3 u hu) (by rw [k4 u hu]; exact (mem_inter.1 hu).1)
    have z2 := c1 _ (k1 v hv) (k2 v hv) (k3 v hv) (by rw [k4 v hv]; exact (mem_inter.1 hv).1)
    exact c2 _ (k1 u hu) _ (k1 v hv) (k2 u hu) (k2 v hv) y1 y2 z1 z2 (by rwa [k4 u hu]) (by rwa [k4 v hv])
  have t1 := card_le_card sub
  rw [card_image_of_injOn inj] at t1
  have t2 := card_union_le (U \ (Y ∪ Z)) (((Y ∩ Z).image c).filter (· ∈ Y))
  have t3 := card_union_add_card_inter Y Z
  have t4 : #(U \ (Y ∪ Z)) + #(Y ∪ Z) = #U := card_sdiff_add_card_eq_card
    (union_subset (fun v hv => (hY v hv).1) (fun v hv => (hZ v hv).1))
  omega

/-- Two outside vertices with at least `|U| + 2` neighbours in the tree can be added. -/
theorem two (h : RT G par U r) (h2 : 2 ≤ #U) {Y Z : Finset V} {y z : V} (hY : ∀ v ∈ Y, v ∈ U ∧ G.Adj y v)
    (hZ : ∀ v ∈ Z, v ∈ U ∧ G.Adj z v) (hy : y ∉ U) (hz : z ∉ U) (hyz : y ≠ z) (hc : #U + 2 ≤ #Y + #Z) :
    (∃ a ∈ Y ∩ Z, dg par U r a = 1) ∨ Ext G U (dg par U r) y z ∨ Ext G U (dg par U r) z y := by
  by_contra hn
  push Not at hn
  obtain ⟨n0, n1, n2⟩ := hn
  have hM : ∀ v ∈ Y ∩ Z, 2 ≤ dg par U r v := fun v hv => by
    have := h.dg_pos h2 (hY v (mem_inter.1 hv).1).1
    have := n0 v hv
    omega
  have iZ : ∀ b ∈ Z, b ≠ r → par b ∉ Z := fun b hb hbr hp => by
    have := h.two_aux hY hZ hy hz hyz hM n1 n2 hb hbr hp; omega
  have iY : ∀ b ∈ Y, b ≠ r → par b ∉ Y := fun b hb hbr hp => by
    have := h.two_aux hZ hY hz hy hyz.symm (by rwa [inter_comm]) n2 n1 hb hbr hp; omega
  have c3 : ∀ u ∈ Y ∩ Z, ∃ w ∈ U, w ≠ r ∧ par w = u := by
    intro u hu
    have hu1 := hM u hu
    have : 0 < #(kids par U r u) := by simp only [dg] at hu1; split_ifs at hu1 <;> omega
    obtain ⟨w, hw⟩ := card_pos.1 this
    obtain ⟨k1, k2, k3⟩ := mem_kids.1 hw
    exact ⟨w, k1, k2, k3⟩
  choose! c k1 k2 k4 using c3
  have inj : Set.InjOn c (Y ∩ Z : Finset V) := fun u hu v hv e => by rw [← k4 u hu, ← k4 v hv, e]
  have t1 : #((Y ∩ Z).image c) ≤ #(U \ (Y ∪ Z)) := by
    refine card_le_card fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
    have a1 : c u ∉ Y := fun e => iY _ e (k2 u hu) (by rw [k4 u hu]; exact (mem_inter.1 hu).1)
    have a2 : c u ∉ Z := fun e => iZ _ e (k2 u hu) (by rw [k4 u hu]; exact (mem_inter.1 hu).2)
    simp [k1 u hu, a1, a2]
  rw [card_image_of_injOn inj] at t1
  have t3 := card_union_add_card_inter Y Z
  have t4 : #(U \ (Y ∪ Z)) + #(Y ∪ Z) = #U := card_sdiff_add_card_eq_card
    (union_subset (fun v hv => (hY v hv).1) (fun v hv => (hZ v hv).1))
  omega

end RT
end OreTree
