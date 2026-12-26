module

public import OreTree.Complete

/-!
# End of Section 4: the largest admissible tree is spanning
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset Tr

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U : Finset V} {d : V → ℕ}

/-- Tree edges with no end among the neighbours of `y`, each given by its lower end. -/
def miss (G : SimpleGraph V) [DecidableRel G.Adj] (par : V → V) (U : Finset V) (r y : V) : Finset V :=
  {v ∈ U | v ≠ r ∧ ¬ G.Adj y v ∧ ¬ G.Adj y (par v)}

/-- The count before (8), when the neighbours of `y` are independent in the tree. -/
theorem card_miss {par : V → V} {r y : V} (h : RT G par U r) (hd : ∀ v ∈ U, dg par U r v = d v)
    (hi : ∀ v ∈ U, v ≠ r → G.Adj y v → ¬ G.Adj y (par v)) :
    (#(miss G par U r y) : ℤ) = #U - 1 - 2 * #{v ∈ U | G.Adj y v} + b G U d y := by
  have h1 := h.card_nonroot
  have h2 := RT.sum_kids (par := par) (U := U) (r := r) {v ∈ U | G.Adj y v}
  have h3 : #{w ∈ U | w ≠ r} = #{w ∈ U | w ≠ r ∧ G.Adj y w} +
      #{w ∈ U | w ≠ r ∧ par w ∈ U.filter (G.Adj y ·)} + #(miss G par U r y) := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1; ext v; simp only [miss, mem_union, mem_filter]
      constructor
      · rintro ⟨a, a'⟩; have := h.par_mem v a; tauto
      · tauto
    · rw [disjoint_left]; intro v hv hv'
      simp only [miss, mem_union, mem_filter] at hv hv'; tauto
    · rw [disjoint_left]; intro v hv hv'
      simp only [mem_filter] at hv hv'
      exact hi v hv.1 hv.2.1 hv.2.2 hv'.2.2.2
  have h4 : ∑ v ∈ U with G.Adj y v, (if v = r then 0 else 1) = #{w ∈ U | w ≠ r ∧ G.Adj y w} := by
    rw [card_filter, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases e1 : v = r <;> by_cases e2 : G.Adj y v <;> simp [e1, e2]
  have h5 : (∑ v ∈ U with G.Adj y v, (d v : ℤ)) = 2 * #{v ∈ U | G.Adj y v} - b G U d y := by
    rw [b, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have h6 : ∑ v ∈ U with G.Adj y v, d v = #{w ∈ U | w ≠ r ∧ par w ∈ U.filter (G.Adj y ·)} +
      #{w ∈ U | w ≠ r ∧ G.Adj y w} := by
    rw [← h2, ← h4, ← sum_add_distrib]
    exact sum_congr rfl fun v hv => (hd v (mem_filter.1 hv).1).symm
  have h7 : ((∑ v ∈ U with G.Adj y v, d v : ℕ) : ℤ) = 2 * #{v ∈ U | G.Adj y v} - b G U d y := by
    rw [← h5]; push_cast; rfl
  omega

namespace Mx

/-- Many vertices in `C₀`: one of them has all its tree neighbours among the neighbours of `y`. -/
theorem good_c {par : V → V} {r y : V} (hy : y ∉ U) (hc : 2 * #(miss G par U r y) < #(C0 G U d)) :
    ∃ c ∈ C0 G U d, (c ≠ r → G.Adj y (par c)) ∧ ∀ w ∈ U, w ≠ r → par w = c → G.Adj y w := by
  by_contra hn
  push Not at hn
  have hs : C0 G U d ⊆ miss G par U r y ∪ (miss G par U r y).image par := by
    intro c hcc
    obtain ⟨hcU, -, d0⟩ := mem_filter.1 hcc
    have nc : ¬ G.Adj y c := fun a => by
      have := filter_eq_empty_iff.1 (card_eq_zero.1 d0) (mem_compl.2 hy)
      exact this a.symm
    by_cases h1 : c ≠ r → G.Adj y (par c)
    · obtain ⟨w, hw, hwr, e, nw⟩ := hn c hcc h1
      exact mem_union_right _ (mem_image.2 ⟨w, by simp [miss, hw, hwr, nw, e, nc], e⟩)
    · push Not at h1
      exact mem_union_left _ (by simp [miss, hcU, h1.1, h1.2, nc])
  have h1 := card_le_card hs
  have h2 := card_union_le (miss G par U r y) ((miss G par U r y).image par)
  have h3 : #((miss G par U r y).image par) ≤ #(miss G par U r y) := card_image_le
  omega

/-- The exchange of `c` for `y`. -/
theorem exchange (hO : Ore G) (h : Mx G S U d) {par : V → V} {r y : V} (h1 : RT G par U r)
    (hd : ∀ v ∈ U, dg par U r v = d v) (hy : y ∉ U) (hc : 2 * #(miss G par U r y) < #(C0 G U d)) :
    ∃ U1 d1, Mx G S U1 d1 ∧ #U1 = #U ∧ ∃ c, c ∉ U1 ∧ dR G U1 c = 0 := by
  obtain ⟨c, hcc, a1, a2⟩ := good_c hy hc
  obtain ⟨hcU, d3, d0⟩ := mem_filter.1 hcc
  have nc : ∀ v, v ∉ U → ¬ G.Adj c v := fun v hv =>
    filter_eq_empty_iff.1 (card_eq_zero.1 d0) (mem_compl.2 hv)
  have hcy : c ≠ y := fun e => hy (e ▸ hcU)
  obtain ⟨g, k1, k2, -, k4⟩ := h1.reroot hcU
  obtain ⟨g', l1, l2, l3⟩ := k1.replace (y := y) hy (by
    intro w hw
    obtain ⟨hw, hwc, e⟩ := mem_kids.1 hw
    rcases k4 w hw hwc with ⟨m1, m2⟩ | ⟨m1, m2⟩
    · exact (a2 w hw m1 (by rw [← m2, e])).symm
    · rw [e] at m1 m2; rw [← m2]; exact (a1 m1).symm)
  have yS := h.mem_S hy
  have cS : c ∈ S := by by_contra e; have := h.adm.even c hcU e; omega
  have card1 : #(insert y (U.erase c)) = #U := by
    rw [card_insert_of_notMem (by simp [hy])]; exact card_erase_add_one hcU
  have notin : ∀ x, x ∉ insert y (U.erase c) → x = c ∨ x ∉ U := by
    intro x hx; simp only [mem_insert, mem_erase] at hx; tauto
  refine ⟨insert y (U.erase c), dg g' (insert y (U.erase c)) y, ⟨⟨⟨g', y, l1, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩,
    ?_, fun U' d' h1 h2 => by rw [card1]; exact h.max U' d' h1 h2⟩, card1, c, by simp [hcy], ?_⟩
  · intro v hv
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e => hv (e ▸ cS), h.adm.cover v hv⟩)
  · intro v hv hS
    rcases mem_insert.1 hv with rfl | hv
    · right; rw [l3, k2 c hcU, hd c hcU, d3]
    · rw [l2 v hv, k2 v (mem_of_mem_erase hv), hd v (mem_of_mem_erase hv)]
      exact h.adm.odd v (mem_of_mem_erase hv) hS
  · intro v hv hS
    rcases mem_insert.1 hv with rfl | hv
    · exact absurd yS hS
    · rw [l2 v hv, k2 v (mem_of_mem_erase hv), hd v (mem_of_mem_erase hv)]
      exact h.adm.even v (mem_of_mem_erase hv) hS
  · rw [card1]; exact h.adm.two
  · intro x z hx hz hxz
    rcases notin x hx with rfl | hx'
    · rcases notin z hz with rfl | hz'
      · exact absurd rfl hxz
      · exact hO _ _ hxz (nc z hz')
    · rcases notin z hz with rfl | hz'
      · exact hO _ _ hxz (fun a => nc x hx' a.symm)
      · exact h.low x z hx' hz' hxz
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv av => ?_)
    rcases notin v (mem_compl.1 hv) with rfl | hv'
    · exact G.loopless.irrefl _ av
    · exact nc v hv' av

theorem isolate (hO : Ore G) (h : Mx G S U d) (hr : 2 ≤ #Uᶜ) :
    ∃ U1 d1, Mx G S U1 d1 ∧ #U1 = #U ∧ ∃ c, c ∉ U1 ∧ dR G U1 c = 0 := by
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #Uᶜ)
  have hy := mem_compl.1 hy
  by_cases d0 : dR G U y = 0
  · exact ⟨U, d, h, rfl, y, hy, d0⟩
  obtain ⟨z, hz⟩ := card_pos.1 (Nat.pos_of_ne_zero d0)
  obtain ⟨hz, ayz⟩ := mem_filter.1 hz
  have hz := mem_compl.1 hz
  have hyz := ayz.ne
  obtain ⟨par, r, h1, hd⟩ := h.adm.tree
  have ind : ∀ y z, y ∉ U → z ∉ U → G.Adj y z → ∀ v ∈ U, v ≠ r → G.Adj y v → ¬ G.Adj y (par v) := by
    intro y z hy hz a v hv hvr a1 a2
    obtain ⟨g, k1, k2, k3, k4⟩ := h1.subdivide hv hvr hy hz a.symm a1 a2
    exact h.no_ext' hz hy a.ne.symm ⟨g, r, k1, fun x hx => (k2 x hx).trans (hd x hx), k3, k4⟩
  have m1 := card_miss h1 hd (ind y z hy hz ayz)
  have m2 := card_miss h1 hd (ind z y hz hy ayz.symm)
  have s1 := deg_split (G := G) U y
  have s2 := deg_split (G := G) U z
  have s3 := h.low y z hy hz hyz
  have s4 : #U + #Uᶜ = Fintype.card V := card_add_card_compl U
  have d1 := dR_lt (G := G) hy
  have d2 := dR_lt (G := G) hz
  have big : b G U d y + b G U d z + 2 * (#Uᶜ - 2 : ℤ) ≤ 2 + #(C0 G U d) := by
    refine le_trans ?_ h.sum_b
    have hz' : z ∈ Uᶜ.erase y := mem_erase.2 ⟨hyz.symm, mem_compl.2 hz⟩
    rw [← add_sum_erase _ _ (mem_compl.2 hy), ← add_sum_erase _ _ hz', add_assoc]
    refine add_le_add_right (add_le_add_right ?_ _) _
    have c1 : #((Uᶜ.erase y).erase z) + 2 = #Uᶜ := by
      have := card_erase_add_one hz'
      have := card_erase_add_one (mem_compl.2 hy)
      omega
    have : ∑ v ∈ (Uᶜ.erase y).erase z, (2 : ℤ) ≤ ∑ v ∈ (Uᶜ.erase y).erase z, b G U d v := by
      refine sum_le_sum fun v hv => ?_
      have hv := mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase hv))
      have := h.b_ge hO hr hv
      have := dR_lt (G := G) hv
      omega
    rw [sum_const, nsmul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    push_cast [← c1]; ring
  simp only [dR] at d1 d2
  rcases le_total #(miss G par U r y) #(miss G par U r z) with hl | hl
  · exact h.exchange hO h1 hd hy (by omega)
  · exact h.exchange hO h1 hd hz (by omega)

/-- Section 4. -/
theorem spanning (hO : Ore G) (hS : Even #S) (h : Mx G S U d) : U = univ := by
  by_contra hU
  have r1 : 0 < #Uᶜ := card_pos.2 (by
    rw [← ne_empty_iff_nonempty]; intro e; exact hU (by simpa using congrArg compl e))
  have ev : Even (∑ v ∈ U, (d v + if v ∈ S then 1 else 0)) := by
    refine sum_induction _ Even (fun _ _ => Even.add) (by simp) fun v hv => ?_
    by_cases hvS : v ∈ S
    · rcases h.adm.odd v hv hvS with e | e <;> simp only [e, hvS, ite_true] <;> decide
    · simp [h.adm.even v hv hvS, hvS]
  have c1 : ∑ v ∈ U, (if v ∈ S then 1 else 0) = #(U ∩ S) := by
    rw [← card_filter]; congr 1
  have c2 : #(U ∩ S) + #Uᶜ = #S := by
    have : Uᶜ = S \ U := by
      ext v; simp only [mem_compl, mem_sdiff]
      exact ⟨fun hv => ⟨h.mem_S hv, hv⟩, fun hv => hv.2⟩
    rw [this, inter_comm]; exact card_inter_add_card_sdiff S U
  have c3 := h.adm.tree.sum
  rw [sum_add_distrib, c1] at ev
  have hr : 2 ≤ #Uᶜ := by
    obtain ⟨a, ha⟩ := ev
    obtain ⟨b, hb⟩ := hS
    omega
  obtain ⟨U1, d1, h1, e1, c, hc, c0⟩ := h.isolate hO hr
  have e2 : #U1 + #U1ᶜ = Fintype.card V := card_add_card_compl U1
  have e3 : #U + #Uᶜ = Fintype.card V := card_add_card_compl U
  obtain ⟨y, hy, hyc⟩ := exists_mem_ne (by omega : 1 < #U1ᶜ) c
  have hy := mem_compl.1 hy
  have nc : ∀ v, v ∉ U1 → ¬ G.Adj c v := fun v hv =>
    filter_eq_empty_iff.1 (card_eq_zero.1 c0) (mem_compl.2 hv)
  have dy : dR G U1 y + 2 ≤ #U1ᶜ := by
    have : #{v ∈ U1ᶜ | G.Adj y v} ≤ #((U1ᶜ.erase y).erase c) := card_le_card fun v hv => by
      obtain ⟨hv, a⟩ := mem_filter.1 hv
      exact mem_erase.2 ⟨fun e => nc y hy (e ▸ a.symm), mem_erase.2 ⟨a.ne.symm, hv⟩⟩
    have a1 := card_erase_add_one (mem_erase.2 ⟨hyc.symm, mem_compl.2 hc⟩ : c ∈ U1ᶜ.erase y)
    have a2 := card_erase_add_one (mem_compl.2 hy)
    simp only [dR]; omega
  have s1 := deg_split (G := G) U1 y
  have s2 := deg_split (G := G) U1 c
  have s3 := hO c y hyc.symm (nc y hy)
  simp only [dR] at dy c0
  obtain ⟨par, r, k1, k2⟩ := h1.adm.tree
  have ext_congr : ∀ y z, RT.Ext G U1 (dg par U1 r) y z → RT.Ext G U1 d1 y z := by
    rintro y z ⟨g, r', m1, m2, m3⟩
    exact ⟨g, r', m1, fun x hx => (m2 x hx).trans (k2 x hx), m3⟩
  rcases k1.two h1.adm.two (Y := {v ∈ U1 | G.Adj y v}) (Z := {v ∈ U1 | G.Adj c v}) (y := y) (z := c)
    (fun v hv => mem_filter.1 hv) (fun v hv => mem_filter.1 hv) hy hc hyc (by omega) with ⟨a, ha, da⟩ | e | e
  · obtain ⟨m1, m2⟩ := mem_inter.1 ha
    obtain ⟨m1, m3⟩ := mem_filter.1 m1
    exact hyc (h1.leaf_one m1 ((k2 a m1).symm.trans da) hy hc m3 (mem_filter.1 m2).2)
  · exact h1.no_ext' hy hc hyc (ext_congr _ _ e)
  · exact h1.no_ext' hc hy hyc.symm (ext_congr _ _ e)

end Mx

/-- Sections 3 and 4: an admissible tree whose leaf `a` has least degree in `S` leads to a spanning one. -/
theorem complete (hO : Ore G) (hS : Even #S) {a : V} (h : Adm G S U d) (ha : a ∈ U) (haS : a ∈ S) (d1 : d a = 1)
    (hmin : ∀ v ∈ S, G.degree a ≤ G.degree v) : ∃ e, Adm G S univ e := by
  obtain ⟨U0, d0, h0, l0⟩ := exists_low hO _ U d a le_rfl h ha haS d1
    (fun v hv => hmin v (by by_contra e; exact hv (h.cover v e)))
  classical
  obtain ⟨U1, h1, hmax⟩ := exists_max_image ((univ : Finset (Finset V)).filter fun U => (∃ d, Adm G S U d) ∧ Low G U)
    (fun U => #U) ⟨U0, by simp only [mem_filter, mem_univ, true_and]; exact ⟨⟨d0, h0⟩, l0⟩⟩
  simp only [mem_filter, mem_univ, true_and] at h1 hmax
  obtain ⟨⟨e, h2⟩, l2⟩ := h1
  have := (Mx.mk h2 l2 fun U' d' a b => hmax U' ⟨⟨d', a⟩, b⟩).spanning hO hS
  subst this
  exact ⟨e, h2⟩

/-- A tree in the sense of this development is a tree of Mathlib. -/
theorem Tr.graph (h : Tr G univ d) : ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
    ∀ v, T.degree v = d v := by
  classical
  obtain ⟨par, r, h1, h2⟩ := h
  let T : SimpleGraph V := SimpleGraph.fromRel fun a b => par a = b
  have hT : ∀ a b, T.Adj a b ↔ a ≠ b ∧ (par a = b ∨ par b = a) := fun a b => SimpleGraph.fromRel_adj _ a b
  have nr : ∀ v, par v ≠ v ↔ v ≠ r := fun v =>
    ⟨fun h e => h (by rw [e, h1.root_fix]), fun h => h1.par_ne (mem_univ v) h⟩
  have deg : ∀ v, T.degree v = d v := by
    intro v
    rw [← h2 v (mem_univ v), ← T.card_neighborFinset_eq_degree]
    by_cases e : v = r
    · have : T.neighborFinset v = kids par univ r v := by
        ext w; rw [SimpleGraph.mem_neighborFinset, hT, mem_kids]
        constructor
        · rintro ⟨a, b | b⟩
          · rw [e, h1.root_fix] at b; exact absurd (e.trans b) a
          · exact ⟨mem_univ _, fun e' => a (e.trans e'.symm), b⟩
        · rintro ⟨-, a, b⟩; exact ⟨fun e' => a (e'.symm.trans e), Or.inr b⟩
      rw [this]; simp [dg, e]
    · have : T.neighborFinset v = insert (par v) (kids par univ r v) := by
        ext w; rw [SimpleGraph.mem_neighborFinset, hT, mem_insert, mem_kids]
        constructor
        · rintro ⟨a, b | b⟩
          · exact Or.inl b.symm
          · refine Or.inr ⟨mem_univ _, fun e' => a ?_, b⟩
            rw [e', h1.root_fix] at b; rw [e', b]
        · rintro (b | ⟨-, a, b⟩)
          · exact ⟨fun e' => (nr v).2 e (by rw [← b, ← e']), Or.inl b.symm⟩
          · exact ⟨fun e' => (nr w).2 a (by rw [b, e']), Or.inr b⟩
      have hn : par v ∉ kids par univ r v := fun hh => by
        have := (mem_kids.1 hh).2.2
        exact e (h1.periodic (mem_univ v) (m := 2) (by omega) this)
      rw [this, card_insert_of_notMem hn]; simp [dg, e]
  refine ⟨T, inferInstance, ?_, ?_, deg⟩
  · intro a b hab
    obtain ⟨hne, e | e⟩ := (hT a b).1 hab
    · rw [← e]; exact h1.adj a (mem_univ a) ((nr a).1 (by rw [e]; exact hne.symm))
    · rw [← e]; exact (h1.adj b (mem_univ b) ((nr b).1 (by rw [e]; exact hne))).symm
  · have : Nonempty V := ⟨r⟩
    have rr : ∀ v, T.Reachable v r := by
      intro v
      obtain ⟨k, hk⟩ := h1.reach v (mem_univ v)
      induction k generalizing v with
      | zero => exact hk ▸ SimpleGraph.Reachable.refl _
      | succ k ih =>
        refine SimpleGraph.Reachable.trans ?_ (ih (par v) (by simpa using hk))
        by_cases e : v = r
        · rw [e, h1.root_fix]
        · exact ((hT _ _).2 ⟨((nr v).2 e).symm, Or.inl rfl⟩).reachable
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.Connected.mk fun a b => (rr a).trans (rr b).symm, ?_⟩
    have e1 := T.sum_degrees_eq_twice_card_edges
    have e2 := h1.sum_dg
    rw [sum_congr rfl fun v _ => (deg v).trans (h2 v (mem_univ v)).symm] at e1
    have e3 : Nat.card T.edgeSet = #T.edgeFinset := by rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
    rw [e3, Nat.card_eq_fintype_card]
    rw [card_univ] at e2
    have e4 : ∑ v, dg par univ r v = 2 * Nat.card T.edgeSet := by rw [e3]; exact e1
    rw [← e3]; omega

end OreTree
