module

public import OreTree.Tree

/-!
# Sections 3 and 4: from an admissible tree to a spanning one
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U : Finset V} {d : V → ℕ}

/-- An admissible tree: it covers the complement of `S` with degree 2 and has degrees 1 or 3 on `S`. -/
structure Adm (G : SimpleGraph V) (S U : Finset V) (d : V → ℕ) : Prop where
  tree : Tr G U d
  cover : ∀ v, v ∉ S → v ∈ U
  odd : ∀ v ∈ U, v ∈ S → d v = 1 ∨ d v = 3
  even : ∀ v ∈ U, v ∉ S → d v = 2
  two : 2 ≤ #U

/-- Ore's condition with `n + 1`. -/
def Ore (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y

/-- The invariant (5): large degree sums among omitted vertices. -/
def Low (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  ∀ x y, x ∉ U → y ∉ U → x ≠ y → Fintype.card V + 1 ≤ G.degree x + G.degree y

/-- Hang two leaves on a leaf. -/
theorem Adm.fork (h : Adm G S U d) {a y z : V} (ha : a ∈ U) (haS : a ∈ S) (d1 : d a = 1) (hy : y ∉ U) (hz : z ∉ U)
    (hyz : y ≠ z) (h1 : Tr G (insert y U) (fun x => if x = y then 1 else d x + if x = a then 1 else 0))
    (az : G.Adj z a) :
    Adm G S (insert z (insert y U))
      (fun x => if x = z then 1 else if x = y then 1 else d x + if x = a then 2 else 0) := by
  have hz' : z ∉ insert y U := by simp [hyz.symm, hz]
  have ay : a ≠ y := fun e => hy (e ▸ ha)
  have h2 := h1.leaf (mem_insert_of_mem ha) hz' az
  have yS : y ∈ S := by by_contra e; exact hy (h.cover y e)
  have zS : z ∈ S := by by_contra e; exact hz (h.cover z e)
  refine ⟨h2.congr fun v _ => ?_, fun v hv => by simp [h.cover v hv], fun v hv hS => ?_, fun v hv hS => ?_, ?_⟩
  · by_cases e1 : v = z
    · simp [e1]
    by_cases e2 : v = y
    · simp [e2, ay.symm, hyz]
    by_cases e3 : v = a
    · subst e3; simp [e1, e2]
    · simp [e1, e2, e3]
  · by_cases e1 : v = z
    · simp [e1]
    by_cases e2 : v = y
    · simp [e2]
    by_cases e3 : v = a
    · subst e3; simp [e1, e2, d1]
    · have hv : v ∈ U := by simpa [e1, e2] using hv
      simpa [e1, e2, e3] using h.odd v hv hS
  · have e1 : v ≠ z := fun e => hS (e ▸ zS)
    have e2 : v ≠ y := fun e => hS (e ▸ yS)
    have e3 : v ≠ a := fun e => hS (e ▸ haS)
    simpa [e1, e2, e3] using h.even v (h.cover v hS) hS
  · have := h.two
    exact this.trans (card_le_card fun x hx => by simp [hx])

/-- Section 3. -/
theorem exists_low (hO : Ore G) : ∀ (n : ℕ) (U : Finset V) (d : V → ℕ) (a : V), #Uᶜ ≤ n → Adm G S U d → a ∈ U →
    a ∈ S → d a = 1 → (∀ v, v ∉ U → G.degree a ≤ G.degree v) → ∃ U' d', Adm G S U' d' ∧ Low G U' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U d a hn h ha haS d1 hmin
    by_cases hl : Low G U
    · exact ⟨U, d, h, hl⟩
    simp only [Low, not_forall] at hl
    obtain ⟨x, y, hx, hy, hxy, hs⟩ := hl
    obtain ⟨v, hv, vmin⟩ := exists_min_image Uᶜ (fun v => G.degree v) ⟨x, mem_compl.2 hx⟩
    have hvU := mem_compl.1 hv
    obtain ⟨w, hw, hvw, hs'⟩ : ∃ w, w ∉ U ∧ v ≠ w ∧ G.degree v + G.degree w < Fintype.card V + 1 := by
      by_cases e : v = x
      · exact ⟨y, hy, e ▸ hxy, by have := vmin x (mem_compl.2 hx); omega⟩
      · exact ⟨x, hx, e, by have := vmin y (mem_compl.2 hy); omega⟩
    have adj : ∀ u, u ∉ U → G.degree a + G.degree u < Fintype.card V + 1 → G.Adj u a := by
      intro u hu h1
      by_contra h2
      have := hO a u (fun e => hu (e ▸ ha)) (fun h => h2 h.symm)
      omega
    have av := adj v hvU (by have := hmin v hvU; have := vmin w (mem_compl.2 hw); omega)
    have aw := adj w hw (by have := hmin v hvU; omega)
    have h1 := h.fork ha haS d1 hvU hw hvw (h.tree.leaf ha hvU av) aw
    have hlt : #(insert w (insert v U))ᶜ < #Uᶜ := by
      refine card_lt_card ⟨fun x hx => ?_, fun hh => ?_⟩
      · simp at hx ⊢; exact hx.2.2
      · have := hh hv; simp at this
    refine ih _ (hlt.trans_le hn) _ _ v le_rfl h1 (by simp) ?_ (by simp [hvw]) ?_
    · by_contra e; exact hvU (h.cover v e)
    · intro u hu; exact vmin u (mem_compl.2 fun e => hu (by simp [e]))

open Tr

/-- The setting of Section 4: the largest admissible tree with (5). -/
structure Mx (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) (d : V → ℕ) : Prop where
  adm : Adm G S U d
  low : Low G U
  max : ∀ U' d', Adm G S U' d' → Low G U' → #U' ≤ #U

theorem Low.mono (h : Low G U) {U' : Finset V} (hs : U ⊆ U') : Low G U' :=
  fun x y hx hy => h x y (fun e => hx (hs e)) (fun e => hy (hs e))

namespace Mx

theorem no_ext (h : Mx G S U d) {y z : V} {e : V → ℕ} (hy : y ∉ U) (h' : Adm G S (insert z (insert y U)) e) :
    False := by
  have h1 := h.max _ e h' (h.low.mono fun x hx => by simp [hx])
  have h2 : #(insert y U) ≤ #(insert z (insert y U)) := card_le_card (subset_insert _ _)
  rw [card_insert_of_notMem hy] at h2
  omega

theorem mem_S (h : Mx G S U d) {y : V} (hy : y ∉ U) : y ∈ S := by
  by_contra e; exact hy (h.adm.cover y e)

/-- An extension by a vertex of degree 3 and a leaf. -/
theorem no_ext' (h : Mx G S U d) {y z : V} (hy : y ∉ U) (hz : z ∉ U) (hyz : y ≠ z) : ¬ RT.Ext G U d y z := by
  rintro ⟨g, r, h1, h2, h3, h4⟩
  have yS := h.mem_S hy
  have zS := h.mem_S hz
  refine h.no_ext (y := z) (z := y) (e := dg g (insert y (insert z U)) r) hz
    ⟨⟨g, r, h1, fun _ _ => rfl⟩, fun v hv => by simp [h.adm.cover v hv], fun v hv hS => ?_, fun v hv hS => ?_, ?_⟩
  · rcases mem_insert.1 hv with rfl | hv
    · exact Or.inl h4
    rcases mem_insert.1 hv with rfl | hv
    · exact Or.inr h3
    rw [h2 v hv]; exact h.adm.odd v hv hS
  · have hv := h.adm.cover v hS
    rw [h2 v hv]; exact h.adm.even v hv hS
  · exact h.adm.two.trans (card_le_card fun x hx => by simp [hx])

/-- A leaf has at most one omitted neighbour. -/
theorem leaf_one (h : Mx G S U d) {a y z : V} (ha : a ∈ U) (d1 : d a = 1) (hy : y ∉ U) (hz : z ∉ U)
    (ay : G.Adj y a) (az : G.Adj z a) : y = z := by
  by_contra hyz
  have haS : a ∈ S := by by_contra e; have := h.adm.even a ha e; omega
  exact h.no_ext hy (h.adm.fork ha haS d1 hy hz hyz (h.adm.tree.leaf ha hy ay) az)

theorem dR_leaf (h : Mx G S U d) {a : V} (ha : a ∈ U) (d1 : d a = 1) : dR G U a ≤ 1 := by
  refine card_le_one.2 fun y hy z hz => ?_
  simp only [mem_filter, mem_compl] at hy hz
  exact h.leaf_one ha d1 hy.1 hz.1 hy.2.symm hz.2.symm

theorem dR_lt {y : V} (hy : y ∉ U) : dR G U y + 1 ≤ #Uᶜ := by
  have : #{v ∈ Uᶜ | G.Adj y v} ≤ #(Uᶜ.erase y) := card_le_card fun v hv => by
    simp only [mem_filter, mem_compl, mem_erase] at hv ⊢
    exact ⟨hv.2.ne.symm, hv.1⟩
  rw [card_erase_of_mem (mem_compl.2 hy)] at this
  have := card_pos.2 ⟨y, mem_compl.2 hy⟩
  simp only [dR]; omega

/-- First half of (6). -/
theorem b_ge' (hO : Ore G) (h : Mx G S U d) {a y z : V} (hy : y ∉ U) (hz : z ∉ U) (hyz : y ≠ z) (ha : a ∈ U)
    (d1 : d a = 1) (az : G.Adj z a) : (#Uᶜ : ℤ) + 1 - dR G U y ≤ b G U d y := by
  by_contra hc
  have haS : a ∈ S := by by_contra e; have := h.adm.even a ha e; omega
  have h1 := h.dR_leaf ha d1
  have h2 := h.adm.tree.insertion ha hy (hO a y fun e => hy (e ▸ ha)) (Or.inr (by omega))
  exact h.no_ext hy (h.adm.fork ha haS d1 hy hz hyz h2 az)

theorem exists_leaf (h : Mx G S U d) : ∃ a ∈ U, d a = 1 := by
  by_contra hn
  push Not at hn
  have h1 := h.adm.tree.sum
  have h2 : ∑ v ∈ U, 2 ≤ ∑ v ∈ U, d v := sum_le_sum fun v hv => by
    have := h.adm.tree.pos h.adm.two hv
    have := hn v hv
    omega
  rw [sum_const, smul_eq_mul] at h2
  omega

theorem b_nonpos {y : V} (h : Tr G U d) (h2 : 2 ≤ #U) (hn : ∀ a ∈ U, d a = 1 → ¬ G.Adj y a) : b G U d y ≤ 0 := by
  refine sum_nonpos fun v hv => ?_
  obtain ⟨hv, av⟩ := mem_filter.1 hv
  have := h.pos h2 hv
  have : d v ≠ 1 := fun e => hn v hv e av
  omega

/-- (6): every omitted vertex has `b ≥ r + 1 - d_R`. -/
theorem b_ge (hO : Ore G) (h : Mx G S U d) (hr : 2 ≤ #Uᶜ) {y : V} (hy : y ∉ U) :
    (#Uᶜ : ℤ) + 1 - dR G U y ≤ b G U d y := by
  -- every omitted vertex sees a leaf
  have key : ∀ y, y ∉ U → ∃ a ∈ U, d a = 1 ∧ G.Adj y a := by
    intro y hy
    by_contra hn
    push Not at hn
    have b0 := b_nonpos h.adm.tree h.adm.two hn
    have dy := dR_lt (G := G) hy
    have none : ∀ a ∈ U, d a = 1 → ∀ z, z ∉ U → ¬ G.Adj z a := by
      intro a ha d1 z hz az
      by_cases e : y = z
      · exact hn a ha d1 (e ▸ az)
      · have := b_ge' hO h hy hz e ha d1 az
        omega
    obtain ⟨a, ha, d1⟩ := h.exists_leaf
    have haS : a ∈ S := by by_contra e; have := h.adm.even a ha e; omega
    obtain ⟨z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < #Uᶜ) y
    have hz := mem_compl.1 hz
    have d0 : dR G U a = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv av =>
      none a ha d1 v (mem_compl.1 hv) av.symm)
    have ay : a ≠ y := fun e => hy (e ▸ ha)
    have t1 := h.adm.tree.insertion ha hy (hO a y ay) (Or.inr (by omega))
    have hz' : z ∉ insert y U := by simp [hzy, hz]
    have c1 : #(insert y U)ᶜ + 1 = #Uᶜ := by
      rw [compl_insert]; exact card_erase_add_one (mem_compl.2 hy)
    have d2 : dR G (insert y U) a = 0 := by
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv av => ?_)
      simp only [mem_compl, mem_insert, not_or] at hv
      exact none a ha d1 v hv.2 av.symm
    have d3 := dR_lt (G := G) hz'
    have b1 : b G (insert y U) (fun x => if x = y then 1 else d x + if x = a then 1 else 0) z ≤ 1 := by
      rw [b, filter_insert]
      have rest : ∑ v ∈ U with G.Adj z v, (2 - (((if v = y then 1 else d v + if v = a then 1 else 0 : ℕ)) : ℤ)) ≤ 0 := by
        refine sum_nonpos fun v hv => ?_
        obtain ⟨hv, av⟩ := mem_filter.1 hv
        have h1 := h.adm.tree.pos h.adm.two hv
        have h2 : d v ≠ 1 := fun e => none v hv e z hz av
        have h3 : v ≠ y := fun e => hy (e ▸ hv)
        rw [ite_eq_right h3]; push_cast; split_ifs <;> omega
      split_ifs
      · rw [sum_insert (by simp [hy])]; simp only [ite_true]; push_cast at rest ⊢; linarith
      · linarith
    have t2 := t1.insertion (mem_insert_of_mem ha) hz' (hO a z fun e => hz (e ▸ ha)) (Or.inr (by omega))
    have yS := h.mem_S hy
    have zS := h.mem_S hz
    refine h.no_ext hy ⟨t2, fun v hv => by simp [h.adm.cover v hv], fun v hv hS => ?_, fun v hv hS => ?_, ?_⟩
    · by_cases e1 : v = z
      · simp [e1]
      by_cases e2 : v = y
      · simp [e2, ay.symm, hzy.symm]
      by_cases e3 : v = a
      · subst e3; simp [e1, e2, d1]
      · have hv : v ∈ U := by simpa [e1, e2] using hv
        simpa [e1, e2, e3] using h.adm.odd v hv hS
    · have e1 : v ≠ z := fun e => hS (e ▸ zS)
      have e2 : v ≠ y := fun e => hS (e ▸ yS)
      have e3 : v ≠ a := fun e => hS (e ▸ haS)
      simpa [e1, e2, e3] using h.adm.even v (h.adm.cover v hS) hS
    · exact h.adm.two.trans (card_le_card fun x hx => by simp [hx])
  obtain ⟨z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < #Uᶜ) y
  obtain ⟨a, ha, d1, az⟩ := key z (mem_compl.1 hz)
  exact b_ge' hO h hy (mem_compl.1 hz) hzy.symm ha d1 az

/-- Branch vertices without omitted neighbours. -/
def C0 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : V → ℕ) : Finset V :=
  {v ∈ U | d v = 3 ∧ dR G U v = 0}

/-- (7). -/
theorem sum_b (h : Mx G S U d) : ∑ y ∈ Uᶜ, b G U d y ≤ 2 + #(C0 G U d) := by
  have e1 : ∑ y ∈ Uᶜ, b G U d y = ∑ v ∈ U, (2 - (d v : ℤ)) * dR G U v := by
    simp only [b, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [dR, card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y v]
    split_ifs <;> simp
  have e2 : (#(C0 G U d) : ℤ) = ∑ v ∈ U, if d v = 3 ∧ dR G U v = 0 then 1 else 0 := by
    rw [C0, card_filter]; push_cast; rfl
  have e3 : ∑ v ∈ U, (2 - (d v : ℤ)) = 2 := by
    have := h.adm.tree.sum
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : ((∑ v ∈ U, d v : ℕ) : ℤ) + 2 = 2 * #U := by exact_mod_cast this
    push_cast at this; linarith
  rw [e1, e2]
  refine le_trans ?_ (add_le_add_left (le_of_eq e3) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases hS : v ∈ S
  · rcases h.adm.odd v hv hS with e | e
    · have := h.dR_leaf hv e
      simp only [e]; norm_num; omega
    · simp only [e]; norm_num
      split_ifs <;> omega
  · rw [h.adm.even v hv hS]; norm_num

end Mx
end OreTree
