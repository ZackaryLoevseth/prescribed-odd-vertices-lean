module

public import OreTree.Paths

/-!
# Filling the free marks

`A` is the set `S ∖ {z}`, so its complement is the set `X` of Section 2. The number `cf v` counts the free marks at `v`:
the edges still missing at `v ∈ X`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The final degree of a vertex outside `A`. -/
def tg (z v : V) : ℕ := if v = z then 1 else 2

/-- Use one mark at `u`. -/
def sb (f : V → ℕ) (u : V) : V → ℕ := fun v => f v - if v = u then 1 else 0

/-- Join two trees by a new vertex `p`. -/
theorem Tr.conn {U W : Finset V} {d : V → ℕ} (h : Tr G U d) (h' : Tr G W d) (hd : Disjoint U W) {u w p : V}
    (hu : u ∈ U) (hw : w ∈ W) (hp : p ∉ U) (hp' : p ∉ W) (a : G.Adj u p) (a' : G.Adj w p) :
    Tr G (insert p (U ∪ W)) (fun x => if x = p then 2 else d x + if x = u ∨ x = w then 1 else 0) := by
  have h1 := h.leaf hu hp a.symm
  have wu : ∀ x ∈ W, x ≠ u := fun x hx e => (disjoint_left.1 hd) hu (e ▸ hx)
  have wp : ∀ x ∈ W, x ≠ p := fun x hx e => hp' (e ▸ hx)
  have h2 : Tr G W (fun x => if x = p then 1 else d x + if x = u then 1 else 0) :=
    h'.congr fun x hx => by simp [wu x hx, wp x hx]
  have h3 := h1.join h2 (by rw [disjoint_insert_left]; exact ⟨hp', hd⟩) (mem_insert_self p U) hw a'
  rw [insert_union] at h3
  refine h3.congr fun x hx => ?_
  by_cases e : x = p
  · simp [e]
  · by_cases e1 : x = u
    · have : u ≠ w := fun e => wu w hw e.symm
      simp [e1, this, show u ≠ p from fun e => hp (e ▸ hu)]
    · simp [e, e1]

variable [Fintype V] [DecidableRel G.Adj]

/-- One tree that covers the complement of `A`, with `cf v` edges missing at `v ∉ A`. -/
structure En (G : SimpleGraph V) (A : Finset V) (z : V) (U : Finset V) (d cf : V → ℕ) : Prop where
  tree : Tr G U d
  cover : ∀ v, v ∉ A → v ∈ U
  deg : ∀ v, v ∉ A → d v + cf v = tg z v
  off : ∀ v ∈ A, cf v = 0

variable {A U : Finset V} {z : V} {d cf : V → ℕ}

namespace En

/-- Give a vertex of `A` another leaf from `A`. -/
theorem attach (h : En G A z U d cf) {p x : V} (hp : p ∈ U) (hpA : p ∈ A) (hx : x ∉ U)
    (hO : ¬ G.Adj p x → Fintype.card V + 1 ≤ G.degree p + G.degree x)
    (hc : G.Adj p x ∨ (Tr.dR G U p : ℤ) + Tr.dR G U x + Tr.b G U d x < #Uᶜ + 2) :
    ∃ e, En G A z (insert x U) e cf ∧ (∀ v ∈ U, v ∈ A → v ≠ p → e v = d v) ∧ e p = d p + 1 ∧ e x = 1 := by
  have xA : x ∈ A := by by_contra e; exact hx (h.cover x e)
  have ne : ∀ v ∈ U, v ≠ x := fun v hv e => hx (e ▸ hv)
  refine ⟨_, ⟨h.tree.insertion hp hx hO hc, fun v hv => mem_insert_of_mem (h.cover v hv), fun v hv => ?_, h.off⟩,
    fun v hv _ hvp => ?_, ?_, ?_⟩
  · have e1 : v ≠ x := fun e => hv (e ▸ xA)
    have e2 : v ≠ p := fun e => hv (e ▸ hpA)
    simpa [e1, e2] using h.deg v hv
  · simp [ne v hv, hvp]
  · simp [ne p hp]
  · simp

/-- Fill one free mark at `u` by the leaf `a`. -/
theorem fill1 (h : En G A z U d cf) {u a : V} (hu : 0 < cf u) (ha : a ∉ U) (hau : G.Adj u a) :
    ∃ e, En G A z (insert a U) e (sb cf u) ∧ (∀ v ∈ U, v ∈ A → e v = d v) ∧ e a = 1 := by
  have uA : u ∉ A := fun e => by have := h.off u e; omega
  have aA : a ∈ A := by by_contra e; exact ha (h.cover a e)
  have ne : ∀ v ∈ U, v ≠ a := fun v hv e => ha (e ▸ hv)
  refine ⟨_, ⟨h.tree.leaf (h.cover u uA) ha hau.symm, fun v hv => mem_insert_of_mem (h.cover v hv), fun v hv => ?_,
    fun v hv => by simp [sb, h.off v hv]⟩, fun v hv hvA => ?_, ?_⟩
  · have e1 : v ≠ a := fun e => hv (e ▸ aA)
    have := h.deg v hv
    by_cases e : v = u
    · subst e; simp only [sb, e1, ite_false, ite_true]; omega
    · simpa [sb, e1, e] using this
  · have : v ≠ u := fun e => uA (e ▸ hvA)
    simp [ne v hv, this]
  · simp

theorem sum_sub {f : V → ℕ} {u : V} (hu : 0 < f u) : ∑ v, (f v - if v = u then 1 else 0) + 1 = ∑ v, f v := by
  rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ f (mem_univ u)]
  have : ∑ v ∈ univ.erase u, (f v - if v = u then 1 else 0) = ∑ v ∈ univ.erase u, f v :=
    sum_congr rfl fun v hv => by simp [(mem_erase.1 hv).1]
  rw [this]; simp only [ite_true]; omega

/-- Fill all free marks by leaves outside the reserve `Y`. -/
theorem fill (Y : Finset V) : ∀ (s : ℕ) (U : Finset V) (d cf : V → ℕ), En G A z U d cf → ∑ v, cf v = s →
    (∀ v, 0 < cf v → s + #(A ∩ (U ∪ Y)) ≤ #{x ∈ A | G.Adj v x}) →
    ∃ U' e, U ⊆ U' ∧ #(U' ∩ A) = #(U ∩ A) + s ∧ En G A z U' e 0 ∧ (∀ v ∈ U, v ∈ A → e v = d v) ∧
      ∀ v ∈ U', v ∉ U → e v = 1 ∧ v ∉ Y := by
  intro s
  induction s with
  | zero =>
    intro U d cf h hs _
    have : cf = 0 := by
      funext v; exact (sum_eq_zero_iff.1 hs) v (mem_univ v)
    subst this
    exact ⟨U, d, Subset.rfl, rfl, h, fun _ _ _ => rfl, fun v h1 h2 => absurd h1 h2⟩
  | succ s ih =>
    intro U d cf h hs hb
    obtain ⟨u, hu⟩ : ∃ u, 0 < cf u := by
      by_contra hn
      push Not at hn
      have : ∑ v, cf v = 0 := sum_eq_zero fun v _ => by have := hn v; omega
      omega
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ A.filter (G.Adj u ·), a ∉ A ∩ (U ∪ Y) := by
      by_contra hn
      push Not at hn
      have := card_le_card (show A.filter (G.Adj u ·) ⊆ A ∩ (U ∪ Y) from hn)
      have := hb u hu
      omega
    obtain ⟨aA, aa⟩ := mem_filter.1 ha
    have aU : a ∉ U := fun e => ha' (by simp [aA, e])
    have aY : a ∉ Y := fun e => ha' (by simp [aA, e])
    obtain ⟨e, h1, h2, h3⟩ := h.fill1 hu aU aa
    have hs' := sum_sub hu
    have c1 : #(A ∩ (insert a U ∪ Y)) ≤ #(A ∩ (U ∪ Y)) + 1 := by
      have : A ∩ (insert a U ∪ Y) ⊆ insert a (A ∩ (U ∪ Y)) := fun x hx => by
        simp only [mem_inter, mem_union, mem_insert] at hx ⊢; tauto
      exact (card_le_card this).trans (card_insert_le _ _)
    obtain ⟨U', e', k1, k2, k3, k4, k5⟩ := ih (insert a U) e _ h1 (by simp only [sb]; omega) (fun v hv => by
      have := hb v (hv.trans_le (Nat.sub_le _ _))
      omega)
    have c2 : #(insert a U ∩ A) = #(U ∩ A) + 1 := by
      rw [insert_inter_of_mem aA]; exact card_insert_of_notMem (by simp [aU])
    refine ⟨U', e', (subset_insert a U).trans k1, by omega, k3, fun v hv hvA => ?_, fun v hv hvU => ?_⟩
    · rw [k4 v (mem_insert_of_mem hv) hvA, h2 v hv hvA]
    · by_cases e1 : v = a
      · subst e1; exact ⟨by rw [k4 v (mem_insert_self v U) aA, h3], aY⟩
      · exact k5 v hv (by simp [e1, hvU])

/-- A finished tree is admissible and has `z` as a leaf. -/
theorem done {S : Finset V} (h : En G (S.erase z) z U d 0) (hz : z ∈ S)
    (h1 : ∀ v ∈ U, v ∈ S.erase z → d v = 1 ∨ d v = 3) : ∃ U d, Adm G S U d ∧ z ∈ U ∧ d z = 1 := by
  have hzU := h.cover z (by simp)
  have dz : d z = 1 := by simpa [tg] using h.deg z (by simp)
  refine ⟨U, d, ⟨h.tree, fun v hv => h.cover v (by simp [hv]), fun v hv hS => ?_, fun v _ hS => ?_, ?_⟩, hzU, dz⟩
  · by_cases e : v = z
    · subst e; exact Or.inl dz
    · exact h1 v hv (by simp [e, hS])
  · have e : v ≠ z := fun e => hS (e ▸ hz)
    simpa [tg, e] using h.deg v (by simp [hS])
  · have := h.tree.sum
    rw [← add_sum_erase _ _ hzU, dz] at this
    omega

/-- The estimate used for all corrections. -/
theorem count (h : En G A z U d 0) {J : Finset V} (hJ : ∀ v ∈ U, v ∈ J → 2 ≤ d v) (h1 : ∀ v ∈ U, v ∈ A → 1 ≤ d v)
    (hJA : J ⊆ U) (y : V) : (Tr.dR G U y : ℤ) + Tr.b G U d y ≤ 1 + #{v ∈ A \ J | G.Adj y v} := by
  have e1 : Tr.b G U d y ≤ ∑ v ∈ U with G.Adj y v, ((if v = z then 1 else 0) + if v ∈ A \ J then 1 else 0) := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hv, -⟩ := mem_filter.1 hv
    have h0 : (0 : ℤ) ≤ if v = z then 1 else 0 := by split_ifs <;> simp
    by_cases vA : v ∈ A
    · have := h1 v hv vA
      by_cases vJ : v ∈ J
      · have := hJ v hv vJ
        rw [ite_eq_right (show v ∉ A \ J by simp [vJ])]; omega
      · rw [ite_eq_left (show v ∈ A \ J by simp [vA, vJ])]; omega
    · have := h.deg v vA
      simp only [mem_sdiff, vA]
      by_cases e : v = z
      · simp [tg, e] at this ⊢; omega
      · simp [tg, e] at this ⊢; omega
  have e2 : ∑ v ∈ U with G.Adj y v, (if v = z then (1 : ℤ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> simp
  have e3 : ∑ v ∈ U with G.Adj y v, (if v ∈ A \ J then (1 : ℤ) else 0) = #{v ∈ U | G.Adj y v ∧ v ∈ A \ J} := by
    rw [← filter_filter, card_filter _ (U.filter _)]; push_cast; rfl
  have e4 : Tr.dR G U y + #{v ∈ U | G.Adj y v ∧ v ∈ A \ J} = #{v ∈ A \ J | G.Adj y v} := by
    rw [Tr.dR, ← card_union_of_disjoint]
    · congr 1; ext v
      simp only [mem_union, mem_filter, mem_compl, mem_sdiff]
      constructor
      · rintro (⟨a, b⟩ | ⟨-, b, c⟩)
        · exact ⟨⟨by by_contra e; exact a (h.cover v e), fun e => a (hJA e)⟩, b⟩
        · exact ⟨c, b⟩
      · rintro ⟨a, b⟩; by_cases e : v ∈ U
        · exact Or.inr ⟨e, b, a⟩
        · exact Or.inl ⟨e, b⟩
    · rw [disjoint_left]; intro v a b
      exact mem_compl.1 (mem_filter.1 a).1 (mem_filter.1 b).1
  rw [sum_add_distrib, e3] at e1
  omega

end En
end OreTree
