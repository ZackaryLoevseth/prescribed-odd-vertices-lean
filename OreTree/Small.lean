module

public import OreTree.Assembly

/-!
# The end of the assembly: one, two or three components
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The goal of Section 2. -/
def Goal (G : SimpleGraph V) (S : Finset V) (z : V) : Prop := ∃ U d, Adm G S U d ∧ z ∈ U ∧ d z = 1

theorem card_ins (a : V) (s : Finset V) : #(insert a s) ≤ #s + 1 := card_insert_le _ _

namespace En
variable {A U : Finset V} {z : V} {d cf : V → ℕ}

theorem compl (h : En G A z U d cf) : #(U ∩ A) + #Uᶜ = #A := by
  have : Uᶜ = A \ U := by
    ext v; simp only [mem_compl, mem_sdiff]
    exact ⟨fun hv => ⟨by by_contra e; exact hv (h.cover v e), hv⟩, fun hv => hv.2⟩
  rw [this, inter_comm]; exact card_inter_add_card_sdiff A U

theorem outside (h : En G A z U d cf) {y : V} (hy : y ∉ U) : y ∈ A := by
  by_contra e; exact hy (h.cover y e)

/-- A pending vertex `p` without omitted neighbours takes an omitted vertex with few neighbours. -/
theorem correct (hO : Ore G) (h : En G A z U d 0) {J : Finset V} (hJ : ∀ v ∈ J, 2 ≤ d v)
    (h1 : ∀ v ∈ U, v ∈ A → 1 ≤ d v) (hJU : J ⊆ U) {p y : V} (hp : p ∈ U) (hpA : p ∈ A) (hy : y ∉ U)
    (hp0 : ∀ v, v ∉ U → ¬ G.Adj p v) (hc : #{v ∈ A \ J | G.Adj y v} ≤ #Uᶜ) :
    ∃ e, En G A z (insert y U) e 0 ∧ (∀ v ∈ U, v ∈ A → v ≠ p → e v = d v) ∧ e p = d p + 1 ∧ e y = 1 := by
  have c1 := h.count (fun v _ hv => hJ v hv) h1 hJU y
  have c2 : Tr.dR G U p = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => hp0 v (mem_compl.1 hv))
  exact h.attach hp hpA hy (hO p y fun e => hy (e ▸ hp)) (Or.inr (by rw [c2]; push_cast; omega))

end En

namespace St
variable {S A J : Finset V} {z : V} {t : ℕ} {L R : List (Finset V)} {d cf : V → ℕ} {C C1 C2 C3 : Finset V}

theorem inJ (h : St G A z t L d cf J) (hC : C ∈ L) {x : V} (hx : x ∈ C) (hA : x ∈ A) : x ∈ J :=
  ((h.mem x).1 ⟨C, hC, hx⟩).resolve_left fun e => e hA

/-- One component is left. -/
theorem case1 (h : St G (S.erase z) z t [C] d cf J) (hz : z ∈ S) : Goal G S z := by
  have hC : C ∈ [C] := by simp
  have cov : ∀ v, v ∉ S.erase z ∨ v ∈ J → v ∈ C := fun v hv => by simpa using (h.mem v).2 hv
  have E : En G (S.erase z) z C d cf := ⟨h.tree C hC, fun v hv => cov v (Or.inl hv), h.deg, h.off⟩
  have l := h.len
  have tot := h.tot
  simp only [List.length_singleton] at l
  obtain ⟨U, e, k1, -, k3, k4, k5⟩ := E.fill ∅ (#J + 1) C d cf (by omega) (fun v hv => by
    have := h.low v hv
    have : #(S.erase z ∩ (C ∪ ∅)) ≤ #J := card_le_card fun x hx => by
      simp only [union_empty, mem_inter] at hx; exact h.inJ hC hx.2 hx.1
    simp only [ad] at *; omega)
  refine k3.done hz fun v hv hA => ?_
  by_cases hvC : v ∈ C
  · right; rw [k4 v hvC hA]; exact h.three v (h.inJ hC hvC hA)
  · left; exact (k5 v hv hvC).1

/-- Join two components by a pending connector `p`. -/
theorem start2 (h : St G A z t [C1, C2] d cf J) {u v p : V} (hu : u ∈ C1) (hv : v ∈ C2) (fu : 0 < cf u)
    (fv : 0 < cf v) (hp : p ∈ A) (hpJ : p ∉ J) (a1 : G.Adj u p) (a2 : G.Adj v p) :
    ∃ U e, En G A z U e (sb (sb cf u) v) ∧ (∀ x ∈ A, x ∈ U ↔ x = p ∨ x ∈ J) ∧ e p = 2 ∧ ∀ x ∈ J, e x = 3 := by
  have h1 : C1 ∈ [C1, C2] := by simp
  have h2 : C2 ∈ [C1, C2] := by simp
  have D : Disjoint C1 C2 := by simpa using h.disj
  have uA := h.outA fu
  have vA := h.outA fv
  have uv : v ≠ u := fun e => (disjoint_left.1 D) hu (e ▸ hv)
  have T := (h.tree C1 h1).conn (h.tree C2 h2) D hu hv (h.notMem h1 hp hpJ) (h.notMem h2 hp hpJ) a1 a2
  have mem : ∀ x, x ∈ C1 ∪ C2 ↔ x ∉ A ∨ x ∈ J := fun x => by rw [← h.mem x]; simp
  refine ⟨_, _, ⟨T, fun x hx => mem_insert_of_mem ((mem x).2 (Or.inl hx)), fun x hx => ?_, fun x hx => ?_⟩,
    fun x hx => ?_, by simp, fun x hx => ?_⟩
  · have := h.deg x hx
    have e0 : x ≠ p := fun e => hx (e ▸ hp)
    by_cases e1 : x = u
    · subst e1; rw [sb_ne _ uv.symm, sb_self]; simp only [e0, ite_false, true_or, ite_true]; omega
    by_cases e2 : x = v
    · subst e2; rw [sb_self, sb_ne _ e1]; simp only [e0, ite_false, or_true, ite_true]; omega
    rw [sb_ne _ e2, sb_ne _ e1]; simpa [e0, e1, e2] using this
  · have := h.off x hx; have := sb_le (sb cf u) v x; have := sb_le cf u x; omega
  · rw [mem_insert, mem x]; tauto
  · have xA := h.sub hx
    simp [show x ≠ p from fun e => hpJ (e ▸ hx), show x ≠ u from fun e => uA (e ▸ xA),
      show x ≠ v from fun e => vA (e ▸ xA), h.three x hx]

/-- Two components are left. -/
theorem case2 (hO : Ore G) (h : St G (S.erase z) z t [C1, C2] d cf J) (hz : z ∈ S) (hm : Odd #(S.erase z)) :
    Goal G S z := by
  set A := S.erase z with hA
  have h1 : C1 ∈ [C1, C2] := by simp
  have h2 : C2 ∈ [C1, C2] := by simp
  have l := h.len
  have tot := h.tot
  simp only [List.length_cons, List.length_nil] at l
  obtain ⟨u, hu, fu⟩ := h.mark h1
  obtain ⟨v, hv, fv⟩ := h.mark h2
  have D : Disjoint C1 C2 := by simpa using h.disj
  have X : Cr G A t cf C1 C2 := by simpa using h.cross
  have uv : v ≠ u := fun e => (disjoint_left.1 D) hu (e ▸ hv)
  have tm : t + 1 ≤ #A := by
    have := (h.low u fu).trans (ad_le A u)
    obtain ⟨k, hk⟩ := hm
    omega
  set c1 := sb (sb cf u) v with hc1
  have cle : ∀ x, c1 x ≤ cf x := fun x => (sb_le _ _ _).trans (sb_le _ _ _)
  have s1 : ∑ x, c1 x = #J + 1 := by
    have e1 := sum_sb fu
    have e2 : ∑ x, c1 x + 1 = ∑ x, sb cf u x := sum_sb (by rw [sb_ne _ uv]; exact fv)
    omega
  have g1 : Good G A t c1 C1 := good_use (h.self C1 h1) hu fu fun x hx =>
    sb_ne _ fun e => (disjoint_left.1 D) hx (e ▸ hv)
  have g2 : Good G A t c1 C2 := good_use (h.self C2 h2) hv fv fun x hx => by
    have : x ≠ u := fun e => (disjoint_left.1 D) hu (e ▸ hx)
    simp [hc1, sb, this]
  -- the remaining mark with the fewest neighbours in `A`
  obtain ⟨w, hw, hwm⟩ := exists_min_image (univ.filter fun x => 0 < c1 x) (fun x => ad G A x) (by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hn
    have : ∑ x, c1 x = 0 := sum_eq_zero fun x hx => by have := hn hx; omega
    omega)
  have fw : 0 < c1 w := (mem_filter.1 hw).2
  have loc : ∀ x, 0 < c1 x → x ∈ C1 ∨ x ∈ C2 := fun x hx => by
    simpa using (h.mem x).2 (Or.inl (h.outA (hx.trans_le (cle x))))
  have big : ∀ x, 0 < sb c1 w x → t + 1 ≤ ad G A x := by
    intro x hx
    have hx' := hx.trans_le (sb_le _ _ _)
    have m := hwm x (mem_filter.2 ⟨mem_univ x, hx'⟩)
    have : #A + t ≤ ad G A x + ad G A w := by
      by_cases e : x = w
      · exfalso; subst e; rw [sb_self] at hx
        rcases loc x hx' with H | H
        · have := g1.1 x H; omega
        · have := g2.1 x H; omega
      rcases loc x hx' with H | H <;> rcases loc w fw with H' | H'
      · exact g1.2 x H w H' e hx' fw
      · exact X x H w H' (hx'.trans_le (cle x)) (fw.trans_le (cle w))
      · exact X.symm x H w H' (hx'.trans_le (cle x)) (fw.trans_le (cle w))
      · exact g2.2 x H w H' e hx' fw
    omega
  obtain ⟨a, haw, haJ⟩ : ∃ a ∈ A.filter (G.Adj w ·), a ∉ J := by
    by_contra hn
    push Not at hn
    have := card_le_card (show A.filter (G.Adj w ·) ⊆ J from hn)
    have := h.low w (fw.trans_le (cle w))
    simp only [ad] at this; omega
  obtain ⟨aA, aw⟩ := mem_filter.1 haw
  set B := {x ∈ A | G.Adj u x ∧ G.Adj v x} with hB
  have cB : t ≤ #B := common (X u hu v hv fu fv)
  have s2 := sum_sb fw
  have cJa := card_ins a J
  by_cases H : ∃ p ∈ B, p ∉ insert a J ∧ ∃ x ∈ A, x ∉ insert a J ∧ G.Adj p x
  · obtain ⟨p, hpB, hp, x, xA, hx, px⟩ := H
    obtain ⟨pA, up, vp⟩ := mem_filter.1 hpB
    simp only [mem_insert, not_or] at hp hx
    have xp : x ≠ p := px.ne.symm
    obtain ⟨U0, e0, k1, k2, k3, k4⟩ := h.start2 hu hv fu fv pA hp.2 up vp
    have pU := (k2 p pA).2 (Or.inl rfl)
    have xU : x ∉ U0 := fun e => by rcases (k2 x xA).1 e with e | e; exacts [xp e, hx.2 e]
    obtain ⟨e1, m1, m2, m3, m4⟩ := k1.attach pU pA xU (fun e => absurd px e) (Or.inl px)
    have aU : a ∉ insert x U0 := fun e => by
      rcases mem_insert.1 e with e | e
      · exact hx.1 e.symm
      · rcases (k2 a aA).1 e with e | e; exacts [hp.1 e.symm, haJ e]
    obtain ⟨e2, n1, n2, n3⟩ := m1.fill1 fw aU aw
    obtain ⟨U, e, o1, -, o3, o4, o5⟩ := n1.fill ∅ #J _ e2 _ (by rw [← hc1]; omega) (fun y hy => by
      have b1 := big y hy
      have : A ∩ (insert a (insert x U0) ∪ ∅) ⊆ insert a (insert x (insert p J)) := fun y hy => by
        simp only [union_empty, mem_inter, mem_insert] at hy ⊢
        have := k2 y hy.1; tauto
      have := card_le_card this
      have := card_ins a (insert x (insert p J))
      have := card_ins x (insert p J)
      have := card_ins p J
      simp only [ad] at b1; omega)
    refine o3.done hz fun y hy yA => ?_
    by_cases hy1 : y ∈ insert a (insert x U0)
    · rw [o4 y hy1 yA]
      by_cases q1 : y = a
      · left; rw [q1, n3]
      have hy2 := (mem_insert.1 hy1).resolve_left q1
      rw [n2 y hy2 yA]
      by_cases q2 : y = x
      · left; rw [q2, m4]
      have hy3 := (mem_insert.1 hy2).resolve_left q2
      right
      by_cases q3 : y = p
      · rw [q3, m3, k3]
      · rw [m2 y hy3 yA q3, k4 y (((k2 y yA).1 hy3).resolve_left q3)]
    · left; exact (o5 y hy hy1).1
  · push Not at H
    obtain ⟨p, hpB, hp⟩ : ∃ p ∈ B, p ∉ insert a J := by
      by_contra hn
      push Not at hn
      have := card_le_card (show B ⊆ insert a J from hn)
      omega
    have iso := H p hpB hp
    obtain ⟨pA, up, vp⟩ := mem_filter.1 hpB
    simp only [mem_insert, not_or] at hp
    obtain ⟨U0, e0, k1, k2, k3, k4⟩ := h.start2 hu hv fu fv pA hp.2 up vp
    have aU : a ∉ U0 := fun e => by rcases (k2 a aA).1 e with e | e; exacts [hp.1 e.symm, haJ e]
    obtain ⟨e2, n1, n2, n3⟩ := k1.fill1 fw aU aw
    have used : A ∩ (insert a U0 ∪ ∅) = insert a (insert p J) := by
      ext y; simp only [union_empty, mem_inter, mem_insert]
      constructor
      · rintro ⟨yA, hy⟩; have := k2 y yA; tauto
      · rintro (rfl | rfl | hy)
        · exact ⟨aA, Or.inl rfl⟩
        · exact ⟨pA, Or.inr ((k2 y pA).2 (Or.inl rfl))⟩
        · exact ⟨h.sub hy, Or.inr ((k2 y (h.sub hy)).2 (Or.inr hy))⟩
    have cu : #(insert a (insert p J)) = #J + 2 := by
      rw [card_insert_of_notMem (by simp [Ne.symm hp.1, haJ]), card_insert_of_notMem hp.2]
    obtain ⟨U, e, o1, o2, o3, o4, o5⟩ := n1.fill ∅ #J _ e2 _ (by rw [← hc1]; omega) (fun y hy => by
      have b1 := big y hy
      rw [used, cu]
      simp only [ad] at b1; omega)
    have o6 := o3.compl
    rw [union_empty] at used
    rw [o2, inter_comm, used, cu] at o6
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #Uᶜ)
    have hy := mem_compl.1 hy
    have yA := o3.outside hy
    have U0U : ∀ x ∈ U0, x ∈ U := fun x hx => o1 (mem_insert_of_mem hx)
    have aU' : a ∈ U := o1 (mem_insert_self _ _)
    have JU : J ⊆ U := fun x hx => U0U x ((k2 x (h.sub hx)).2 (Or.inr hx))
    have pU := (k2 p pA).2 (Or.inl rfl)
    have out : ∀ x, x ∉ U → x ∈ A ∧ x ∉ insert a J := fun x hx =>
      ⟨o3.outside hx, fun e => by rcases mem_insert.1 e with e | e; exacts [hx (e ▸ aU'), hx (JU e)]⟩
    have val : ∀ x ∈ U, x ∈ A → (x = p ∧ e x = 2) ∨ (x ≠ p ∧ x ∈ J ∧ e x = 3) ∨ (x ≠ p ∧ e x = 1) := by
      intro x hx xA
      by_cases q1 : x = a
      · right; right
        exact ⟨fun e => hp.1 (e.symm.trans q1), by rw [q1, o4 a (mem_insert_self _ _) aA, n3]⟩
      by_cases q2 : x ∈ U0
      · have : e x = e0 x := by rw [o4 x (mem_insert_of_mem q2) xA, n2 x q2 xA]
        by_cases q3 : x = p
        · left; exact ⟨q3, by rw [this, q3, k3]⟩
        · right; left
          have := ((k2 x xA).1 q2).resolve_left q3
          exact ⟨q3, this, by rw [‹e x = e0 x›, k4 x this]⟩
      · right; right
        exact ⟨fun e => q2 (e ▸ pU), (o5 x hx (by simp [q1, q2])).1⟩
    have small : #{x ∈ A \ J | G.Adj y x} ≤ #Uᶜ := by
      by_cases yB : y ∈ B
      · have : {x ∈ A \ J | G.Adj y x} ⊆ {a} := fun x hx => by
          simp only [mem_filter, mem_sdiff] at hx
          by_contra ne
          exact H y yB (out y hy).2 x hx.1.1 (by simp at ne ⊢; exact ⟨ne, hx.1.2⟩) hx.2
        have := card_le_card this
        simp at this; omega
      · have sub : {x ∈ A \ J | G.Adj y x} ⊆ insert a ((A \ B).erase y) := fun x hx => by
          simp only [mem_filter, mem_sdiff] at hx
          by_cases q : x = a
          · simp [q]
          refine mem_insert_of_mem (mem_erase.2 ⟨hx.2.ne.symm, mem_sdiff.2 ⟨hx.1.1, fun xB => ?_⟩⟩)
          exact H x xB (by simp [q, hx.1.2]) y yA (out y hy).2 hx.2.symm
        have c1 := card_le_card sub
        have c2 := card_ins a ((A \ B).erase y)
        have c3 := card_erase_add_one (mem_sdiff.2 ⟨yA, yB⟩)
        have c4 := card_sdiff_add_card_eq_card (filter_subset (fun x => G.Adj u x ∧ G.Adj v x) A)
        rw [← hB] at c4
        omega
    obtain ⟨e', r1, r2, r3, r4⟩ := o3.correct hO (J := J) (fun x hx => by
        rcases val x (JU hx) (h.sub hx) with q | q | q
        · exact absurd (q.1 ▸ hx) hp.2
        · omega
        · rw [o4 x (mem_insert_of_mem ((k2 x (h.sub hx)).2 (Or.inr hx))) (h.sub hx),
            n2 x ((k2 x (h.sub hx)).2 (Or.inr hx)) (h.sub hx), k4 x hx]; omega)
      (fun x hx xA => by rcases val x hx xA with q | q | q <;> omega) JU (U0U p pU) pA hy
      (fun x hx => iso x (out x hx).1 (out x hx).2) small
    refine r1.done hz fun x hx xA => ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inl r4
    rcases val x hx xA with q | q | q
    · right; rw [q.1, r3, ← q.1, q.2]
    · right; rw [r2 x hx xA q.1, q.2.2]
    · left; rw [r2 x hx xA q.1, q.2]

end St
end OreTree
