module

public import OreTree.Small

/-!
# Three components without a merge, and the end of Section 2
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace St
variable {S A J : Finset V} {z : V} {t : ℕ} {L R : List (Finset V)} {d cf : V → ℕ} {C C1 C2 C3 : Finset V}

/-- Join three components by two pending connectors. -/
theorem start3 (h : St G A z t [C1, C2, C3] d cf J) {u u' v w p q : V} (hu : u ∈ C1) (hu' : u' ∈ C1) (hv : v ∈ C2)
    (hw : w ∈ C3) (fu : 0 < cf u) (fu' : 0 < sb cf u u') (fv : 0 < cf v) (fw : 0 < cf w) (hp : p ∈ A) (hpJ : p ∉ J)
    (hq : q ∈ A) (hqJ : q ∉ J) (hpq : p ≠ q) (a1 : G.Adj u p) (a2 : G.Adj v p) (a3 : G.Adj u' q) (a4 : G.Adj w q) :
    ∃ U e c, En G A z U e c ∧ ∑ x, c x = #J + 1 ∧ (∀ x, 0 < c x → 0 < cf x) ∧
      (∀ x ∈ A, x ∈ U ↔ x = p ∨ x = q ∨ x ∈ J) ∧ e p = 2 ∧ e q = 2 ∧ ∀ x ∈ J, e x = 3 := by
  have h1 : C1 ∈ [C1, C2, C3] := by simp
  have h2 : C2 ∈ [C1, C2, C3] := by simp
  have h3 : C3 ∈ [C1, C2, C3] := by simp
  have D := h.disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at D
  obtain ⟨⟨D12, D13⟩, D23, -⟩ := D
  have fu0 : 0 < cf u' := fu'.trans_le (sb_le _ _ _)
  have uA := h.outA fu
  have uA' := h.outA fu0
  have vA := h.outA fv
  have wA := h.outA fw
  have uv : v ≠ u := fun e => (disjoint_left.1 D12) hu (e ▸ hv)
  have uv' : u' ≠ v := fun e => (disjoint_left.1 D12) hu' (e ▸ hv)
  have uw : w ≠ u := fun e => (disjoint_left.1 D13) hu (e ▸ hw)
  have uw' : w ≠ u' := fun e => (disjoint_left.1 D13) hu' (e ▸ hw)
  have vw : w ≠ v := fun e => (disjoint_left.1 D23) hv (e ▸ hw)
  have T := (h.tree C1 h1).conn (h.tree C2 h2) D12 hu hv (h.notMem h1 hp hpJ) (h.notMem h2 hp hpJ) a1 a2
  have p3 := h.notMem h3 hp hpJ
  have T3 : Tr G C3 (fun x => if x = p then 2 else d x + if x = u ∨ x = v then 1 else 0) :=
    (h.tree C3 h3).congr fun x hx => by
      simp [show x ≠ p from fun e => p3 (e ▸ hx), show x ≠ u from fun e => (disjoint_left.1 D13) hu (e ▸ hx),
        show x ≠ v from fun e => (disjoint_left.1 D23) hv (e ▸ hx)]
  have T' := T.conn T3 (by rw [disjoint_insert_left, disjoint_union_left]; exact ⟨p3, D13, D23⟩)
    (mem_insert_of_mem (mem_union_left _ hu')) hw
    (by simp only [mem_insert, mem_union, not_or]
        exact ⟨hpq.symm, h.notMem h1 hq hqJ, h.notMem h2 hq hqJ⟩) (h.notMem h3 hq hqJ) a3 a4
  have mem : ∀ x, (x ∈ C1 ∨ x ∈ C2 ∨ x ∈ C3) ↔ x ∉ A ∨ x ∈ J := fun x => by rw [← h.mem x]; simp
  have e1 := sum_sb fu
  have e2 : ∑ x, sb (sb cf u) v x + 1 = ∑ x, sb cf u x := sum_sb (by rw [sb_ne _ uv]; exact fv)
  have e3 : ∑ x, sb (sb (sb cf u) v) u' x + 1 = ∑ x, sb (sb cf u) v x := sum_sb (by rw [sb_ne _ uv']; exact fu')
  have e4 : ∑ x, sb (sb (sb (sb cf u) v) u') w x + 1 = ∑ x, sb (sb (sb cf u) v) u' x :=
    sum_sb (by rw [sb_ne _ uw', sb_ne _ vw, sb_ne _ uw]; exact fw)
  have l := h.len
  have tot := h.tot
  simp only [List.length_cons, List.length_nil] at l
  have cle : ∀ x, sb (sb (sb (sb cf u) v) u') w x ≤ cf x := fun x =>
    (sb_le _ _ _).trans ((sb_le _ _ _).trans ((sb_le _ _ _).trans (sb_le _ _ _)))
  refine ⟨_, _, sb (sb (sb (sb cf u) v) u') w, ⟨T', fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, by omega,
    fun x hx => hx.trans_le (cle x), fun x hx => ?_, by simp [hpq, show p ≠ u' from fun e => uA' (e ▸ hp),
      show p ≠ w from fun e => wA (e ▸ hp)], by simp, fun x hx => ?_⟩
  · have := (mem x).2 (Or.inl hx)
    simp only [mem_insert, mem_union]; tauto
  · have := h.deg x hx
    have n1 : x ≠ p := fun e => hx (e ▸ hp)
    have n2 : x ≠ q := fun e => hx (e ▸ hq)
    have k1 : (if x = u ∨ x = v then 1 else 0) = (if x = u then 1 else 0) + if x = v then 1 else 0 := by
      by_cases a : x = u
      · simp [a, uv.symm]
      · simp [a]
    have k2 : (if x = u' ∨ x = w then 1 else 0) = (if x = u' then 1 else 0) + if x = w then 1 else 0 := by
      by_cases a : x = u'
      · simp [a, uw'.symm]
      · simp [a]
    have k3 : (if x = u then 1 else 0) + (if x = v then 1 else 0) + (if x = u' then 1 else 0) +
        (if x = w then 1 else 0) ≤ cf x := by
      by_cases a : x = u
      · subst a
        by_cases b : x = u'
        · subst b; rw [sb_self] at fu'; simp only [uv.symm, uw.symm, ite_true, ite_false]; omega
        · simp only [uv.symm, uw.symm, b, ite_true, ite_false]; omega
      by_cases b : x = u'
      · subst b; simp only [a, uv', uw'.symm, ite_true, ite_false]; omega
      by_cases c : x = v
      · subst c; simp only [a, b, vw.symm, ite_true, ite_false]; omega
      by_cases c' : x = w
      · subst c'; simp only [a, b, c, ite_true, ite_false]; omega
      · simp only [a, b, c, c', ite_false]; omega
    simp only [n1, n2, ite_false, k1, k2, sb]
    omega
  · have := h.off x hx; have := cle x; omega
  · have := mem x
    simp only [mem_insert, mem_union]
    tauto
  · have xA := h.sub hx
    simp [show x ≠ p from fun e => hpJ (e ▸ hx), show x ≠ q from fun e => hqJ (e ▸ hx),
      show x ≠ u from fun e => uA (e ▸ xA), show x ≠ v from fun e => vA (e ▸ xA),
      show x ≠ u' from fun e => uA' (e ▸ xA), show x ≠ w from fun e => wA (e ▸ xA), h.three x hx]

/-- The first connector has an extra leaf. -/
theorem case3a (hO : Ore G) (h : St G (S.erase z) z t [C1, C2, C3] d cf J) (hz : z ∈ S) {u u' v w p x : V}
    (hu : u ∈ C1) (hu' : u' ∈ C1) (hv : v ∈ C2) (hw : w ∈ C3) (fu : 0 < cf u) (fu' : 0 < sb cf u u') (fv : 0 < cf v)
    (fw : 0 < cf w) (wide : ∀ y, 0 < cf y → t + 3 ≤ ad G (S.erase z) y)
    (sep : ∀ y ∈ S.erase z, G.Adj u y → G.Adj v y → G.Adj u' y → G.Adj w y → y ∈ J)
    (cr : #(S.erase z) + t ≤ ad G (S.erase z) u' + ad G (S.erase z) w)
    (hp : p ∈ S.erase z) (hpJ : p ∉ J) (a1 : G.Adj u p) (a2 : G.Adj v p) (hx : x ∈ S.erase z) (hxJ : x ∉ J)
    (px : G.Adj p x) : Goal G S z := by
  set A := S.erase z with hA
  have l := h.len
  simp only [List.length_cons, List.length_nil] at l
  set B := {y ∈ A | G.Adj u' y ∧ G.Adj w y} with hB
  have cB : t ≤ #B := common cr
  set D := insert p (insert x J) with hD
  have xp : x ≠ p := px.ne.symm
  have pB : p ∉ B := fun e => by
    obtain ⟨-, b1, b2⟩ := mem_filter.1 e; exact hpJ (sep p hp a1 a2 b1 b2)
  have cBD : #J + 2 ≤ #(B \ D) := by
    have : B ⊆ (B \ D) ∪ insert x J := fun y hy => by
      by_cases e : y ∈ D
      · rcases mem_insert.1 e with e | e
        · exact absurd (e ▸ hy) pB
        · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.2 ⟨hy, e⟩)
    have := card_le_card this
    have := card_union_le (B \ D) (insert x J)
    have := card_ins x J
    omega
  by_cases H : ∃ q ∈ B \ D, ∃ y ∈ A, y ∉ D ∧ G.Adj q y
  · obtain ⟨q, hq, y, yA, hy, qy⟩ := H
    obtain ⟨hq, hqD⟩ := mem_sdiff.1 hq
    obtain ⟨qA, b1, b2⟩ := mem_filter.1 hq
    simp only [hD, mem_insert, not_or] at hqD hy
    obtain ⟨U0, e0, c, k1, k2, k3, k4, k5, k6, k7⟩ := h.start3 hu hu' hv hw fu fu' fv fw hp hpJ qA hqD.2.2
      (Ne.symm hqD.1) a1 a2 b1 b2
    have pU := (k4 p hp).2 (Or.inl rfl)
    have qU := (k4 q qA).2 (Or.inr (Or.inl rfl))
    have xU : x ∉ U0 := fun e => by
      rcases (k4 x hx).1 e with e | e | e; exacts [xp e, hqD.2.1 e.symm, hxJ e]
    obtain ⟨e1, m1, m2, m3, m4⟩ := k1.attach pU hp xU (fun e => absurd px e) (Or.inl px)
    have yU : y ∉ insert x U0 := fun e => by
      rcases mem_insert.1 e with e | e
      · exact hy.2.1 e
      · rcases (k4 y yA).1 e with e | e | e; exacts [hy.1 e, qy.ne e.symm, hy.2.2 e]
    obtain ⟨e2, n1, n2, n3, n4⟩ := m1.attach (mem_insert_of_mem qU) qA yU (fun e => absurd qy e) (Or.inl qy)
    obtain ⟨U, e, o1, -, o3, o4, o5⟩ := n1.fill ∅ (#J + 1) _ e2 _ k2 (fun s hs => by
      have b1 := wide s (k3 s hs)
      have : A ∩ (insert y (insert x U0) ∪ ∅) ⊆ insert y (insert x (insert p (insert q J))) := fun s hs => by
        simp only [union_empty, mem_inter, mem_insert] at hs ⊢
        have := k4 s hs.1; tauto
      have := card_le_card this
      have := card_ins y (insert x (insert p (insert q J)))
      have := card_ins x (insert p (insert q J))
      have := card_ins p (insert q J)
      have := card_ins q J
      simp only [ad] at b1; omega)
    refine o3.done hz fun s hs sA => ?_
    by_cases hs1 : s ∈ insert y (insert x U0)
    · rw [o4 s hs1 sA]
      by_cases q1 : s = y
      · left; rw [q1, n4]
      have hs2 := (mem_insert.1 hs1).resolve_left q1
      by_cases q2 : s = q
      · right; rw [q2, n3, m2 q qU qA (fun e => hqD.1 e), k6]
      rw [n2 s hs2 sA q2]
      by_cases q3 : s = x
      · left; rw [q3, m4]
      have hs3 := (mem_insert.1 hs2).resolve_left q3
      right
      by_cases q4 : s = p
      · rw [q4, m3, k5]
      · rw [m2 s hs3 sA q4, k7 s (((k4 s sA).1 hs3).resolve_left q4 |>.resolve_left q2)]
    · left; exact (o5 s hs hs1).1
  · push Not at H
    obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < #(B \ D))
    obtain ⟨y, hyB, hyq⟩ := exists_mem_ne (by omega : 1 < #(B \ D)) q
    have isoq := H q hq
    have isoy := H y hyB
    obtain ⟨hq, hqD⟩ := mem_sdiff.1 hq
    obtain ⟨qA, b1, b2⟩ := mem_filter.1 hq
    obtain ⟨hy, hyD⟩ := mem_sdiff.1 hyB
    have yA := (mem_filter.1 hy).1
    simp only [hD, mem_insert, not_or] at hqD hyD
    obtain ⟨U0, e0, c, k1, k2, k3, k4, k5, k6, k7⟩ := h.start3 hu hu' hv hw fu fu' fv fw hp hpJ qA hqD.2.2
      (Ne.symm hqD.1) a1 a2 b1 b2
    have pU := (k4 p hp).2 (Or.inl rfl)
    have qU := (k4 q qA).2 (Or.inr (Or.inl rfl))
    have xU : x ∉ U0 := fun e => by
      rcases (k4 x hx).1 e with e | e | e; exacts [xp e, hqD.2.1 e.symm, hxJ e]
    obtain ⟨e1, m1, m2, m3, m4⟩ := k1.attach pU hp xU (fun e => absurd px e) (Or.inl px)
    have yU : y ∉ insert x U0 := fun e => by
      rcases mem_insert.1 e with e | e
      · exact hyD.2.1 e
      · rcases (k4 y yA).1 e with e | e | e; exacts [hyD.1 e, hyq e, hyD.2.2 e]
    obtain ⟨U, e, o1, -, o3, o4, o5⟩ := m1.fill {y} (#J + 1) _ e1 _ k2 (fun s hs => by
      have b1 := wide s (k3 s hs)
      have : A ∩ (insert x U0 ∪ {y}) ⊆ insert y (insert x (insert p (insert q J))) := fun s hs => by
        simp only [mem_union, mem_singleton, mem_inter, mem_insert] at hs ⊢
        have := k4 s hs.1; tauto
      have := card_le_card this
      have := card_ins y (insert x (insert p (insert q J)))
      have := card_ins x (insert p (insert q J))
      have := card_ins p (insert q J)
      have := card_ins q J
      simp only [ad] at b1; omega)
    have hyU : y ∉ U := fun e => (o5 y e yU).2 (mem_singleton_self y)
    have U0U : ∀ s ∈ U0, s ∈ U := fun s hs => o1 (mem_insert_of_mem hs)
    have JU : insert p J ⊆ U := fun s hs => by
      rcases mem_insert.1 hs with e | e
      · exact e ▸ U0U p pU
      · exact U0U s ((k4 s (h.sub e)).2 (Or.inr (Or.inr e)))
    have xU' : x ∈ U := o1 (mem_insert_self _ _)
    have out : ∀ s, s ∉ U → s ∈ A ∧ s ∉ D := fun s hs => ⟨o3.outside hs, fun e => by
      simp only [hD, mem_insert] at e
      rcases e with e | e | e
      exacts [hs (e ▸ U0U p pU), hs (e ▸ xU'), hs (JU (mem_insert_of_mem e))]⟩
    have val : ∀ s ∈ U, s ∈ A → (s = q ∧ e s = 2) ∨ (s ≠ q ∧ s ∈ insert p J ∧ e s = 3) ∨ (s ≠ q ∧ s ∉ insert p J ∧ e s = 1) := by
      intro s hs sA
      by_cases q1 : s = x
      · right; right
        refine ⟨fun e => hqD.2.1 (e.symm.trans q1), ?_, by rw [q1, o4 x (mem_insert_self _ _) hx, m4]⟩
        rw [q1, mem_insert, not_or]; exact ⟨xp, hxJ⟩
      by_cases q2 : s ∈ U0
      · by_cases q3 : s = p
        · right; left
          refine ⟨fun e => hqD.1 (e.symm.trans q3), mem_insert.2 (Or.inl q3), ?_⟩
          rw [o4 s (mem_insert_of_mem q2) sA, q3, m3, k5]
        have : e s = e0 s := by rw [o4 s (mem_insert_of_mem q2) sA, m2 s q2 sA q3]
        by_cases q4 : s = q
        · left; exact ⟨q4, by rw [this, q4, k6]⟩
        · right; left
          have sJ := (((k4 s sA).1 q2).resolve_left q3).resolve_left q4
          exact ⟨q4, mem_insert_of_mem sJ, by rw [this, k7 s sJ]⟩
      · right; right
        refine ⟨fun e => q2 (e ▸ qU), fun e => q2 ?_, (o5 s hs (by simp [q1, q2])).1⟩
        rcases mem_insert.1 e with e | e
        · exact e ▸ pU
        · exact (k4 s sA).2 (Or.inr (Or.inr e))
    have rpos := card_pos.2 ⟨y, mem_compl.2 hyU⟩
    obtain ⟨e', r1, r2, r3, r4⟩ := o3.correct hO (J := insert p J) (fun s hs => by
        have sA : s ∈ A := by rcases mem_insert.1 hs with e | e; exacts [e ▸ hp, h.sub e]
        rcases val s (JU hs) sA with q | q | q
        · omega
        · omega
        · exact absurd hs q.2.1)
      (fun s hs sA => by rcases val s hs sA with q | q | q <;> omega) JU (U0U q qU) qA hyU
      (fun s hs => isoq s (out s hs).1 (out s hs).2) (by
        have : {s ∈ A \ insert p J | G.Adj y s} ⊆ {x} := fun s hs => by
          simp only [mem_filter, mem_sdiff, mem_insert, not_or] at hs
          by_contra ne
          exact isoy s hs.1.1 (by simp only [hD, mem_insert, not_or]; simp at ne; exact ⟨hs.1.2.1, ne, hs.1.2.2⟩) hs.2
        have := card_le_card this
        simp at this; omega)
    refine r1.done hz fun s hs sA => ?_
    rcases mem_insert.1 hs with rfl | hs
    · exact Or.inl r4
    rcases val s hs sA with q | q | q
    · right; rw [q.1, r3, ← q.1, q.2]
    · right; rw [r2 s hs sA q.1, q.2.2]
    · left; rw [r2 s hs sA q.1, q.2.2]

/-- Neither connector has an extra leaf. -/
theorem case3b (hO : Ore G) (h : St G (S.erase z) z t [C1, C2, C3] d cf J) (hz : z ∈ S) {u u' v w : V}
    (hu : u ∈ C1) (hu' : u' ∈ C1) (hv : v ∈ C2) (hw : w ∈ C3) (fu : 0 < cf u) (fu' : 0 < sb cf u u') (fv : 0 < cf v)
    (fw : 0 < cf w) (wide : ∀ y, 0 < cf y → t + 3 ≤ ad G (S.erase z) y)
    (sep : ∀ y ∈ S.erase z, G.Adj u y → G.Adj v y → G.Adj u' y → G.Adj w y → y ∈ J)
    (cr1 : #(S.erase z) + t ≤ ad G (S.erase z) u + ad G (S.erase z) v)
    (cr2 : #(S.erase z) + t ≤ ad G (S.erase z) u' + ad G (S.erase z) w)
    (iso1 : ∀ p ∈ S.erase z, p ∉ J → G.Adj u p → G.Adj v p → ∀ x ∈ S.erase z, x ∉ J → ¬ G.Adj p x)
    (iso2 : ∀ p ∈ S.erase z, p ∉ J → G.Adj u' p → G.Adj w p → ∀ x ∈ S.erase z, x ∉ J → ¬ G.Adj p x) : Goal G S z := by
  set A := S.erase z with hA
  have l := h.len
  simp only [List.length_cons, List.length_nil] at l
  have big : ∀ B : Finset V, t ≤ #B → #J + 3 ≤ #(B \ J) := fun B hB => by
    have := card_le_card (show B ⊆ (B \ J) ∪ J from fun y hy => by
      by_cases e : y ∈ J
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.2 ⟨hy, e⟩))
    have := card_union_le (B \ J) J
    omega
  have c1 := big _ (common cr1)
  have c2 := big _ (common cr2)
  obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < #({x ∈ A | G.Adj u x ∧ G.Adj v x} \ J))
  obtain ⟨y, hy, yp⟩ := exists_mem_ne (by omega : 1 < #({x ∈ A | G.Adj u x ∧ G.Adj v x} \ J)) p
  obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < #({x ∈ A | G.Adj u' x ∧ G.Adj w x} \ J))
  obtain ⟨y', hy', yq'⟩ := exists_mem_ne (by omega : 1 < #({x ∈ A | G.Adj u' x ∧ G.Adj w x} \ J)) q
  simp only [mem_sdiff, mem_filter] at hp hy hq hy'
  obtain ⟨⟨pA, a1, a2⟩, pJ⟩ := hp
  obtain ⟨⟨yA, b1, b2⟩, yJ⟩ := hy
  obtain ⟨⟨qA, a3, a4⟩, qJ⟩ := hq
  obtain ⟨⟨yA', b3, b4⟩, yJ'⟩ := hy'
  have pq : p ≠ q := fun e => by subst e; exact pJ (sep p pA a1 a2 a3 a4)
  have yq : y ≠ q := fun e => by subst e; exact yJ (sep y yA b1 b2 a3 a4)
  have yp' : y' ≠ p := fun e => by subst e; exact yJ' (sep y' yA' a1 a2 b3 b4)
  have yy' : y' ≠ y := fun e => by subst e; exact yJ' (sep y' yA' b1 b2 b3 b4)
  obtain ⟨U0, e0, c, k1, k2, k3, k4, k5, k6, k7⟩ := h.start3 hu hu' hv hw fu fu' fv fw pA pJ qA qJ pq a1 a2 a3 a4
  have pU := (k4 p pA).2 (Or.inl rfl)
  have qU := (k4 q qA).2 (Or.inr (Or.inl rfl))
  have yU : y ∉ U0 := fun e => by rcases (k4 y yA).1 e with e | e | e; exacts [yp e, yq e, yJ e]
  have yU' : y' ∉ U0 := fun e => by rcases (k4 y' yA').1 e with e | e | e; exacts [yp' e, yq' e, yJ' e]
  obtain ⟨U, e, o1, -, o3, o4, o5⟩ := k1.fill {y, y'} (#J + 1) _ e0 _ k2 (fun s hs => by
    have b1 := wide s (k3 s hs)
    have : A ∩ (U0 ∪ {y, y'}) ⊆ insert y (insert y' (insert p (insert q J))) := fun s hs => by
      simp only [mem_union, mem_singleton, mem_inter, mem_insert] at hs ⊢
      have := k4 s hs.1; tauto
    have := card_le_card this
    have := card_ins y (insert y' (insert p (insert q J)))
    have := card_ins y' (insert p (insert q J))
    have := card_ins p (insert q J)
    have := card_ins q J
    simp only [ad] at b1; omega)
  have hyU : y ∉ U := fun e => (o5 y e yU).2 (by simp)
  have hyU' : y' ∉ U := fun e => (o5 y' e yU').2 (by simp)
  have JU : J ⊆ U := fun s hs => o1 ((k4 s (h.sub hs)).2 (Or.inr (Or.inr hs)))
  have out : ∀ s, s ∉ U → s ∈ A ∧ s ∉ J := fun s hs => ⟨o3.outside hs, fun e => hs (JU e)⟩
  have val : ∀ s ∈ U, s ∈ A → (s = p ∧ e s = 2) ∨ (s = q ∧ e s = 2) ∨
      (s ≠ p ∧ s ≠ q ∧ s ∈ J ∧ e s = 3) ∨ (s ≠ p ∧ s ≠ q ∧ s ∉ J ∧ e s = 1) := by
    intro s hs sA
    by_cases q2 : s ∈ U0
    · have h0 := o4 s q2 sA
      by_cases q3 : s = p
      · left; exact ⟨q3, by rw [h0, q3, k5]⟩
      by_cases q4 : s = q
      · right; left; exact ⟨q4, by rw [h0, q4, k6]⟩
      have sJ := (((k4 s sA).1 q2).resolve_left q3).resolve_left q4
      right; right; left; exact ⟨q3, q4, sJ, by rw [h0, k7 s sJ]⟩
    · right; right; right
      exact ⟨fun e => q2 (e ▸ pU), fun e => q2 (e ▸ qU), fun e => q2 ((k4 s sA).2 (Or.inr (Or.inr e))), (o5 s hs q2).1⟩
  have none1 : {s ∈ A \ J | G.Adj y s} = ∅ := filter_eq_empty_iff.2 fun s hs =>
    iso1 y yA yJ b1 b2 s (mem_sdiff.1 hs).1 (mem_sdiff.1 hs).2
  have none2 : {s ∈ A \ J | G.Adj y' s} = ∅ := filter_eq_empty_iff.2 fun s hs =>
    iso2 y' yA' yJ' b3 b4 s (mem_sdiff.1 hs).1 (mem_sdiff.1 hs).2
  obtain ⟨e1, r1, r2, r3, r4⟩ := o3.correct hO (J := J) (fun s hs => by
      rcases val s (JU hs) (h.sub hs) with q | q | q | q
      · omega
      · omega
      · omega
      · exact absurd hs q.2.2.1)
    (fun s hs sA => by rcases val s hs sA with q | q | q | q <;> omega) JU (o1 pU) pA hyU
    (fun s hs => iso1 p pA pJ a1 a2 s (out s hs).1 (out s hs).2) (by rw [none1]; simp)
  have val' : ∀ s ∈ insert y U, s ∈ A → (s = q ∧ e1 s = 2) ∨ (s ≠ q ∧ e1 s = 3) ∨ (s ≠ q ∧ s ∉ J ∧ e1 s = 1) := by
    intro s hs sA
    rcases mem_insert.1 hs with rfl | hs
    · right; right; exact ⟨yq, yJ, r4⟩
    rcases val s hs sA with g | g | g | g
    · right; left; exact ⟨fun e => pq (g.1.symm.trans e), by rw [g.1, r3, ← g.1, g.2]⟩
    · left; exact ⟨g.1, by rw [r2 s hs sA (fun e => pq (e.symm.trans g.1)), g.2]⟩
    · right; left; exact ⟨g.2.1, by rw [r2 s hs sA g.1, g.2.2.2]⟩
    · right; right; exact ⟨g.2.1, g.2.2.1, by rw [r2 s hs sA g.1, g.2.2.2]⟩
  obtain ⟨e2, w1, w2, w3, w4⟩ := r1.correct hO (J := J) (fun s hs => by
      rcases val' s (mem_insert_of_mem (JU hs)) (h.sub hs) with q | q | q
      · omega
      · omega
      · exact absurd hs q.2.1)
    (fun s hs sA => by rcases val' s hs sA with q | q | q <;> omega) (JU.trans (subset_insert _ _))
    (mem_insert_of_mem (o1 qU)) qA (show y' ∉ insert y U by simp [yy', hyU'])
    (fun s hs => iso2 q qA qJ a3 a4 s (out s fun e => hs (mem_insert_of_mem e)).1
      (out s fun e => hs (mem_insert_of_mem e)).2) (by rw [none2]; simp)
  refine w1.done hz fun s hs sA => ?_
  rcases mem_insert.1 hs with rfl | hs
  · exact Or.inl w4
  rcases val' s hs sA with q | q | q
  · right; rw [q.1, w3, ← q.1, q.2]
  · right; rw [w2 s hs sA q.1, q.2]
  · left; rw [w2 s hs sA q.1, q.2.2]

/-- Three components without a merge, the first one with two marks. -/
theorem case3' (hO : Ore G) (h : St G (S.erase z) z t [C1, C2, C3] d cf J) (hz : z ∈ S)
    (stuck : ∀ u1 ∈ C1, ∀ u2 ∈ C2, ∀ u3 ∈ C3, 0 < cf u1 → 0 < cf u2 → 0 < cf u3 → ∀ p ∈ S.erase z, G.Adj u1 p →
      G.Adj u2 p → G.Adj u3 p → p ∈ J) (h2 : 2 ≤ ∑ v ∈ C1, cf v) : Goal G S z := by
  set A := S.erase z with hA
  have l := h.len
  simp only [List.length_cons, List.length_nil] at l
  have X := h.cross
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at X
  obtain ⟨⟨X12, X13⟩, X23, -⟩ := X
  obtain ⟨u, hu, fu⟩ := h.mark (C := C1) (by simp)
  obtain ⟨v, hv, fv⟩ := h.mark (C := C2) (by simp)
  obtain ⟨w, hw, fw⟩ := h.mark (C := C3) (by simp)
  obtain ⟨u', hu', fu'⟩ : ∃ u' ∈ C1, 0 < sb cf u u' := by
    by_contra hn
    push Not at hn
    have e := sum_sb_on hu fu
    have : ∑ x ∈ C1, sb cf u x = 0 := sum_eq_zero fun x hx => by have := hn x hx; omega
    omega
  have fu0 : 0 < cf u' := fu'.trans_le (sb_le _ _ _)
  -- two common neighbourhoods that meet only in `J`
  have two : ∀ x a b, #A + t ≤ ad G A x + ad G A a → #A + t ≤ ad G A x + ad G A b →
      (∀ p ∈ A, G.Adj x p → G.Adj a p → G.Adj b p → p ∈ J) → t + 3 ≤ ad G A x := by
    intro x a b h1 h2 h3
    have k1 := common h1
    have k2 := common h2
    have k3 := card_union_add_card_inter {p ∈ A | G.Adj x p ∧ G.Adj a p} {p ∈ A | G.Adj x p ∧ G.Adj b p}
    have k4 : #({p ∈ A | G.Adj x p ∧ G.Adj a p} ∩ {p ∈ A | G.Adj x p ∧ G.Adj b p}) ≤ #J :=
      card_le_card fun p hp => by
        simp only [mem_inter, mem_filter] at hp
        exact h3 p hp.1.1 hp.1.2.1 hp.1.2.2 hp.2.2.2
    have k5 : #({p ∈ A | G.Adj x p ∧ G.Adj a p} ∪ {p ∈ A | G.Adj x p ∧ G.Adj b p}) ≤ ad G A x :=
      card_le_card fun p hp => by
        simp only [mem_union, mem_filter] at hp ⊢; tauto
    omega
  have wide : ∀ y, 0 < cf y → t + 3 ≤ ad G A y := by
    intro y fy
    have : y ∈ C1 ∨ y ∈ C2 ∨ y ∈ C3 := by simpa using (h.mem y).2 (Or.inl (h.outA fy))
    rcases this with H | H | H
    · exact two y v w (X12 y H v hv fy fv) (X13 y H w hw fy fw) fun p hp a b c =>
        stuck y H v hv w hw fy fv fw p hp a b c
    · exact two y u w (X12.symm y H u hu fy fu) (X23 y H w hw fy fw) fun p hp a b c =>
        stuck u hu y H w hw fu fy fw p hp b a c
    · exact two y u v (X13.symm y H u hu fy fu) (X23.symm y H v hv fy fv) fun p hp a b c =>
        stuck u hu v hv y H fu fv fy p hp b c a
  have cr1 := X12 u hu v hv fu fv
  have cr2 := X13 u' hu' w hw fu0 fw
  by_cases H1 : ∃ p ∈ A, p ∉ J ∧ G.Adj u p ∧ G.Adj v p ∧ ∃ x ∈ A, x ∉ J ∧ G.Adj p x
  · obtain ⟨p, pA, pJ, a1, a2, x, xA, xJ, px⟩ := H1
    exact h.case3a hO hz hu hu' hv hw fu fu' fv fw wide (fun y hy b1 b2 _ b4 => stuck u hu v hv w hw fu fv fw y hy b1 b2 b4)
      cr2 pA pJ a1 a2 xA xJ px
  by_cases H2 : ∃ p ∈ A, p ∉ J ∧ G.Adj u' p ∧ G.Adj w p ∧ ∃ x ∈ A, x ∉ J ∧ G.Adj p x
  · obtain ⟨p, pA, pJ, a1, a2, x, xA, xJ, px⟩ := H2
    have h' : St G A z t [C1, C3, C2] d cf J := h.perm ((List.Perm.swap _ _ _).cons _)
    have f2 : 0 < sb cf u' u := by
      by_cases e : u = u'
      · subst e; exact fu'
      · rw [sb_ne _ e]; exact fu
    exact h'.case3a hO hz hu' hu hw hv fu0 f2 fw fv wide (fun y hy _ b2 b3 b4 => stuck u hu v hv w hw fu fv fw y hy b3 b4 b2)
      cr1 pA pJ a1 a2 xA xJ px
  push Not at H1 H2
  exact h.case3b hO hz hu hu' hv hw fu fu' fv fw wide (fun y hy b1 b2 _ b4 => stuck u hu v hv w hw fu fv fw y hy b1 b2 b4)
    cr1 cr2 (fun p a b c d x e f => H1 p a b c d x e f) (fun p a b c d x e f => H2 p a b c d x e f)

/-- Section 2 from the state after any number of merges. -/
theorem finish (hO : Ore G) (hz : z ∈ S) (hm : Odd #(S.erase z)) : ∀ (n : ℕ) (L : List (Finset V)) (d cf : V → ℕ)
    (J : Finset V), L.length ≤ n → St G (S.erase z) z t L d cf J → Goal G S z := by
  intro n
  induction n with
  | zero =>
    intro L d cf J hn h
    have : L = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    have := (h.mem z).2 (Or.inl (by simp))
    simp at this
  | succ n ih =>
    intro L d cf J hn h
    match L, h with
    | [], h =>
      have := (h.mem z).2 (Or.inl (by simp))
      simp at this
    | [C], h => exact h.case1 hz
    | [C1, C2], h => exact h.case2 hO hz hm
    | [C1, C2, C3], h =>
      by_cases stuck : ∀ u1 ∈ C1, ∀ u2 ∈ C2, ∀ u3 ∈ C3, 0 < cf u1 → 0 < cf u2 → 0 < cf u3 → ∀ p ∈ S.erase z,
          G.Adj u1 p → G.Adj u2 p → G.Adj u3 p → p ∈ J
      · by_cases h2 : 2 ≤ ∑ v ∈ C1, cf v
        · exact h.case3' hO hz stuck h2
        · have h' := h.perm (List.Perm.swap C2 C1 [C3])
          refine h'.case3' hO hz (fun u1 a u2 b u3 c f1 f2 f3 p hp e1 e2 e3 =>
            stuck u2 b u1 a u3 c f2 f1 f3 p hp e2 e1 e3) ?_
          have o1 := h.one C1 (by simp)
          have o2 := h.one C2 (by simp)
          have D : Disjoint C1 C2 := (List.pairwise_cons.1 h.disj).1 C2 (by simp)
          have : z ∈ C1 → z ∉ C2 := fun a b => (disjoint_left.1 D) a b
          by_cases k : z ∈ C1
          · simp only [this k, ite_false] at o2; omega
          · simp only [k, ite_false] at o1; omega
      · push Not at stuck
        obtain ⟨u1, a1, u2, a2, u3, a3, f1, f2, f3, p, hp, e1, e2, e3, hJ⟩ := stuck
        obtain ⟨d', cf', h'⟩ := h.merge a1 a2 a3 f1 f2 f3 hp hJ e1 e2 e3
        exact ih _ _ _ _ (by simp at hn ⊢; omega) h'
    | C1 :: C2 :: C3 :: C4 :: R, h =>
      obtain ⟨u1, a1, f1⟩ := h.mark (C := C1) (by simp)
      obtain ⟨u2, a2, f2⟩ := h.mark (C := C2) (by simp)
      obtain ⟨u3, a3, f3⟩ := h.mark (C := C3) (by simp)
      obtain ⟨u4, a4, f4⟩ := h.mark (C := C4) (by simp)
      simp only [List.length_cons] at hn
      obtain ⟨p, hp, hJ, H⟩ := h.pigeon a1 a2 a3 a4 f1 f2 f3 f4
      rcases H with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · obtain ⟨d', cf', h'⟩ := h.merge a1 a2 a3 f1 f2 f3 hp hJ e1 e2 e3
        exact ih _ _ _ _ (by simp only [List.length_cons]; omega) h'
      · have h0 : St G (S.erase z) z t (C1 :: C2 :: C4 :: C3 :: R) d cf J :=
          h.perm (((List.Perm.swap _ _ _).cons _).cons _)
        obtain ⟨d', cf', h'⟩ := h0.merge a1 a2 a4 f1 f2 f4 hp hJ e1 e2 e3
        exact ih _ _ _ _ (by simp only [List.length_cons]; omega) h'
      · have h0 : St G (S.erase z) z t (C1 :: C3 :: C4 :: C2 :: R) d cf J :=
          h.perm (List.Perm.cons _ ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)))
        obtain ⟨d', cf', h'⟩ := h0.merge a1 a3 a4 f1 f3 f4 hp hJ e1 e2 e3
        exact ih _ _ _ _ (by simp only [List.length_cons]; omega) h'
      · have h0 : St G (S.erase z) z t (C2 :: C3 :: C4 :: C1 :: R) d cf J :=
          h.perm ((List.Perm.swap _ _ _).trans (List.Perm.cons _ ((List.Perm.swap _ _ _).trans
            ((List.Perm.swap _ _ _).cons _))))
        obtain ⟨d', cf', h'⟩ := h0.merge a2 a3 a4 f2 f3 f4 hp hJ e1 e2 e3
        exact ih _ _ _ _ (by simp only [List.length_cons]; omega) h'

end St
end OreTree
