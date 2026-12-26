module

public import OreTree.Fill

/-!
# Joining the paths of a minimal cover

`St` is the state after some merges of three components: a list `L` of disjoint trees, the number `cf v` of free marks
at `v`, and the set `J` of merger vertices.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `|A(v)|`. -/
def ad (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) : ℕ := #{x ∈ A | G.Adj v x}

theorem sb_self (f : V → ℕ) (u : V) : sb f u u = f u - 1 := by simp [sb]
theorem sb_ne (f : V → ℕ) {u v : V} (h : v ≠ u) : sb f u v = f v := by simp [sb, h]
theorem sb_le (f : V → ℕ) (_u v : V) : sb f _u v ≤ f v := Nat.sub_le _ _

theorem sum_sb {f : V → ℕ} {u : V} (hu : 0 < f u) : ∑ v, sb f u v + 1 = ∑ v, f v := En.sum_sub hu

theorem sum_sb_on {f : V → ℕ} {u : V} {C : Finset V} (hC : u ∈ C) (hu : 0 < f u) :
    ∑ v ∈ C, sb f u v + 1 = ∑ v ∈ C, f v := by
  rw [← add_sum_erase _ _ hC, ← add_sum_erase _ f hC, sb_self]
  rw [sum_congr rfl fun v hv => sb_ne f (mem_erase.1 hv).1]; omega

theorem sum_sb_off {f : V → ℕ} {u : V} {C : Finset V} (hC : u ∉ C) : ∑ v ∈ C, sb f u v = ∑ v ∈ C, f v :=
  sum_congr rfl fun _ hv => sb_ne f fun e => hC (e ▸ hv)

/-- Every mark of `C` is alone at its vertex, and any two satisfy (2). -/
def Good (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (t : ℕ) (cf : V → ℕ) (C : Finset V) : Prop :=
  (∀ x ∈ C, cf x ≤ 1) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 0 < cf x → 0 < cf y → #A + t ≤ ad G A x + ad G A y

/-- The bound (2) between two components. -/
def Cr (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (t : ℕ) (cf : V → ℕ) (C C' : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C', 0 < cf x → 0 < cf y → #A + t ≤ ad G A x + ad G A y

structure St (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (z : V) (t : ℕ) (L : List (Finset V))
    (d cf : V → ℕ) (J : Finset V) : Prop where
  tree : ∀ C ∈ L, Tr G C d
  disj : L.Pairwise Disjoint
  mem : ∀ v, (∃ C ∈ L, v ∈ C) ↔ v ∉ A ∨ v ∈ J
  sub : J ⊆ A
  three : ∀ v ∈ J, d v = 3
  deg : ∀ v, v ∉ A → d v + cf v = tg z v
  off : ∀ v ∈ A, cf v = 0
  low : ∀ v, 0 < cf v → t ≤ ad G A v
  cross : L.Pairwise (Cr G A t cf)
  self : ∀ C ∈ L, ∑ v ∈ C, cf v ≤ 2 ∨ Good G A t cf C
  one : ∀ C ∈ L, 1 + (if z ∈ C then 0 else 1) ≤ ∑ v ∈ C, cf v
  tot : ∑ v, cf v + 3 * #J + 1 = 2 * t
  len : L.length + 2 * #J = t

theorem ad_le (A : Finset V) (v : V) : ad G A v ≤ #A := card_le_card (filter_subset _ _)

/-- (3): two marks with (2) have at least `t` common neighbours in `A`. -/
theorem common {A : Finset V} {t : ℕ} {u v : V} (h : #A + t ≤ ad G A u + ad G A v) :
    t ≤ #{x ∈ A | G.Adj u x ∧ G.Adj v x} := by
  have h1 := card_union_add_card_inter {x ∈ A | G.Adj u x} {x ∈ A | G.Adj v x}
  have h2 : #({x ∈ A | G.Adj u x} ∪ {x ∈ A | G.Adj v x}) ≤ #A :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h3 : {x ∈ A | G.Adj u x} ∩ {x ∈ A | G.Adj v x} = {x ∈ A | G.Adj u x ∧ G.Adj v x} := by
    ext x; simp only [mem_inter, mem_filter]; tauto
  rw [h3] at h1
  simp only [ad] at h
  omega

theorem Cr.symm {A : Finset V} {t : ℕ} {cf : V → ℕ} {C C' : Finset V} (h : Cr G A t cf C C') : Cr G A t cf C' C :=
  fun x hx y hy h1 h2 => by rw [add_comm (ad G A x)]; exact h y hy x hx h2 h1

theorem good_use {A : Finset V} {t : ℕ} {cf cf' : V → ℕ} {C : Finset V} {u : V}
    (h : ∑ v ∈ C, cf v ≤ 2 ∨ Good G A t cf C) (hu : u ∈ C) (h0 : 0 < cf u) (e : ∀ x ∈ C, cf' x = sb cf u x) :
    Good G A t cf' C := by
  rcases h with h | h
  · have h1 := sum_sb_on hu h0
    have h2 : ∑ v ∈ C, cf' v ≤ 1 := by
      rw [show ∑ v ∈ C, cf' v = ∑ v ∈ C, sb cf u v from sum_congr rfl e]; omega
    refine ⟨fun x hx => (single_le_sum (fun _ _ => Nat.zero_le _) hx).trans h2, fun x hx y hy hxy a b => ?_⟩
    have h3 := add_sum_erase _ cf' hx
    have h4 : cf' y ≤ ∑ v ∈ C.erase x, cf' v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hxy.symm, hy⟩)
    omega
  · refine ⟨fun x hx => ?_, fun x hx y hy hxy a b => h.2 x hx y hy hxy ?_ ?_⟩
    · rw [e x hx]; exact (sb_le _ _ _).trans (h.1 x hx)
    · rw [e x hx] at a; exact a.trans_le (sb_le _ _ _)
    · rw [e y hy] at b; exact b.trans_le (sb_le _ _ _)

namespace St
variable {A J : Finset V} {z : V} {t : ℕ} {L R : List (Finset V)} {d cf : V → ℕ} {C C1 C2 C3 C4 : Finset V}

theorem perm {L' : List (Finset V)} (h : St G A z t L d cf J) (e : L.Perm L') : St G A z t L' d cf J :=
  ⟨fun C hC => h.tree C (e.mem_iff.2 hC), (e.pairwise_iff fun h => h.symm).1 h.disj,
    fun v => by rw [← h.mem v]; simp only [e.mem_iff], h.sub, h.three, h.deg, h.off, h.low,
    (e.pairwise_iff fun h => h.symm).1 h.cross, fun C hC => h.self C (e.mem_iff.2 hC),
    fun C hC => h.one C (e.mem_iff.2 hC), h.tot, by rw [← e.length_eq]; exact h.len⟩

theorem mark (h : St G A z t L d cf J) (hC : C ∈ L) : ∃ u ∈ C, 0 < cf u := by
  by_contra hn
  push Not at hn
  have : ∑ v ∈ C, cf v = 0 := sum_eq_zero fun v hv => by have := hn v hv; omega
  have := h.one C hC
  omega

theorem notMem (h : St G A z t L d cf J) (hC : C ∈ L) {p : V} (hp : p ∈ A) (hpJ : p ∉ J) : p ∉ C := fun e =>
  ((h.mem p).1 ⟨C, hC, e⟩).elim (fun h => h hp) hpJ

theorem outA (h : St G A z t L d cf J) {u : V} (hu : 0 < cf u) : u ∉ A := fun e => by have := h.off u e; omega

/-- Merge three components at a common unused neighbour. -/
theorem merge (h : St G A z t (C1 :: C2 :: C3 :: R) d cf J) {u1 u2 u3 p : V} (h1 : u1 ∈ C1) (h2 : u2 ∈ C2)
    (h3 : u3 ∈ C3) (f1 : 0 < cf u1) (f2 : 0 < cf u2) (f3 : 0 < cf u3) (hp : p ∈ A) (hpJ : p ∉ J)
    (a1 : G.Adj u1 p) (a2 : G.Adj u2 p) (a3 : G.Adj u3 p) :
    ∃ d' cf', St G A z t (insert p (C1 ∪ C2 ∪ C3) :: R) d' cf' (insert p J) := by
  have hC1 : C1 ∈ C1 :: C2 :: C3 :: R := by simp
  have hC2 : C2 ∈ C1 :: C2 :: C3 :: R := by simp
  have hC3 : C3 ∈ C1 :: C2 :: C3 :: R := by simp
  have hR : ∀ C ∈ R, C ∈ C1 :: C2 :: C3 :: R := fun C hC => by simp [hC]
  have D := h.disj
  have X := h.cross
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at D X
  obtain ⟨⟨D12, D13, D1⟩, ⟨D23, D2⟩, D3, DR⟩ := D
  obtain ⟨⟨X12, X13, X1⟩, ⟨X23, X2⟩, X3, XR⟩ := X
  have ne : ∀ {A B : Finset V}, Disjoint A B → ∀ {x y : V}, x ∈ A → y ∈ B → x ≠ y := by
    intro _ _ hd x y hx hy e; exact (disjoint_left.1 hd) hx (e ▸ hy)
  have u12 := ne D12 h1 h2
  have u13 := ne D13 h1 h3
  have u23 := ne D23 h2 h3
  have p1 := h.notMem hC1 hp hpJ
  have p2 := h.notMem hC2 hp hpJ
  have p3 := h.notMem hC3 hp hpJ
  have pu1 : u1 ≠ p := fun e => p1 (e ▸ h1)
  have pu2 : u2 ≠ p := fun e => p2 (e ▸ h2)
  have pu3 : u3 ≠ p := fun e => p3 (e ▸ h3)
  set cf' := sb (sb (sb cf u1) u2) u3 with hcf
  have cle : ∀ v, cf' v ≤ cf v := fun v => (sb_le _ _ _).trans ((sb_le _ _ _).trans (sb_le _ _ _))
  have cne : ∀ v, v ≠ u1 → v ≠ u2 → v ≠ u3 → cf' v = cf v := fun v a b c => by rw [hcf, sb_ne _ c, sb_ne _ b, sb_ne _ a]
  have c1 : ∀ v ∈ C1, cf' v = sb cf u1 v := fun v hv => by
    rw [hcf, sb_ne _ (ne D13 hv h3), sb_ne _ (ne D12 hv h2)]
  have c2 : ∀ v ∈ C2, cf' v = sb cf u2 v := fun v hv => by
    rw [hcf, sb_ne _ (ne D23 hv h3)]; simp only [sb, (ne D12 h1 hv).symm, ite_false, Nat.sub_zero]
  have c3 : ∀ v ∈ C3, cf' v = sb cf u3 v := fun v hv => by
    rw [hcf]; simp only [sb, (ne D13 h1 hv).symm, (ne D23 h2 hv).symm, ite_false, Nat.sub_zero]
  have g1 := good_use (h.self C1 hC1) h1 f1 c1
  have g2 := good_use (h.self C2 hC2) h2 f2 c2
  have g3 := good_use (h.self C3 hC3) h3 f3 c3
  have s1 := sum_sb_on h1 f1
  have s2 := sum_sb_on h2 f2
  have s3 := sum_sb_on h3 f3
  have cp : cf' p = 0 := by have := cle p; have := h.off p hp; omega
  have t1 := (h.tree C1 hC1).conn (h.tree C2 hC2) D12 h1 h2 p1 p2 a1 a2
  have t2 := t1.join (W := C3) (u := p) (w := u3) ((h.tree C3 hC3).congr fun x hx => by
    simp [show x ≠ p from fun e => p3 (e ▸ hx), (ne D13 h1 hx).symm, (ne D23 h2 hx).symm])
    (by rw [disjoint_insert_left, disjoint_union_left]; exact ⟨p3, D13, D23⟩) (mem_insert_self _ _) h3 a3
  rw [insert_union] at t2
  refine ⟨fun x => (if x = p then 2 else d x + if x = u1 ∨ x = u2 then 1 else 0) + if x = p ∨ x = u3 then 1 else 0,
    cf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · exact t2
    · refine (h.tree C (hR C hC)).congr fun x hx => ?_
      simp [show x ≠ p from fun e => h.notMem (hR C hC) hp hpJ (e ▸ hx), (ne (D1 C hC) h1 hx).symm,
        (ne (D2 C hC) h2 hx).symm, (ne (D3 C hC) h3 hx).symm]
  · refine List.pairwise_cons.2 ⟨fun C hC => ?_, DR⟩
    rw [disjoint_insert_left, disjoint_union_left, disjoint_union_left]
    exact ⟨h.notMem (hR C hC) hp hpJ, ⟨D1 C hC, D2 C hC⟩, D3 C hC⟩
  · intro v
    have := h.mem v
    simp only [List.mem_cons, exists_eq_or_imp, mem_insert, mem_union] at this ⊢
    by_cases e : v = p
    · simp [e]
    · simp only [e, false_or]; rw [← this]; simp only [or_assoc]
  · exact insert_subset hp h.sub
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · simp
    · have vA := h.sub hv
      have e1 : v ≠ u1 := fun e => h.outA f1 (e ▸ vA)
      have e2 : v ≠ u2 := fun e => h.outA f2 (e ▸ vA)
      have e3 : v ≠ u3 := fun e => h.outA f3 (e ▸ vA)
      simp [show v ≠ p from fun e => hpJ (e ▸ hv), e1, e2, e3, h.three v hv]
  · intro v hv
    have e0 : v ≠ p := fun e => hv (e ▸ hp)
    have := h.deg v hv
    by_cases e1 : v = u1
    · subst e1; rw [c1 v h1, sb_self]; simp only [e0, u13, ite_false, true_or, ite_true, or_self]; omega
    by_cases e2 : v = u2
    · subst e2; rw [c2 v h2, sb_self]; simp only [e0, u23, ite_false, or_true, ite_true, or_self]; omega
    by_cases e3 : v = u3
    · subst e3; rw [c3 v h3, sb_self]; simp only [e0, e1, e2, ite_false, or_true, ite_true, or_self]; omega
    rw [cne v e1 e2 e3]; simpa [e0, e1, e2, e3] using this
  · intro v hv; have := cle v; have := h.off v hv; omega
  · intro v hv; exact h.low v (hv.trans_le (cle v))
  · refine List.pairwise_cons.2 ⟨fun C hC x hx y hy a b => ?_, XR.imp fun H x hx y hy a b =>
      H x hx y hy (a.trans_le (cle x)) (b.trans_le (cle y))⟩
    have a' := a.trans_le (cle x)
    have b' := b.trans_le (cle y)
    simp only [mem_insert, mem_union] at hx
    rcases hx with rfl | (hx | hx) | hx
    · omega
    · exact X1 C hC x hx y hy a' b'
    · exact X2 C hC x hx y hy a' b'
    · exact X3 C hC x hx y hy a' b'
  · intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · right
      constructor
      · intro x hx
        simp only [mem_insert, mem_union] at hx
        rcases hx with rfl | (hx | hx) | hx
        · omega
        · exact g1.1 x hx
        · exact g2.1 x hx
        · exact g3.1 x hx
      · intro x hx y hy hxy a b
        have a' := a.trans_le (cle x)
        have b' := b.trans_le (cle y)
        simp only [mem_insert, mem_union] at hx hy
        rcases hx with rfl | (hx | hx) | hx
        · omega
        all_goals rcases hy with rfl | (hy | hy) | hy
        all_goals first
          | omega
          | exact g1.2 x hx y hy hxy a b
          | exact g2.2 x hx y hy hxy a b
          | exact g3.2 x hx y hy hxy a b
          | exact X12 x hx y hy a' b'
          | exact X13 x hx y hy a' b'
          | exact X23 x hx y hy a' b'
          | exact X12.symm x hx y hy a' b'
          | exact X13.symm x hx y hy a' b'
          | exact X23.symm x hx y hy a' b'
    · have e : ∑ v ∈ C, cf' v = ∑ v ∈ C, cf v := sum_congr rfl fun v hv =>
        cne v (ne (D1 C hC) h1 hv).symm (ne (D2 C hC) h2 hv).symm (ne (D3 C hC) h3 hv).symm
      rcases h.self C (hR C hC) with H | H
      · left; rw [e]; exact H
      · right; exact ⟨fun x hx => (cle x).trans (H.1 x hx), fun x hx y hy hxy a b =>
          H.2 x hx y hy hxy (a.trans_le (cle x)) (b.trans_le (cle y))⟩
  · intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · rw [sum_insert (by simp [p1, p2, p3]), sum_union (by rw [disjoint_union_left]; exact ⟨D13, D23⟩), sum_union D12,
        show ∑ v ∈ C1, cf' v = ∑ v ∈ C1, sb cf u1 v from sum_congr rfl c1,
        show ∑ v ∈ C2, cf' v = ∑ v ∈ C2, sb cf u2 v from sum_congr rfl c2,
        show ∑ v ∈ C3, cf' v = ∑ v ∈ C3, sb cf u3 v from sum_congr rfl c3]
      have o1 := h.one C1 hC1
      have o2 := h.one C2 hC2
      have o3 := h.one C3 hC3
      have z12 : z ∈ C1 → z ∉ C2 := fun a b => ne D12 a b rfl
      have z13 : z ∈ C1 → z ∉ C3 := fun a b => ne D13 a b rfl
      have z23 : z ∈ C2 → z ∉ C3 := fun a b => ne D23 a b rfl
      by_cases k1 : z ∈ C1
      · simp only [k1, z12 k1, z13 k1, ite_true, ite_false] at o1 o2 o3; split_ifs <;> omega
      by_cases k2 : z ∈ C2
      · simp only [k1, k2, z23 k2, ite_true, ite_false] at o1 o2 o3; split_ifs <;> omega
      simp only [k1, k2, ite_false] at o1 o2; split_ifs at o3 ⊢ <;> omega
    · have e : ∑ v ∈ C, cf' v = ∑ v ∈ C, cf v := sum_congr rfl fun v hv =>
        cne v (ne (D1 C hC) h1 hv).symm (ne (D2 C hC) h2 hv).symm (ne (D3 C hC) h3 hv).symm
      rw [e]; exact h.one C (hR C hC)
  · have e1 := sum_sb f1
    have e2 : ∑ v, sb (sb cf u1) u2 v + 1 = ∑ v, sb cf u1 v := sum_sb (by rw [sb_ne _ u12.symm]; exact f2)
    have e3 : ∑ v, cf' v + 1 = ∑ v, sb (sb cf u1) u2 v :=
      sum_sb (by rw [sb_ne _ u23.symm, sb_ne _ u13.symm]; exact f3)
    have := h.tot
    rw [card_insert_of_notMem hpJ]; omega
  · have := h.len
    rw [card_insert_of_notMem hpJ]; simp only [List.length_cons] at this ⊢; omega

/-- With four components a merge is possible. -/
theorem pigeon (h : St G A z t (C1 :: C2 :: C3 :: C4 :: R) d cf J) {u1 u2 u3 u4 : V} (h1 : u1 ∈ C1) (h2 : u2 ∈ C2)
    (h3 : u3 ∈ C3) (h4 : u4 ∈ C4) (f1 : 0 < cf u1) (f2 : 0 < cf u2) (f3 : 0 < cf u3) (f4 : 0 < cf u4) :
    ∃ p ∈ A, p ∉ J ∧ ((G.Adj u1 p ∧ G.Adj u2 p ∧ G.Adj u3 p) ∨ (G.Adj u1 p ∧ G.Adj u2 p ∧ G.Adj u4 p) ∨
      (G.Adj u1 p ∧ G.Adj u3 p ∧ G.Adj u4 p) ∨ (G.Adj u2 p ∧ G.Adj u3 p ∧ G.Adj u4 p)) := by
  by_contra hn
  push Not at hn
  have X := h.cross
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at X
  have k1 := X.1.1 u1 h1 u2 h2 f1 f2
  have k2 := X.2.2.1.1 u3 h3 u4 h4 f3 f4
  have key : ad G A u1 + ad G A u2 + ad G A u3 + ad G A u4 ≤ ∑ p ∈ A, (2 + if p ∈ J then 2 else 0) := by
    simp only [ad, card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    by_cases hJ : p ∈ J
    · simp only [hJ, ite_true]; split_ifs <;> omega
    · obtain ⟨n1, n2, n3, n4⟩ := hn p hp hJ
      simp only [hJ, ite_false]
      by_cases a1 : G.Adj u1 p <;> by_cases a2 : G.Adj u2 p <;> by_cases a3 : G.Adj u3 p <;>
        by_cases a4 : G.Adj u4 p <;> simp_all
  have e : ∑ p ∈ A, (2 + if p ∈ J then 2 else 0) = 2 * #A + 2 * #J := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul,
      filter_mem_eq_inter, inter_eq_right.2 h.sub]; ring
  have := h.len
  simp only [List.length_cons] at this
  omega

end St
end OreTree
