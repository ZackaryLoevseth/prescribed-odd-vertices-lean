module

public import OreTree.Finish

/-!
# Path covers

A path is a list of distinct vertices with consecutive ones adjacent. `Cov G X z P` says that the paths in the list `P`
partition `X`, and that `z` is an end of its path.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V]

/-- Two properties that together hold often on a list hold at two consecutive places. -/
theorem exists_split (P Q : V → Prop) [DecidablePred P] [DecidablePred Q] : ∀ (l : List V) (hl : l ≠ []),
    l.length + (if P (l.getLast hl) then 1 else 0) + (if Q (l.head hl) then 1 else 0) ≤
      l.countP (fun x => P x) + l.countP (fun x => Q x) → ∃ l1 a b l2, l = l1 ++ a :: b :: l2 ∧ P a ∧ Q b
  | [], hl => absurd rfl hl
  | [x], _ => by
    intro h
    by_cases a : P x <;> by_cases b : Q x <;> simp [a, b] at h
  | x :: y :: t, hl => by
    intro h
    by_cases e : P x ∧ Q y
    · exact ⟨[], x, y, t, rfl, e.1, e.2⟩
    · have c1 : ∀ (R : V → Prop) [DecidablePred R], (x :: y :: t).countP (fun x => R x) =
          (y :: t).countP (fun x => R x) + if R x then 1 else 0 := by
        intro R _; by_cases a : R x <;> simp [a, List.countP_cons]
      have : ∃ l1 a b l2, y :: t = l1 ++ a :: b :: l2 ∧ P a ∧ Q b := by
        refine exists_split P Q (y :: t) (by simp) ?_
        rw [c1 P, c1 Q] at h
        have e1 : (if P ((x :: y :: t).getLast hl) then 1 else 0) =
            if P ((y :: t).getLast (by simp)) then 1 else 0 := if_congr (by rw [List.getLast_cons_cons]) rfl rfl
        have e2 : (if Q ((x :: y :: t).head hl) then 1 else 0) = if Q x then 1 else 0 := if_congr Iff.rfl rfl rfl
        have e3 : (if Q ((y :: t).head (by simp)) then 1 else 0) = if Q y then 1 else 0 := if_congr Iff.rfl rfl rfl
        have e4 : (x :: y :: t).length = (y :: t).length + 1 := rfl
        rw [e1, e2, e4] at h
        rw [e3]
        have : (if P x then 1 else 0) + (if Q y then 1 else 0) ≤ 1 := by
          by_cases a : P x <;> by_cases b : Q y <;> simp [a, b]
          exact e ⟨a, b⟩
        omega
      obtain ⟨l1, a, b, l2, e, h1, h2⟩ := this
      exact ⟨x :: l1, a, b, l2, by rw [e]; rfl, h1, h2⟩

variable {G : SimpleGraph V} {X : Finset V} {z : V}

/-- `z` can only be an end of the path. -/
def EndZ (z : V) (p : List V) : Prop := z ∈ p → p.head? = some z ∨ p.getLast? = some z

/-- A partition of `X` into paths with `z` at an end. -/
structure Cov (G : SimpleGraph V) (X : Finset V) (z : V) (P : List (List V)) : Prop where
  ne : ∀ p ∈ P, p ≠ []
  chain : ∀ p ∈ P, p.IsChain G.Adj
  ends : ∀ p ∈ P, EndZ z p
  nodup : P.flatten.Nodup
  mem : ∀ v, v ∈ P.flatten ↔ v ∈ X

theorem chain_reverse {p : List V} (h : p.IsChain G.Adj) : p.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp fun a b hab => hab.symm

theorem EndZ.reverse {p : List V} (h : EndZ z p) : EndZ z p.reverse := by
  intro hz
  rw [List.head?_reverse, List.getLast?_reverse]
  exact (h (List.mem_reverse.1 hz)).symm

theorem Cov.perm {P Q : List (List V)} (h : Cov G X z P) (e : P.Perm Q) : Cov G X z Q :=
  ⟨fun p hp => h.ne p (e.mem_iff.2 hp), fun p hp => h.chain p (e.mem_iff.2 hp),
    fun p hp => h.ends p (e.mem_iff.2 hp), (e.flatten.nodup_iff).1 h.nodup,
    fun v => (e.flatten.mem_iff).symm.trans (h.mem v)⟩

/-- Exchange the first paths of a cover for others with the same vertices. -/
theorem Cov.swap {P Q R : List (List V)} (h : Cov G X z (P ++ R)) (e : P.flatten.Perm Q.flatten)
    (h1 : ∀ p ∈ Q, p ≠ []) (h2 : ∀ p ∈ Q, p.IsChain G.Adj) (h3 : ∀ p ∈ Q, EndZ z p) : Cov G X z (Q ++ R) := by
  have e' : (P ++ R).flatten.Perm (Q ++ R).flatten := by
    rw [List.flatten_append, List.flatten_append]; exact e.append_right _
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, e'.nodup_iff.1 h.nodup, fun v =>
    e'.mem_iff.symm.trans (h.mem v)⟩
  · exact (List.mem_append.1 hp).elim (h1 p) fun hp => h.ne p (List.mem_append_right _ hp)
  · exact (List.mem_append.1 hp).elim (h2 p) fun hp => h.chain p (List.mem_append_right _ hp)
  · exact (List.mem_append.1 hp).elim (h3 p) fun hp => h.ends p (List.mem_append_right _ hp)

theorem Cov.rev {p : List V} {R : List (List V)} (h : Cov G X z (p :: R)) : Cov G X z (p.reverse :: R) := by
  refine Cov.swap (P := [p]) (Q := [p.reverse]) h (by simp) ?_ ?_ ?_
  · simpa using h.ne p (by simp)
  · simpa using chain_reverse (h.chain p (by simp))
  · simpa using (h.ends p (by simp)).reverse

theorem Cov.count_z {P : List (List V)} (h : Cov G X z P) : P.flatten.count z ≤ 1 :=
  List.nodup_iff_count_le_one.1 h.nodup z

theorem chain_append {p q : List V} (hp : p.IsChain G.Adj) (hq : q.IsChain G.Adj)
    (h : ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, G.Adj x y) : (p ++ q).IsChain G.Adj :=
  List.isChain_append.2 ⟨hp, hq, h⟩

/-- Two paths can be joined at ends other than `z`. This contradicts minimality. -/
theorem Cov.link {p q : List V} {R : List (List V)} (h : Cov G X z (p :: q :: R))
    (hpz : z ∈ p → p.head? = some z) (hqz : z ∈ q → q.getLast? = some z)
    (a : ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, G.Adj x y) : Cov G X z ((p ++ q) :: R) := by
  have np := h.ne p (by simp)
  have nq := h.ne q (by simp)
  refine Cov.swap (P := [p, q]) (Q := [p ++ q]) h (by simp) ?_ ?_ ?_
  · simpa using fun h => absurd h np
  · simpa using chain_append (h.chain p (by simp)) (h.chain q (by simp)) a
  · intro s hs hz
    rw [List.mem_singleton] at hs; subst hs
    rcases List.mem_append.1 hz with hz | hz
    · left; rw [List.head?_append, hpz hz]; rfl
    · right; rw [List.getLast?_append, hqz hz]; rfl

variable [DecidableRel G.Adj]

/-- The number of neighbours of `u` on a path. -/
def cn (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (p : List V) : ℕ := p.countP (fun x => G.Adj u x)

theorem cn_reverse (u : V) (p : List V) : cn G u p.reverse = cn G u p := List.countP_reverse

/-- The count behind (2) for the path of `u`. -/
theorem own {p q : List V} {u v : V} {R : List (List V)} (h : Cov G X z ((u :: p) :: (v :: q) :: R))
    (hmin : ∀ P, Cov G X z P → R.length + 2 ≤ P.length) (hp : z ∈ u :: p → (u :: p).getLast? = some z)
    (hq : z ∈ v :: q → (v :: q).getLast? = some z) :
    cn G u (u :: p) + cn G v (u :: p) + 1 ≤ (u :: p).length + (u :: p).count z := by
  have hq' : z ∈ (v :: q).reverse → (v :: q).reverse.head? = some z := fun hz => by
    rw [List.head?_reverse]; exact hq (List.mem_reverse.1 hz)
  have hc : Cov G X z ((v :: q).reverse :: (u :: p) :: R) := (h.perm (List.Perm.swap _ _ _)).rev
  by_contra hn
  have hl : (u :: p) ≠ [] := by simp
  have key : ∃ l1 a b l2, u :: p = l1 ++ a :: b :: l2 ∧ G.Adj v a ∧ G.Adj u b := by
    refine exists_split (G.Adj v) (G.Adj u) (u :: p) hl ?_
    have h1 : (if G.Adj v ((u :: p).getLast hl) then 1 else 0) ≤ (u :: p).count z := by
      split_ifs with a
      · rw [Nat.succ_le_iff, List.count_pos_iff]
        by_contra hz
        have := hmin _ (h.link (fun e => absurd e hz) hq (by
            intro x hx y hy
            rw [List.getLast?_eq_getLast_of_ne_nil hl] at hx
            simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
            rw [← hx, ← hy]; exact a.symm))
        simp at this
      · exact Nat.zero_le _
    simp only [List.head_cons, G.irrefl, ite_false]
    simp only [cn] at hn
    omega
  obtain ⟨l1, a, b, l2, e, h1, h2⟩ := key
  have ch := h.chain (u :: p) (by simp)
  rw [e] at ch
  have ch1 : (l1 ++ [a]).IsChain G.Adj := by
    have : l1 ++ a :: b :: l2 = (l1 ++ [a]) ++ b :: l2 := by simp
    rw [this] at ch; exact (List.isChain_append.1 ch).1
  have ch2 : (b :: l2).IsChain G.Adj := by
    have : l1 ++ a :: b :: l2 = (l1 ++ [a]) ++ b :: l2 := by simp
    rw [this] at ch; exact (List.isChain_append.1 ch).2.1
  have hd : (l1 ++ [a]).head? = some u := by
    have := congrArg List.head? e
    cases l1 <;> simp at this ⊢ <;> exact this.symm
  have la : (u :: p).getLast? = (b :: l2).getLast? := by
    have : l1 ++ a :: b :: l2 = (l1 ++ [a]) ++ b :: l2 := by simp
    rw [e, this, List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil (l := b :: l2) (by simp)]; rfl
  have h3 : Cov G X z (((l1 ++ [a]).reverse ++ b :: l2) :: (v :: q).reverse :: R) := by
    refine Cov.swap (P := [u :: p]) (Q := [(l1 ++ [a]).reverse ++ b :: l2]) (hc.perm (List.Perm.swap _ _ _)) ?_ ?_ ?_ ?_
    · rw [e]
      have : l1 ++ a :: b :: l2 = (l1 ++ [a]) ++ b :: l2 := by simp
      rw [this]; simpa using ((List.reverse_perm (l1 ++ [a])).symm.append_right (b :: l2))
    · simp
    · intro s hs; rw [List.mem_singleton] at hs; subst hs
      refine chain_append (chain_reverse ch1) ch2 ?_
      rw [List.getLast?_reverse, hd]; simpa using h2
    · intro s hs hz; rw [List.mem_singleton] at hs; subst hs
      right
      have : z ∈ u :: p := by rw [e]; simp at hz ⊢; tauto
      rw [List.getLast?_append, ← la, hp this]; rfl
  have h4 := (h3.perm (List.Perm.swap _ _ _)).link hq' (fun hz => by
      have : z ∈ u :: p := by rw [e]; simp at hz ⊢; tauto
      rw [List.getLast?_append, ← la, hp this]; rfl) (by
      rw [List.getLast?_reverse]; simpa using h1)
  have := hmin _ h4
  simp at this

/-- The count behind (2) for a third path. -/
theorem third {p q b : List V} {u v : V} {R : List (List V)} (h : Cov G X z ((u :: p) :: (v :: q) :: b :: R))
    (hmin : ∀ P, Cov G X z P → R.length + 3 ≤ P.length) (hp : z ∈ u :: p → (u :: p).getLast? = some z)
    (hq : z ∈ v :: q → (v :: q).getLast? = some z) :
    cn G u b + cn G v b + 1 ≤ b.length + b.count z := by
  -- first with `z` at the head of `b`
  have main : ∀ b, Cov G X z ((u :: p) :: (v :: q) :: b :: R) → (z ∈ b → b.head? = some z) →
      cn G u b + cn G v b + 1 ≤ b.length + b.count z := by
    intro b h hb
    have hq' : z ∈ (v :: q).reverse → (v :: q).reverse.head? = some z := fun hz => by
      rw [List.head?_reverse]; exact hq (List.mem_reverse.1 hz)
    by_contra hn
    have hl : b ≠ [] := h.ne b (by simp)
    have key : ∃ l1 x y l2, b = l1 ++ x :: y :: l2 ∧ G.Adj u x ∧ G.Adj v y := by
      refine exists_split (G.Adj u) (G.Adj v) b hl ?_
      have h1 : ¬ G.Adj u (b.getLast hl) := fun a => by
        have := hmin _ ((h.perm (List.Perm.trans ((List.Perm.swap b (v :: q) R).cons _) (List.Perm.swap b (u :: p) _))).link
          hb hp (by
            intro x hx y hy
            rw [List.getLast?_eq_getLast_of_ne_nil hl] at hx
            simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
            rw [← hx, ← hy]; exact a.symm))
        simp at this
      have h2 : (if G.Adj v (b.head hl) then 1 else 0) ≤ b.count z := by
        split_ifs with a
        · rw [Nat.succ_le_iff, List.count_pos_iff]
          by_contra hz
          have h5 : Cov G X z ((v :: q) :: b :: (u :: p) :: R) :=
            h.perm (List.Perm.trans (List.Perm.swap _ _ _) ((List.Perm.swap _ _ _).cons _))
          have := hmin _ (h5.rev.link hq' (fun e => absurd e hz) (by
            intro x hx y hy
            rw [List.getLast?_reverse] at hx
            rw [List.head?_eq_some_head hl] at hy
            simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
            rw [← hx, ← hy]; exact a))
          simp at this
        · exact Nat.zero_le _
      simp only [h1, ite_false]
      simp only [cn] at hn
      omega
    obtain ⟨l1, x, y, l2, e, h1, h2⟩ := key
    have e' : b = (l1 ++ [x]) ++ y :: l2 := by rw [e]; simp
    have ch := h.chain b (by simp)
    rw [e'] at ch
    obtain ⟨ch1, ch2, -⟩ := List.isChain_append.1 ch
    have hd : (l1 ++ [x]).head? = b.head? := by rw [e]; cases l1 <;> simp
    have nd : b.Nodup := by
      have := h.nodup; simp only [List.flatten_cons, List.nodup_append] at this; exact this.2.1.2.1.1
    have h3 : Cov G X z (((l1 ++ [x]) ++ (u :: p)) :: ((v :: q).reverse ++ y :: l2) :: R) := by
      refine Cov.swap (P := [u :: p, v :: q, b]) (Q := [(l1 ++ [x]) ++ (u :: p), (v :: q).reverse ++ y :: l2]) h ?_ ?_ ?_ ?_
      · rw [List.perm_iff_count]; intro c
        rw [e']
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append, List.count_reverse]
        omega
      · simp
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · refine chain_append ch1 (h.chain _ (by simp)) ?_
          simpa using h1.symm
        · refine chain_append (chain_reverse (h.chain (v :: q) (by simp))) ch2 ?_
          rw [List.getLast?_reverse]; simpa using h2
      · intro s hs hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · rcases List.mem_append.1 hz with hz | hz
          · left; rw [List.head?_append, hd, hb (by rw [e']; exact List.mem_append_left _ hz)]; rfl
          · right; rw [List.getLast?_append, hp hz]; rfl
        · rcases List.mem_append.1 hz with hz | hz
          · left; rw [List.head?_append, hq' hz]; rfl
          · exfalso
            have h5 := hb (by rw [e']; exact List.mem_append_right _ hz)
            rw [← hd] at h5
            have h6 : z ∈ l1 ++ [x] := List.mem_of_mem_head? h5
            rw [e'] at nd
            exact (List.nodup_append.1 nd).2.2 z h6 z hz rfl
    have := hmin _ h3
    simp at this
  by_cases hb : z ∈ b → b.head? = some z
  · exact main b h hb
  · push Not at hb
    have h1 := (h.ends b (by simp) hb.1).resolve_left hb.2
    have h2 : Cov G X z ((u :: p) :: (v :: q) :: b.reverse :: R) := by
      have : List.Perm ((u :: p) :: (v :: q) :: b :: R) (b :: (u :: p) :: (v :: q) :: R) :=
        List.Perm.trans ((List.Perm.swap _ _ _).cons _) (List.Perm.swap _ _ _)
      have this' : List.Perm ((u :: p) :: (v :: q) :: b.reverse :: R) (b.reverse :: (u :: p) :: (v :: q) :: R) :=
        List.Perm.trans ((List.Perm.swap _ _ _).cons _) (List.Perm.swap _ _ _)
      exact (h.perm this).rev.perm this'.symm
    have := main b.reverse h2 (fun _ => by rw [List.head?_reverse]; exact h1)
    simpa [cn_reverse] using this

/-- The free-end bound: the total count over a minimal cover. -/
theorem free_ends {p q : List V} {u v : V} {R : List (List V)} (h : Cov G X z ((u :: p) :: (v :: q) :: R))
    (hmin : ∀ P, Cov G X z P → R.length + 2 ≤ P.length) (hp : z ∈ u :: p → (u :: p).getLast? = some z)
    (hq : z ∈ v :: q → (v :: q).getLast? = some z) :
    ¬ G.Adj u v ∧ #{x ∈ X | G.Adj u x} + #{x ∈ X | G.Adj v x} + (R.length + 2) ≤ #X + 1 := by
  constructor
  · intro a
    have := hmin _ (h.rev.link (fun hz => by rw [List.head?_reverse]; exact hp (List.mem_reverse.1 hz)) hq (by
      rw [List.getLast?_reverse]; simpa using a))
    simp at this
  have o1 := own h hmin hp hq
  have o2 := own (h.perm (List.Perm.swap _ _ _)) hmin hq hp
  have o3 : ∀ b ∈ R, cn G u b + cn G v b + 1 ≤ b.length + b.count z := by
    intro b hb
    obtain ⟨R1, R2, rfl⟩ := List.append_of_mem hb
    have e : (R1 ++ b :: R2).Perm (b :: (R1 ++ R2)) := List.perm_middle
    refine third (R := R1 ++ R2) (h.perm ((e.cons _).cons _)) (fun P hP => ?_) hp hq
    have := hmin P hP
    simp at this ⊢; omega
  have sum : ∀ R : List (List V), (∀ b ∈ R, cn G u b + cn G v b + 1 ≤ b.length + b.count z) →
      cn G u R.flatten + cn G v R.flatten + R.length ≤ R.flatten.length + R.flatten.count z := by
    intro R
    induction R with
    | nil => intro _; simp [cn]
    | cons b R ih =>
      intro hR
      have h1 := hR b (by simp)
      have h2 := ih fun b hb => hR b (by simp [hb])
      simp only [cn, List.flatten_cons, List.countP_append, List.length_append, List.count_append,
        List.length_cons] at *
      omega
  have tot := sum ((u :: p) :: (v :: q) :: R) (by
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact o1
    · rw [add_comm (cn G u _)]; exact o2
    · exact o3 b hb)
  have cz := h.count_z
  have eX : ((u :: p) :: (v :: q) :: R).flatten.toFinset = X := by ext w; rw [List.mem_toFinset, h.mem]
  have cX : ((u :: p) :: (v :: q) :: R).flatten.length = #X := by
    rw [← eX, List.toFinset_card_of_nodup h.nodup]
  have cc : ∀ w, cn G w ((u :: p) :: (v :: q) :: R).flatten = #{x ∈ X | G.Adj w x} := by
    intro w
    rw [cn, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.nodup.filter _), List.toFinset_filter, eX]
    simp
  rw [cc, cc, cX] at tot
  simp only [List.length_cons] at tot
  omega

end OreTree
