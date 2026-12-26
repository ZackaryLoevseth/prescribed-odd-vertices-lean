module

public import OreTree.Three

/-!
# The starting position, two or more paths

A minimal path cover gives the first state `St` with `J = ∅`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V]

/-- The number of ends of `p` at `v`. -/
def en (p : List V) (v : V) : ℕ := (if p.head? = some v then 1 else 0) + if p.getLast? = some v then 1 else 0

theorem en_le (p : List V) (v : V) : en p v ≤ 2 := by unfold en; split_ifs <;> omega

theorem en_off {p : List V} {v : V} (h : v ∉ p) : en p v = 0 := by
  have h1 : p.head? ≠ some v := fun e => h (List.mem_of_mem_head? e)
  have h2 : p.getLast? ≠ some v := fun e => h (List.mem_of_mem_getLast? e)
  simp [en, h1, h2]

theorem en_sum {p : List V} (hp : p ≠ []) : ∑ v ∈ p.toFinset, en p v = 2 := by
  have h1 : p.head? = some (p.head hp) := List.head?_eq_some_head hp
  have h2 : p.getLast? = some (p.getLast hp) := List.getLast?_eq_getLast_of_ne_nil hp
  simp only [en, h1, h2, Option.some.injEq, sum_add_distrib, sum_ite_eq, List.mem_toFinset, List.head_mem,
    List.getLast_mem, ite_true]

/-- The number of path ends at `v`. -/
def E (P : List (List V)) (v : V) : ℕ := (P.map fun p => en p v).sum

theorem E_off {P : List (List V)} {v : V} (h : v ∉ P.flatten) : E P v = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at h
    have := ih h.2
    simp only [E, List.map_cons, List.sum_cons] at this ⊢
    rw [this, en_off h.1]

theorem E_on {P : List (List V)} (hn : P.flatten.Nodup) {p : List V} (hp : p ∈ P) {v : V} (hv : v ∈ p) :
    E P v = en p v := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    have e0 : E (q :: P) v = en q v + E P v := by simp [E]
    rw [e0]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [E_off fun e => hn.2.2 v hv v e rfl, add_zero]
    · rw [ih hn.2.1 hp, en_off fun e => hn.2.2 v e v (List.mem_flatten.2 ⟨p, hp, hv⟩) rfl, zero_add]

variable {G : SimpleGraph V}

/-- A path is a tree. -/
theorem Tr.path : ∀ (p : List V), p ≠ [] → p.IsChain G.Adj → p.Nodup → Tr G p.toFinset (fun v => 2 - en p v)
  | [], h, _, _ => absurd rfl h
  | [x], _, _, _ => by
    have : ([x] : List V).toFinset = {x} := by simp
    rw [this]; exact Tr.single x (by simp [en])
  | y :: u :: p, _, hc, hn => by
    have h := Tr.path (u :: p) (by simp) (List.isChain_cons_cons.1 hc).2 (List.nodup_cons.1 hn).2
    have hy := (List.nodup_cons.1 hn).1
    have k := h.leaf (u := u) (y := y) (by simp) (by simpa using hy) (List.isChain_cons_cons.1 hc).1
    rw [List.toFinset_cons]
    refine k.congr fun x hx => ?_
    have la : (y :: u :: p).getLast? = (u :: p).getLast? := by rw [List.getLast?_cons_cons]
    by_cases e : x = y
    · subst e
      have : (u :: p).getLast? ≠ some x := fun e => hy (List.mem_of_mem_getLast? e)
      simp only [en, la, this, List.head?_cons, ite_true, ite_false]
    · have e' : ¬ y = x := fun h => e h.symm
      simp only [en, la, List.head?_cons, Option.some.injEq, e, e', ite_false]
      by_cases e2 : u = x
      · subst e2; simp only [ite_true]; split_ifs <;> omega
      · have e3 : ¬ x = u := fun h => e2 h.symm
        simp only [e2, e3, ite_false]; omega

variable [Fintype V]

/-- Turn a path so that a marked end comes first and `z` last. -/
theorem Cov.orient {X : Finset V} {z x : V} {p : List V} {R : List (List V)} (h : Cov G X z (p :: R)) (hx : x ∈ p)
    (hc : 0 < sb (en p) z x) : ∃ p', Cov G X z ((x :: p') :: R) ∧ (z ∈ x :: p' → (x :: p').getLast? = some z) := by
  have hz := h.ends p (by simp)
  by_cases e : p.head? = some x
  · obtain ⟨p', rfl⟩ : ∃ p', p = x :: p' := by
      cases p with
      | nil => simp at e
      | cons a p => simp at e; exact ⟨p, by rw [e]⟩
    refine ⟨p', h, fun hzp => ?_⟩
    rcases hz hzp with k | k
    · have : x = z := by simpa using k
      subst this
      rw [sb_self] at hc
      by_contra k'
      simp [en, k'] at hc
    · exact k
  · have e2 : p.getLast? = some x := by
      by_contra k
      have := sb_le (en p) z x
      simp [en, e, k] at this; omega
    have h' := h.rev
    obtain ⟨p', hp'⟩ : ∃ p', p.reverse = x :: p' := by
      have : p.reverse.head? = some x := by rw [List.head?_reverse]; exact e2
      cases k : p.reverse with
      | nil => rw [k] at this; simp at this
      | cons a q => rw [k] at this; simp at this; exact ⟨q, by rw [this]⟩
    rw [hp'] at h'
    refine ⟨p', h', fun hzp => ?_⟩
    rw [← hp'] at hzp ⊢
    rw [List.getLast?_reverse]
    refine (hz (List.mem_reverse.1 hzp)).resolve_right fun k => ?_
    have : x = z := by rw [e2] at k; simpa using k
    subst this
    rw [sb_self] at hc
    simp [en, e] at hc
    split_ifs at hc; omega

variable [DecidableRel G.Adj]

/-- (2) for the ends of two paths of a minimal cover. -/
theorem Cov.cr (hO : Ore G) {A : Finset V} {z : V} {P : List (List V)} (h : Cov G Aᶜ z P)
    (hmin : ∀ Q, Cov G Aᶜ z Q → P.length ≤ Q.length) {p q : List V} (hs : [p, q].Sublist P) {x y : V} (hx : x ∈ p)
    (hy : y ∈ q) (cx : 0 < sb (E P) z x) (cy : 0 < sb (E P) z y) : #A + P.length ≤ ad G A x + ad G A y := by
  obtain ⟨R, hR⟩ := hs.exists_perm_append
  have hR' : P.Perm (p :: q :: R) := hR
  have hp : p ∈ P := hR'.mem_iff.2 (by simp)
  have hq : q ∈ P := hR'.mem_iff.2 (by simp)
  have c1 : 0 < sb (en p) z x := by simpa only [sb, E_on h.nodup hp hx] using cx
  have c2 : 0 < sb (en q) z y := by simpa only [sb, E_on h.nodup hq hy] using cy
  obtain ⟨p', h1, zp⟩ := (h.perm hR').orient hx c1
  obtain ⟨q', h2, zq⟩ := (h1.perm (List.Perm.swap _ _ _)).orient hy c2
  have h3 := h2.perm (List.Perm.swap _ _ _)
  have l : P.length = R.length + 2 := by rw [hR'.length_eq]; rfl
  obtain ⟨na, cnt⟩ := free_ends h3 (fun Q hQ => l ▸ hmin Q hQ) zp zq
  have ne : x ≠ y := fun e => by
    have := h3.nodup
    simp only [List.flatten_cons, List.nodup_append] at this
    exact this.2.2 x (by simp) y (by simp) e
  have o := hO x y ne na
  rw [Tr.deg_split A x, Tr.deg_split A y] at o
  have := card_add_card_compl A
  simp only [ad]
  omega

/-- The first state. -/
theorem Cov.start (hO : Ore G) {A : Finset V} {z : V} (hz : z ∉ A) {P : List (List V)} (h : Cov G Aᶜ z P)
    (hmin : ∀ Q, Cov G Aᶜ z Q → P.length ≤ Q.length) (h2 : 2 ≤ P.length) :
    St G A z P.length (P.map List.toFinset) (fun v => 2 - E P v) (sb (E P) z) ∅ := by
  have inP : ∀ v, v ∉ A → ∃ p ∈ P, v ∈ p := fun v hv => List.mem_flatten.1 ((h.mem v).2 (by simpa using hv))
  have offA : ∀ v ∈ A, E P v = 0 := fun v hv => E_off fun e => by simpa [hv] using (h.mem v).1 e
  have le2 : ∀ v, E P v ≤ 2 := fun v => by
    by_cases hv : v ∈ A
    · rw [offA v hv]; omega
    · obtain ⟨p, hp, k⟩ := inP v hv; rw [E_on h.nodup hp k]; exact en_le p v
  have Ez : 0 < E P z := by
    obtain ⟨p, hp, k⟩ := inP z hz
    rw [E_on h.nodup hp k]
    rcases h.ends p hp k with e | e <;> simp [en, e]
  have sumC : ∀ p ∈ P, ∑ v ∈ p.toFinset, E P v = 2 := fun p hp => by
    rw [← en_sum (h.ne p hp)]
    exact sum_congr rfl fun v hv => E_on h.nodup hp (List.mem_toFinset.1 hv)
  have D := (List.nodup_flatten.1 h.nodup).2
  have disj : (P.map List.toFinset).Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine D.imp fun {a b} hab => ?_
    rw [disjoint_left]
    intro x hx hx'
    exact hab (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hx')
  have one : ∀ p ∈ P, 1 + (if z ∈ p.toFinset then 0 else 1) ≤ ∑ v ∈ p.toFinset, sb (E P) z v := fun p hp => by
    have := sumC p hp
    by_cases k : z ∈ p.toFinset
    · have := sum_sb_on k Ez; simp only [k, ite_true]; omega
    · rw [sum_sb_off k]; simp only [k, ite_false]; omega
  have cross : ∀ p q, [p, q].Sublist P → Cr G A P.length (sb (E P) z) p.toFinset q.toFinset :=
    fun p q hs x hx y hy cx cy => h.cr hO hmin hs (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy) cx cy
  have total : ∀ Q : List (List V), (∀ p ∈ Q, p ≠ []) → ∑ v, E Q v = 2 * Q.length := by
    intro Q
    induction Q with
    | nil => intro _; simp [E]
    | cons p Q ih =>
      intro hQ
      have e0 : ∀ v, E (p :: Q) v = en p v + E Q v := fun v => by simp [E]
      rw [sum_congr rfl fun v _ => e0 v, sum_add_distrib, ih fun q hq => hQ q (by simp [hq])]
      have : ∑ v, en p v = ∑ v ∈ p.toFinset, en p v :=
        (sum_subset (subset_univ _) fun v _ hv => en_off fun e => hv (List.mem_toFinset.2 e)).symm
      rw [this, en_sum (hQ p (by simp)), List.length_cons]; omega
  refine ⟨fun C hC => ?_, disj, fun v => ?_, by simp, by simp, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, ?_,
    fun C hC => ?_, fun C hC => ?_, ?_, by simp⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hC
    exact (Tr.path p (h.ne p hp) (h.chain p hp) ((List.nodup_flatten.1 h.nodup).1 p hp)).congr fun v hv => by
      rw [E_on h.nodup hp (List.mem_toFinset.1 hv)]
  · constructor
    · rintro ⟨C, hC, hv⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hC
      left
      simpa using (h.mem v).1 (List.mem_flatten.2 ⟨p, hp, List.mem_toFinset.1 hv⟩)
    · intro hv
      obtain ⟨p, hp, k⟩ := inP v (by simpa using hv)
      exact ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, List.mem_toFinset.2 k⟩
  · have := le2 v
    simp only [sb, tg]
    by_cases e : v = z
    · subst e; simp only [ite_true]; omega
    · simp only [e, ite_false]; omega
  · simp [sb, offA v hv]
  · have hv0 : v ∉ A := fun e => by have := sb_le (E P) z v; rw [offA v e] at this; omega
    obtain ⟨p, hp, k⟩ := inP v hv0
    obtain ⟨R, hR⟩ := List.perm_cons_erase hp |> fun e => (⟨_, e⟩ : ∃ R, P.Perm (p :: R))
    have : ∃ q ∈ P, ([p, q].Sublist P ∨ [q, p].Sublist P) := by
      obtain ⟨R1, R2, rfl⟩ := List.append_of_mem hp
      cases R2 with
      | cons q R2 =>
        exact ⟨q, by simp, Or.inl (List.Sublist.trans (by simp) (List.sublist_append_right R1 (p :: q :: R2)))⟩
      | nil =>
        cases R1 with
        | nil => simp at h2
        | cons q R1 =>
          refine ⟨q, by simp, Or.inr ?_⟩
          simp only [List.cons_append]
          exact List.Sublist.cons_cons q (List.sublist_append_right R1 _)
    obtain ⟨q, hq, hs⟩ := this
    obtain ⟨y, hy, fy⟩ : ∃ y ∈ q.toFinset, 0 < sb (E P) z y := by
      by_contra hn
      push Not at hn
      have := one q hq
      rw [sum_eq_zero fun x hx => by have := hn x hx; omega] at this
      omega
    have a1 := ad_le (G := G) A y
    rcases hs with hs | hs
    · have := cross p q hs v (List.mem_toFinset.2 k) y hy hv fy; omega
    · have := cross q p hs y hy v (List.mem_toFinset.2 k) fy hv; omega
  · rw [List.pairwise_map]
    exact List.pairwise_iff_forall_sublist.2 fun {p q} hs => cross p q hs
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hC
    left
    rw [← sumC p hp]; exact sum_le_sum fun v _ => sb_le _ _ _
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hC
    exact one p hp
  · have := sum_sb Ez
    rw [total P h.ne] at this
    simp only [card_empty]; omega

end OreTree
