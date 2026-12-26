module

public import OreTree.Base

/-!
# Rooted trees given by a parent function

A tree on a vertex set `U` is stored as a parent function with a fixed root. All changes of trees in the proof are
changes of a few values of the parent function.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V]

/-- `par` is the parent function of a tree in `G` with vertex set `U` and root `r`. -/
structure RT (G : SimpleGraph V) (par : V → V) (U : Finset V) (r : V) : Prop where
  root_mem : r ∈ U
  root_fix : par r = r
  par_mem : ∀ v ∈ U, par v ∈ U
  adj : ∀ v ∈ U, v ≠ r → G.Adj v (par v)
  reach : ∀ v ∈ U, ∃ k, par^[k] v = r

/-- The children of `v`. -/
def kids (par : V → V) (U : Finset V) (r v : V) : Finset V := {w ∈ U | w ≠ r ∧ par w = v}

/-- The degree of `v` in the tree. -/
def dg (par : V → V) (U : Finset V) (r v : V) : ℕ := #(kids par U r v) + if v = r then 0 else 1

theorem mem_kids {par : V → V} {U : Finset V} {r v w : V} :
    w ∈ kids par U r v ↔ w ∈ U ∧ w ≠ r ∧ par w = v := by simp [kids]

/-- Comparison of two iterations. -/
theorem reach_of {f g : V → V} {U : Finset V} {r s : V} (hU : ∀ v ∈ U, f v ∈ U)
    (h : ∀ v ∈ U, g v = f v ∨ ∃ j, g^[j] v = s) (hr : ∃ j, g^[j] r = s) :
    ∀ k v, v ∈ U → f^[k] v = r → ∃ j, g^[j] v = s := by
  intro k
  induction k with
  | zero => intro v _ hv; simp at hv; subst hv; exact hr
  | succ k ih =>
    intro v hv hk
    rcases h v hv with h1 | h1
    · obtain ⟨j, hj⟩ := ih (f v) (hU v hv) (by simpa using hk)
      exact ⟨j + 1, by simpa [h1] using hj⟩
    · exact h1

variable {G : SimpleGraph V}

namespace RT
variable {par : V → V} {U : Finset V} {r : V}

theorem par_ne (h : RT G par U r) {v : V} (hv : v ∈ U) (hr : v ≠ r) : par v ≠ v :=
  fun e => (h.adj v hv hr).ne e.symm

/-- Only the root is periodic. -/
theorem periodic (h : RT G par U r) {v : V} (hv : v ∈ U) {m : ℕ} (hm : 0 < m) (e : par^[m] v = v) : v = r := by
  obtain ⟨k, hk⟩ := h.reach v hv
  have h1 : ∀ n, par^[m * n] v = v := by
    intro n
    rw [Function.iterate_mul]
    exact Function.iterate_fixed e n
  have h2 : ∀ n, par^[n] r = r := Function.iterate_fixed h.root_fix
  have h3 : par^[m * k] v = r := by
    obtain ⟨c, hc⟩ : ∃ c, m * k = c + k := ⟨m * k - k, by have := Nat.le_mul_of_pos_left k hm; omega⟩
    rw [hc, Function.iterate_add_apply, hk, h2]
  rw [← h1 k, h3]

theorem single (v : V) : RT G id {v} v :=
  ⟨by simp, rfl, by simp, by simp, fun w hw => ⟨0, by simpa using hw⟩⟩

/-- Hang a new leaf `y` on `v`. -/
theorem leaf (h : RT G par U r) {v y : V} (hv : v ∈ U) (hy : y ∉ U) (a : G.Adj y v) :
    RT G (Function.update par y v) (insert y U) r ∧
      (∀ x ∈ U, dg (Function.update par y v) (insert y U) r x = dg par U r x + if x = v then 1 else 0) ∧
      dg (Function.update par y v) (insert y U) r y = 1 := by
  have ne : ∀ x ∈ U, x ≠ y := fun x hx e => hy (e ▸ hx)
  have hry := ne r h.root_mem
  have up : ∀ x ∈ U, Function.update par y v x = par x := fun x hx => by simp [ne x hx]
  refine ⟨⟨by simp [h.root_mem], by rw [up r h.root_mem, h.root_fix], ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp [hv]
    · rw [up x hx]; exact mem_insert_of_mem (h.par_mem x hx)
  · intro x hx hxr
    rcases mem_insert.1 hx with rfl | hx
    · simpa using a
    · rw [up x hx]; exact h.adj x hx hxr
  · have key : ∀ x ∈ U, ∃ j, (Function.update par y v)^[j] x = r := by
      intro x hx
      obtain ⟨k, hk⟩ := h.reach x hx
      exact reach_of h.par_mem (fun w hw => Or.inl (up w hw)) ⟨0, rfl⟩ k x hx hk
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · obtain ⟨j, hj⟩ := key v hv
      exact ⟨j + 1, by simpa using hj⟩
    · exact key x hx
  · intro x hx
    by_cases e : x = v
    · subst e
      have : kids (Function.update par y x) (insert y U) r x = insert y (kids par U r x) := by
        ext w; simp only [mem_kids, mem_insert]
        constructor
        · rintro ⟨rfl | hw, h2, h3⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hw, h2, by rwa [up w hw] at h3⟩
        · rintro (rfl | ⟨hw, h2, h3⟩)
          · exact ⟨Or.inl rfl, hry.symm, by simp⟩
          · exact ⟨Or.inr hw, h2, by rwa [up w hw]⟩
      have h2 : y ∉ kids par U r x := fun h => hy (mem_kids.1 h).1
      simp only [dg, this, card_insert_of_notMem h2, ite_true]; omega
    · have : kids (Function.update par y v) (insert y U) r x = kids par U r x := by
        ext w; simp only [mem_kids, mem_insert]
        constructor
        · rintro ⟨rfl | hw, h2, h3⟩
          · simp at h3; exact absurd h3.symm e
          · exact ⟨hw, h2, by rwa [up w hw] at h3⟩
        · rintro ⟨hw, h2, h3⟩
          exact ⟨Or.inr hw, h2, by rwa [up w hw]⟩
      simp [dg, this, e]
  · have : kids (Function.update par y v) (insert y U) r y = ∅ := by
      ext w; simp only [mem_kids, mem_insert, notMem_empty, iff_false]
      rintro ⟨rfl | hw, h2, h3⟩
      · simp at h3; exact hy (h3 ▸ hv)
      · rw [up w hw] at h3; exact hy (h3 ▸ h.par_mem w hw)
    simp [dg, this, hry.symm]

/-- One step of moving the root, from the root `s` to its child `q`. -/
theorem step (h : RT G par U r) {q : V} (hq : q ∈ U) (hqr : q ≠ r) (hp : par q = r) :
    RT G (Function.update (Function.update par r q) q q) U q ∧
      ∀ x ∈ U, dg (Function.update (Function.update par r q) q q) U q x = dg par U r x := by
  set g := Function.update (Function.update par r q) q q with hg
  have gq : g q = q := by simp [hg]
  have gr : g r = q := by simp [hg, hqr.symm]
  have go : ∀ x, x ≠ q → x ≠ r → g x = par x := fun x h1 h2 => by simp [hg, h1, h2]
  refine ⟨⟨hq, gq, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases h1 : x = q
    · rw [h1, gq]; exact hq
    by_cases h2 : x = r
    · rw [h2, gr]; exact hq
    rw [go x h1 h2]; exact h.par_mem x hx
  · intro x hx h1
    by_cases h2 : x = r
    · rw [h2, gr]; have := h.adj q hq hqr; rw [hp] at this; exact this.symm
    rw [go x h1 h2]; exact h.adj x hx h2
  · intro x hx
    obtain ⟨k, hk⟩ := h.reach x hx
    refine reach_of h.par_mem (fun w _ => ?_) ⟨1, by simpa using gr⟩ k x hx hk
    by_cases h1 : w = q
    · exact Or.inr ⟨0, h1⟩
    by_cases h2 : w = r
    · exact Or.inr ⟨1, by simpa [h2] using gr⟩
    exact Or.inl (go w h1 h2)
  · intro x hx
    by_cases h1 : x = q
    · subst h1
      have e : kids g U x x = insert r (kids par U r x) := by
        ext w; simp only [mem_kids, mem_insert]
        by_cases h2 : w = r
        · subst h2; simp [h.root_mem, hqr.symm, gr]
        by_cases h3 : w = x
        · subst h3; simp [h2, hp, hqr.symm]
        simp [h2, h3, go w h3 h2]
      have h2 : r ∉ kids par U r x := by simp [mem_kids]
      simp [dg, e, card_insert_of_notMem h2, hqr]
    by_cases h2 : x = r
    · subst h2
      have e : kids par U x x = insert q (kids g U q x) := by
        ext w; simp only [mem_kids, mem_insert]
        by_cases h3 : w = q
        · subst h3; simp [hq, hqr, hp]
        by_cases h4 : w = x
        · subst h4; simp [h3, gr, hqr]
        simp [h3, h4, go w h3 h4]
      have h3 : q ∉ kids g U q x := by simp [mem_kids]
      simp [dg, e, card_insert_of_notMem h3, h1]
    · have e : kids g U q x = kids par U r x := by
        ext w; simp only [mem_kids]
        by_cases h3 : w = q
        · subst h3; simp [hp, Ne.symm h2]
        by_cases h4 : w = r
        · subst h4; simp [gr, Ne.symm h1]
        simp [h3, h4, go w h3 h4]
      simp [dg, e, h1, h2]

/-- Move the root to `q`. Parents change only on the way from `q` to the old root. -/
theorem reroot (h : RT G par U r) {q : V} (hq : q ∈ U) :
    ∃ g, RT G g U q ∧ (∀ x ∈ U, dg g U q x = dg par U r x) ∧
      (∀ x ∈ U, (∀ k, par^[k] q ≠ x) → g x = par x) ∧
      ∀ x ∈ U, x ≠ q → (x ≠ r ∧ g x = par x) ∨ (g x ≠ r ∧ par (g x) = x) := by
  obtain ⟨k, hk⟩ := h.reach q hq
  induction k generalizing q with
  | zero => simp at hk; subst hk; exact ⟨par, h, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => Or.inl ⟨h, rfl⟩⟩
  | succ k ih =>
    by_cases hqr : q = r
    · subst hqr; exact ⟨par, h, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => Or.inl ⟨h, rfl⟩⟩
    obtain ⟨g, h1, h2, h3, h8⟩ := ih (h.par_mem q hq) (by simpa using hk)
    have h4 : g q = par q := h3 q hq (fun j hj => hqr (h.periodic hq (Nat.succ_pos j) (by simpa using hj)))
    have h5 : q ≠ par q := (h.par_ne hq hqr).symm
    obtain ⟨h6, h7⟩ := h1.step hq h5 h4
    refine ⟨_, h6, fun x hx => (h7 x hx).trans (h2 x hx), fun x hx hk => ?_, fun x hx hxq => ?_⟩
    swap
    · by_cases e : x = par q
      · right; subst e; simp [h5.symm, hqr]
      · simp only [Function.update_of_ne hxq, Function.update_of_ne e]; exact h8 x hx e
    have a1 : x ≠ q := fun e => hk 0 (by simp [e])
    have a2 : x ≠ par q := fun e => hk 1 (by simp [e])
    simp only [Function.update_of_ne a1, Function.update_of_ne a2]
    exact h3 x hx (fun j => by have := hk (j + 1); simpa using this)

/-- Sum of the numbers of children of the vertices in a set. -/
theorem sum_kids (B : Finset V) : ∑ v ∈ B, #(kids par U r v) = #{w ∈ U | w ≠ r ∧ par w ∈ B} := by
  rw [← card_biUnion]
  · congr 1; ext w; simp only [mem_biUnion, mem_kids, mem_filter]
    constructor
    · rintro ⟨a, ha, h1, h2, rfl⟩; exact ⟨h1, h2, ha⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨_, h3, h1, h2, rfl⟩
  · intro a _ b _ hab
    simp only [Function.onFun, disjoint_left, mem_kids]
    rintro w ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact hab h

theorem card_nonroot (h : RT G par U r) : #{w ∈ U | w ≠ r} + 1 = #U := by
  rw [filter_ne']; exact card_erase_add_one h.root_mem

theorem sum_dg (h : RT G par U r) : ∑ v ∈ U, dg par U r v + 2 = 2 * #U := by
  have h1 := h.card_nonroot
  have h2 : ∑ v ∈ U, (if v = r then 0 else 1) = #{w ∈ U | w ≠ r} := by
    rw [card_filter]; exact sum_congr rfl fun x _ => by by_cases e : x = r <;> simp [e]
  have h3 : #{w ∈ U | w ≠ r ∧ par w ∈ U} = #{w ∈ U | w ≠ r} := by
    congr 1; ext w; simp only [mem_filter]
    exact ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, h.par_mem w a.1⟩⟩
  simp only [dg, sum_add_distrib, sum_kids, h2, h3]; omega

/-- Join a second tree by an edge from its root. -/
theorem join (h : RT G par U r) {p' : V → V} {W : Finset V} {s v : V} (h' : RT G p' W s) (hd : Disjoint U W)
    (hv : v ∈ U) (a : G.Adj s v) :
    ∃ g, RT G g (U ∪ W) r ∧ (∀ x ∈ U, dg g (U ∪ W) r x = dg par U r x + if x = v then 1 else 0) ∧
      ∀ x ∈ W, dg g (U ∪ W) r x = dg p' W s x + if x = s then 1 else 0 := by
  have nU : ∀ x ∈ W, x ∉ U := fun x hx hu => (disjoint_left.1 hd) hu hx
  let g : V → V := fun x => if x ∈ U then par x else if x = s then v else p' x
  have g1 : ∀ x ∈ U, g x = par x := fun x hx => by simp [g, hx]
  have g2 : g s = v := by simp [g, nU s h'.root_mem]
  have g3 : ∀ x ∈ W, x ≠ s → g x = p' x := fun x hx hs => by simp [g, nU x hx, hs]
  have hsr : s ≠ r := fun e => nU s h'.root_mem (e ▸ h.root_mem)
  have wr : ∀ x ∈ W, x ≠ r := fun x hx e => nU x hx (e ▸ h.root_mem)
  refine ⟨g, ⟨by simp [h.root_mem], by rw [g1 r h.root_mem, h.root_fix], ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases mem_union.1 hx with hx | hx
    · rw [g1 x hx]; exact mem_union_left _ (h.par_mem x hx)
    by_cases e : x = s
    · rw [e, g2]; exact mem_union_left _ hv
    · rw [g3 x hx e]; exact mem_union_right _ (h'.par_mem x hx)
  · intro x hx hr
    rcases mem_union.1 hx with hx | hx
    · rw [g1 x hx]; exact h.adj x hx hr
    by_cases e : x = s
    · rw [e, g2]; exact a
    · rw [g3 x hx e]; exact h'.adj x hx e
  · have key : ∀ x ∈ U, ∃ j, g^[j] x = r := by
      intro x hx
      obtain ⟨k, hk⟩ := h.reach x hx
      exact reach_of h.par_mem (fun w hw => Or.inl (g1 w hw)) ⟨0, rfl⟩ k x hx hk
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact key x hx
    obtain ⟨k, hk⟩ := h'.reach x hx
    have : ∃ j, g^[j] s = r := by
      obtain ⟨j, hj⟩ := key v hv
      exact ⟨j + 1, by simpa [g2] using hj⟩
    refine reach_of h'.par_mem (fun w hw => ?_) this k x hx hk
    by_cases e : w = s
    · rw [e]; exact Or.inr this
    · exact Or.inl (g3 w hw e)
  · intro x hx
    have xW : x ∉ W := fun hw => nU x hw hx
    by_cases e : x = v
    · subst e
      have : kids g (U ∪ W) r x = insert s (kids par U r x) := by
        ext w; simp only [mem_kids, mem_insert, mem_union]
        constructor
        · rintro ⟨hw | hw, h2, h3⟩
          · exact Or.inr ⟨hw, h2, by rwa [g1 w hw] at h3⟩
          · by_cases e : w = s
            · exact Or.inl e
            · rw [g3 w hw e] at h3; exact absurd (h3 ▸ h'.par_mem w hw) xW
        · rintro (rfl | ⟨hw, h2, h3⟩)
          · exact ⟨Or.inr h'.root_mem, hsr, g2⟩
          · exact ⟨Or.inl hw, h2, by rwa [g1 w hw]⟩
      have h2 : s ∉ kids par U r x := fun h => nU s h'.root_mem (mem_kids.1 h).1
      simp only [dg, this, card_insert_of_notMem h2, ite_true]; omega
    · have : kids g (U ∪ W) r x = kids par U r x := by
        ext w; simp only [mem_kids, mem_union]
        constructor
        · rintro ⟨hw | hw, h2, h3⟩
          · exact ⟨hw, h2, by rwa [g1 w hw] at h3⟩
          · by_cases e' : w = s
            · rw [e', g2] at h3; exact absurd h3.symm e
            · rw [g3 w hw e'] at h3; exact absurd (h3 ▸ h'.par_mem w hw) xW
        · rintro ⟨hw, h2, h3⟩
          exact ⟨Or.inl hw, h2, by rwa [g1 w hw]⟩
      simp [dg, this, e]
  · intro x hx
    have : kids g (U ∪ W) r x = kids p' W s x := by
      ext w; simp only [mem_kids, mem_union]
      constructor
      · rintro ⟨hw | hw, h2, h3⟩
        · rw [g1 w hw] at h3; exact absurd (h3 ▸ h.par_mem w hw) (nU x hx)
        · by_cases e' : w = s
          · rw [e', g2] at h3; exact absurd (h3 ▸ hv) (nU x hx)
          · exact ⟨hw, e', by rwa [g3 w hw e'] at h3⟩
      · rintro ⟨hw, h2, h3⟩
        exact ⟨Or.inr hw, wr w hw, by rwa [g3 w hw h2]⟩
    by_cases e : x = s
    · subst e; simp [dg, this, hsr]
    · simp [dg, this, e, wr x hx]

end RT
end OreTree
