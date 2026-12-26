module

public import OreTree.Rooted

/-!
# Three moves on rooted trees

`regraft` moves a branch to another parent. `insertAt` is the rooted insertion of Section 1, `subdivide` and
`extend` are the two extensions of Section 4, and `replace` exchanges a vertex for an outside one.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

namespace RT
variable {par : V → V} {U : Finset V} {r : V}

theorem regraft (h : RT G par U r) {u w : V} (hu : u ∈ U) (hur : u ≠ r) (hw : w ∈ U)
    (hk : ∀ k, par^[k] w ≠ u) (a : G.Adj u w) :
    RT G (Function.update par u w) U r ∧
      ∀ x, dg (Function.update par u w) U r x + (if x = par u then 1 else 0) =
        dg par U r x + if x = w then 1 else 0 := by
  have g1 : ∀ x, x ≠ u → Function.update par u w x = par x := fun x hx => by simp [hx]
  have g2 : Function.update par u w u = w := by simp
  refine ⟨⟨h.root_mem, by rw [g1 r hur.symm, h.root_fix], ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases e : x = u
    · rw [e, g2]; exact hw
    · rw [g1 x e]; exact h.par_mem x hx
  · intro x hx hr
    by_cases e : x = u
    · rw [e, g2]; exact a
    · rw [g1 x e]; exact h.adj x hx hr
  · have key : ∀ k, (Function.update par u w)^[k] w = par^[k] w := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, g1 _ (hk k)]
    have hur' : ∃ j, (Function.update par u w)^[j] u = r := by
      obtain ⟨k, e⟩ := h.reach w hw
      exact ⟨k + 1, by simpa [key] using e⟩
    intro x hx
    obtain ⟨k, e⟩ := h.reach x hx
    refine reach_of h.par_mem (fun v _ => ?_) ⟨0, rfl⟩ k x hx e
    by_cases e : v = u
    · rw [e]; exact Or.inr hur'
    · exact Or.inl (g1 v e)
  · intro x
    by_cases ep : par u = w
    · have : Function.update par u w = par := by rw [← ep]; exact Function.update_eq_self u par
      rw [this, ep]
    by_cases e1 : x = w
    · subst e1
      have e : kids (Function.update par u x) U r x = insert u (kids par U r x) := by
        ext v; simp only [mem_kids, mem_insert]
        by_cases e : v = u
        · subst e; simp [hu, hur]
        · simp [e]
      have : u ∉ kids par U r x := fun h => ep (mem_kids.1 h).2.2
      simp only [dg, e, card_insert_of_notMem this, ite_true, ite_eq_right (Ne.symm ep)]; omega
    by_cases e2 : x = par u
    · subst e2
      have e : kids par U r (par u) = insert u (kids (Function.update par u w) U r (par u)) := by
        ext v; simp only [mem_kids, mem_insert]
        by_cases e : v = u
        · subst e; simp [hu, hur]
        · simp [e]
      have : u ∉ kids (Function.update par u w) U r (par u) := fun h => by
        have := (mem_kids.1 h).2.2; rw [g2] at this; exact ep this.symm
      simp only [dg, e, card_insert_of_notMem this, ite_true, ite_eq_right (Ne.symm (Ne.symm e1))]; omega
    · have e : kids (Function.update par u w) U r x = kids par U r x := by
        ext v; simp only [mem_kids]
        by_cases e : v = u
        · subst e; simp [Ne.symm e1, Ne.symm e2]
        · simp [e]
      simp [dg, e, e1, e2]

theorem iterate_root (h : RT G par U r) (k : ℕ) : par^[k] r = r := Function.iterate_fixed h.root_fix k

/-- Section 1: `u` is a neighbour of the root, and its parent is a neighbour of the new vertex `y`. -/
theorem insertAt (h : RT G par U r) {u y : V} (hu : u ∈ U) (hur : u ≠ r) (a : G.Adj u r) (hy : y ∉ U)
    (b : G.Adj y (par u)) :
    ∃ g, RT G g (insert y U) r ∧ (∀ x ∈ U, dg g (insert y U) r x = dg par U r x + if x = r then 1 else 0) ∧
      dg g (insert y U) r y = 1 := by
  obtain ⟨h1, h2⟩ := h.regraft hu hur h.root_mem (fun k => by rw [h.iterate_root]; exact hur.symm) a
  obtain ⟨h3, h4, h5⟩ := h1.leaf (h.par_mem u hu) hy b
  exact ⟨_, h3, fun x hx => by rw [h4 x hx, h2 x], h5⟩

theorem iterate_mem (h : RT G par U r) {v : V} (hv : v ∈ U) (k : ℕ) : par^[k] v ∈ U := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.par_mem _ ih

/-- Put `y` on the edge from `v` to its parent and hang `z` on `y`. -/
theorem subdivide (h : RT G par U r) {v y z : V} (hv : v ∈ U) (hvr : v ≠ r) (hy : y ∉ U) (hz : z ∉ U)
    (hyz : G.Adj z y) (a : G.Adj y v) (b : G.Adj y (par v)) :
    ∃ g, RT G g (insert z (insert y U)) r ∧ (∀ x ∈ U, dg g (insert z (insert y U)) r x = dg par U r x) ∧
      dg g (insert z (insert y U)) r y = 3 ∧ dg g (insert z (insert y U)) r z = 1 := by
  have ne : ∀ x ∈ U, x ≠ y := fun x hx e => hy (e ▸ hx)
  obtain ⟨h1, h2, h3⟩ := h.leaf (h.par_mem v hv) hy b
  set p1 := Function.update par y (par v)
  have pv : p1 v = par v := by simp [p1, ne v hv]
  have it : ∀ k, p1^[k] (par v) = par^[k] (par v) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [p1, ne _ (h.iterate_mem (h.par_mem v hv) k)]
  have hk : ∀ k, p1^[k] y ≠ v := by
    intro k
    cases k with
    | zero => exact (ne v hv).symm
    | succ k =>
      have : p1 y = par v := by simp [p1]
      rw [Function.iterate_succ_apply, this, it]
      intro e
      exact hvr (h.periodic hv (Nat.succ_pos k) (by simpa using e))
  obtain ⟨h4, h5⟩ := h1.regraft (mem_insert_of_mem hv) hvr (mem_insert_self y U) hk a.symm
  have hz' : z ∉ insert y U := by simp [hyz.ne, hz]
  obtain ⟨h6, h7, h8⟩ := h4.leaf (mem_insert_self y U) hz' hyz
  refine ⟨_, h6, fun x hx => ?_, ?_, h8⟩
  · have := h5 x
    rw [h7 x (mem_insert_of_mem hx)]
    rw [h2 x hx, pv] at this
    simp only [ite_eq_right (ne x hx)] at this ⊢
    omega
  · have := h5 y
    rw [h7 y (mem_insert_self y U)]
    rw [h3, pv] at this
    simp only [ite_eq_right (ne _ (h.par_mem v hv)).symm, ite_true] at this ⊢
    omega

/-- Section 4: `z` sees the root `r`, its child `b` and `q`, and `y` sees the parent of `q`. -/
theorem extend (h : RT G par U r) {b q y z : V} (hb : b ∈ U) (hbr : b ≠ r) (pb : par b = r) (hq : q ∈ U)
    (hqr : q ≠ r) (hqb : q ≠ b) (hy : y ∉ U) (hz : z ∉ U) (hyz : y ≠ z) (a1 : G.Adj z r) (a2 : G.Adj z b)
    (a3 : G.Adj z q) (a4 : G.Adj y (par q)) :
    ∃ g, RT G g (insert y (insert z U)) r ∧ (∀ x ∈ U, dg g (insert y (insert z U)) r x = dg par U r x) ∧
      dg g (insert y (insert z U)) r z = 3 ∧ dg g (insert y (insert z U)) r y = 1 := by
  have ne : ∀ x ∈ U, x ≠ z := fun x hx e => hz (e ▸ hx)
  obtain ⟨h1, h2, h3⟩ := h.leaf h.root_mem hz a1
  set p1 := Function.update par z r
  have p1z : p1 z = r := by simp [p1]
  have k1 : ∀ x ∈ U, x ≠ r → ∀ k, p1^[k] z ≠ x := by
    intro x hx hxr k
    cases k with
    | zero => exact (ne x hx).symm
    | succ k => rw [Function.iterate_succ_apply, p1z, h1.iterate_root]; exact hxr.symm
  obtain ⟨h4, h5⟩ := h1.regraft (mem_insert_of_mem hb) hbr (mem_insert_self z U) (k1 b hb hbr) a2.symm
  set p2 := Function.update p1 b z
  have p2z : p2 z = r := by simp [p2, (ne b hb).symm, p1z]
  have p1b : p1 b = r := by simp [p1, ne b hb, pb]
  have p2q : p2 q = par q := by simp [p2, hqb, p1, ne q hq]
  have k2 : ∀ k, p2^[k] z ≠ q := by
    intro k
    cases k with
    | zero => exact (ne q hq).symm
    | succ k => rw [Function.iterate_succ_apply, p2z, h4.iterate_root]; exact hqr.symm
  obtain ⟨h6, h7⟩ := h4.regraft (mem_insert_of_mem hq) hqr (mem_insert_self z U) k2 a3.symm
  have hy' : y ∉ insert z U := by simp [hyz, hy]
  obtain ⟨h8, h9, h10⟩ := h6.leaf (mem_insert_of_mem (h.par_mem q hq)) hy' a4
  refine ⟨_, h8, fun x hx => ?_, ?_, h10⟩
  · have e1 := h5 x
    have e2 := h7 x
    rw [h9 x (mem_insert_of_mem hx)]
    rw [h2 x hx, p1b] at e1
    rw [p2q] at e2
    simp only [ite_eq_right (ne x hx)] at e1 e2 ⊢
    omega
  · have e1 := h5 z
    have e2 := h7 z
    rw [h9 z (mem_insert_self z U)]
    rw [h3, p1b] at e1
    rw [p2q] at e2
    simp only [ite_eq_right (ne _ h.root_mem).symm, ite_eq_right (ne _ (h.par_mem q hq)).symm, ite_true] at e1 e2 ⊢
    omega

/-- Exchange the root `r` for an outside vertex `y` that sees all neighbours of `r` in the tree. -/
theorem replace (h : RT G par U r) {y : V} (hy : y ∉ U) (a : ∀ w ∈ kids par U r r, G.Adj w y) :
    ∃ g, RT G g (insert y (U.erase r)) y ∧
      (∀ x ∈ U.erase r, dg g (insert y (U.erase r)) y x = dg par U r x) ∧
      dg g (insert y (U.erase r)) y y = dg par U r r := by
  have ne : ∀ x ∈ U, x ≠ y := fun x hx e => hy (e ▸ hx)
  let g : V → V := fun x => if x = y then y else if par x = r then y else par x
  have g1 : g y = y := by simp [g]
  have g2 : ∀ x ∈ U, par x = r → g x = y := fun x hx e => by simp [g, e]
  have g3 : ∀ x ∈ U, par x ≠ r → g x = par x := fun x hx e => by simp [g, e, ne x hx]
  have yk : kids g (insert y (U.erase r)) y y = kids par U r r := by
    ext w; simp only [mem_kids, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ⟨h1, h2⟩, h3, h4⟩
      · exact absurd rfl h3
      · refine ⟨h2, h1, ?_⟩
        by_contra e; rw [g3 w h2 e] at h4; exact ne _ (h.par_mem w h2) h4
    · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h2, h1⟩, ne w h1, g2 w h1 h3⟩
  refine ⟨g, ⟨mem_insert_self _ _, g1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · rw [g1]; exact mem_insert_self _ _
    have hx := (mem_erase.1 hx).2
    by_cases e : par x = r
    · rw [g2 x hx e]; exact mem_insert_self _ _
    · rw [g3 x hx e]; exact mem_insert_of_mem (mem_erase.2 ⟨e, h.par_mem x hx⟩)
  · intro x hx hxy
    rcases mem_insert.1 hx with rfl | hx
    · exact absurd rfl hxy
    obtain ⟨hr, hx⟩ := mem_erase.1 hx
    by_cases e : par x = r
    · rw [g2 x hx e]; exact a x (mem_kids.2 ⟨hx, hr, e⟩)
    · rw [g3 x hx e]; exact h.adj x hx hr
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨0, rfl⟩
    obtain ⟨hr, hx⟩ := mem_erase.1 hx
    obtain ⟨k, hk⟩ := h.reach x hx
    clear hx
    induction k generalizing x with
    | zero => exact absurd hk hr
    | succ k ih =>
      have hx : x ∈ U := by
        rcases mem_insert.1 ‹x ∈ insert y (U.erase r)› with e | e
        · exact absurd (by assumption : x ∈ U.erase r) (by simp_all)
        · exact (mem_erase.1 e).2
      by_cases e : par x = r
      · exact ⟨1, by simpa using g2 x hx e⟩
      · obtain ⟨j, hj⟩ := ih (par x) (mem_insert_of_mem (mem_erase.2 ⟨e, h.par_mem x hx⟩))
          (mem_erase.2 ⟨e, h.par_mem x hx⟩) e (by simpa using hk)
        exact ⟨j + 1, by simpa [g3 x hx e] using hj⟩
  · intro x hx
    obtain ⟨hr, hx⟩ := mem_erase.1 hx
    have : kids g (insert y (U.erase r)) y x = kids par U r x := by
      ext w; simp only [mem_kids, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, h3, h4⟩
        · exact absurd rfl h3
        · refine ⟨h2, h1, ?_⟩
          by_cases e : par w = r
          · rw [g2 w h2 e] at h4; exact absurd h4.symm (ne x hx)
          · rwa [g3 w h2 e] at h4
      · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h2, h1⟩, ne w h1, by rw [g3 w h1 (h3 ▸ hr), h3]⟩
    simp [dg, this, hr, ne x hx]
  · simp [dg, yk]

end RT
end OreTree
