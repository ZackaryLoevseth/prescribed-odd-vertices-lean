module

public import OreTree.Single

/-!
# The theorem

Let `G` be a graph on `n` vertices in which any two nonadjacent vertices have degree sum at least `n + 1`. For every
nonempty set `S` of even size, `G` has a spanning tree with degree 1 or 3 at the vertices of `S` and degree 2 at all
other vertices.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OreTree
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Section 2: an admissible tree with a chosen leaf `z`. -/
theorem goal (hO : Ore G) {S : Finset V} {z : V} (hz : z ∈ S) (hm : Odd #(S.erase z)) : Goal G S z := by
  classical
  have hzA : z ∉ S.erase z := by simp
  have hA : (S.erase z).Nonempty := card_pos.1 hm.pos
  set A := S.erase z with hAd
  -- a minimal cover
  have ex : ∃ n, ∃ P, Cov G Aᶜ z P ∧ P.length = n := by
    refine ⟨_, (Aᶜ).toList.map fun v => [v], ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro p hp; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp; simp
    · intro p hp; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp; simp
    · intro p hp; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
      intro h; left; simp at h; simp [h]
    · rw [← List.flatMap_def, List.flatMap_singleton']; exact nodup_toList _
    · intro v; rw [← List.flatMap_def, List.flatMap_singleton']; exact mem_toList
  obtain ⟨P, h, hl⟩ := Nat.find_spec ex
  have hmin : ∀ Q, Cov G Aᶜ z Q → P.length ≤ Q.length := fun Q hQ => by
    rw [hl]; exact Nat.find_min' ex ⟨Q, hQ, rfl⟩
  match P, h, hmin with
  | [], h, _ => exact absurd ((h.mem z).2 (by simpa using hzA)) (by simp)
  | p1 :: p2 :: R, h, hmin =>
    exact (h.start hO hzA hmin (by simp)).finish hO hz hm _ _ _ _ _ le_rfl
  | [p0], h, _ =>
    -- a path with last vertex `z`
    obtain ⟨l, hP⟩ : ∃ l, HP G Aᶜ z l := by
      have mk : ∀ l, Cov G Aᶜ z [l] → l.getLast? = some z → HP G Aᶜ z l := fun l h e =>
        ⟨h.chain l (by simp), by simpa using h.nodup, fun v => by simpa using h.mem v, e⟩
      rcases h.ends p0 (by simp) (by simpa using (h.mem z).2 (by simpa using hzA)) with e | e
      · exact ⟨_, mk _ h.rev (by rw [List.getLast?_reverse]; exact e)⟩
      · exact ⟨_, mk _ h e⟩
    obtain ⟨u, p, hu, a, ha, ua⟩ := hP.good hO hzA hA
    have np : u :: p ≠ [] := by simp
    have mem : ∀ v, v ∈ (u :: p).toFinset ↔ v ∉ A := fun v => by rw [List.mem_toFinset, hu.mem, mem_compl]
    have Ez : 0 < en (u :: p) z := by simp only [en, hu.last, ite_true]; omega
    have En1 : En G A z (u :: p).toFinset (fun v => 2 - en (u :: p) v) (sb (en (u :: p)) z) := by
      refine ⟨Tr.path _ np hu.chain hu.nodup, fun v hv => (mem v).2 hv, fun v hv => ?_, fun v hv => ?_⟩
      · have := en_le (u :: p) v
        simp only [sb, tg]
        by_cases e : v = z
        · subst e; simp only [ite_true]; omega
        · simp only [e, ite_false]; omega
      · have : v ∉ u :: p := fun e => (mem v).1 (List.mem_toFinset.2 e) hv
        simp [sb, en_off this]
    have tot : ∑ v, sb (en (u :: p)) z v = 1 := by
      have h1 := sum_sb Ez
      have h2 : ∑ v, en (u :: p) v = ∑ v ∈ (u :: p).toFinset, en (u :: p) v :=
        (sum_subset (subset_univ _) fun v _ hv => en_off fun e => hv (List.mem_toFinset.2 e)).symm
      rw [h2, en_sum np] at h1; omega
    have dis : A ∩ ((u :: p).toFinset ∪ ∅) = ∅ := by
      ext v; rw [union_empty, mem_inter, mem]; simp
    obtain ⟨U, e, o1, -, o3, o4, o5⟩ := En1.fill ∅ 1 _ _ _ tot (fun v hv => by
      have : v = u := by
        by_contra ne
        have ne' : ¬ u = v := fun e => ne e.symm
        simp only [sb, en, List.head?_cons, Option.some.injEq, ne', ite_false, hu.last] at hv
        by_cases k : v = z
        · subst k; simp at hv
        · have k' : ¬ z = v := fun e => k e.symm
          simp [k, k'] at hv
      subst this
      rw [dis, card_empty]
      exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, ua⟩⟩)
    refine o3.done hz fun v hv hvA => Or.inl (o5 v hv fun e => (mem v).1 e hvA).1

/-- **Main theorem.** -/
theorem exists_spanning_tree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hne : S.Nonempty) (hS : Even #S) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
      ∀ v, if v ∈ S then T.degree v = 1 ∨ T.degree v = 3 else T.degree v = 2 := by
  obtain ⟨z, hz, hmin⟩ := exists_min_image S (fun v => G.degree v) hne
  have hm : Odd #(S.erase z) := by
    rw [card_erase_of_mem hz]
    have := card_pos.2 hne
    obtain ⟨k, hk⟩ := hS
    exact ⟨k - 1, by omega⟩
  obtain ⟨U, d, h, zU, dz⟩ := goal hO hz hm
  obtain ⟨e, he⟩ := complete hO hS h zU hz dz hmin
  obtain ⟨T, i, h1, h2, h3⟩ := he.tree.graph
  refine ⟨T, i, h1, h2, fun v => ?_⟩
  rw [h3 v]
  split_ifs with hv
  · exact he.odd v (mem_univ v) hv
  · exact he.even v (mem_univ v) hv

end OreTree
