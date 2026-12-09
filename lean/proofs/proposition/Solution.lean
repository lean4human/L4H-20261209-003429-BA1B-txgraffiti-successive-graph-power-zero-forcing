import Target

open GraphPowerForcing

private theorem power_one {V : Type} (G : SimpleGraph V) : power G 1 = G := by
  ext u v
  change (u ≠ v ∧ G.edist u v ≤ 1) ↔ G.Adj u v
  rw [G.edist_le_one_iff_adj_or_eq]
  exact ⟨fun h => h.2.resolve_right h.1, fun h => ⟨h.ne, Or.inl h⟩⟩

/-- At the first force, the forcing vertex and all of its neighbors
belong to the old black set together with the newly forced vertex. -/
private theorem lower_bound {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) (neighbors : V → Finset V)
    (hcard : ∀ v, k ≤ (neighbors v).card)
    (hadj : ∀ v w, w ∈ neighbors v → G.Adj v w) : k ≤ number G := by
  classical
  let sizes := {n : ℕ | ∃ black : Finset V, black.card = n ∧ Fills G black}
  have hnonempty : sizes.Nonempty := ⟨_, Finset.univ, rfl, .full⟩
  change k ≤ sInf sizes
  obtain ⟨black, hsize, hfill⟩ := Nat.sInf_mem hnonempty
  rw [← hsize]
  cases hfill with
  | full => simpa using hk
  | @step black u v force _ =>
    have hu : u ∉ neighbors u := fun h => G.loopless.irrefl u (hadj u u h)
    have hsub : insert u (neighbors u) ⊆ insert v black := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_insert_of_mem force.1
      by_cases hblack : w ∈ black
      · exact Finset.mem_insert_of_mem hblack
      · exact Finset.mem_insert.mpr (Or.inl (force.2.2.2 w (hadj u w hw) hblack))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu, Finset.card_insert_of_notMem force.2.1] at hle
    exact (hcard u).trans (Nat.succ_le_succ_iff.mp hle)

/-- Figure 1, numbered left to right on the top row and then on the bottom row. -/
private def figureNeighbors (v : Fin 10) : List (Fin 10) :=
  ![[1, 5, 6], [0, 2, 6], [1, 3, 6, 7, 8], [2, 4, 8], [3, 8, 9],
    [0, 6], [0, 1, 2, 5, 7], [2, 6, 8], [2, 3, 4, 7, 9], [4, 8]] v

private def figure : SimpleGraph (Fin 10) where
  Adj v w := w ∈ figureNeighbors v
  symm := by
    constructor
    change ∀ v w : Fin 10, w ∈ figureNeighbors v → v ∈ figureNeighbors w
    decide
  loopless := by
    constructor
    change ∀ v : Fin 10, v ∉ figureNeighbors v
    decide

private instance : DecidableRel figure.Adj := fun v w =>
  inferInstanceAs (Decidable (w ∈ figureNeighbors v))

private theorem figure_fill : Fills figure ({0, 5} : Finset (Fin 10)) := by
  have step {black : Finset (Fin 10)} {u v : Fin 10}
      (h : canForce figure black u v) (rest : Fills figure (insert v black)) :
      Fills figure black := .step h (by simpa only [Finset.cons_eq_insert] using rest)
  refine step (u := 5) (v := 6) ?_ ?_
  · unfold canForce
    decide
  refine step (u := 0) (v := 1) ?_ ?_
  · unfold canForce
    decide
  refine step (u := 1) (v := 2) ?_ ?_
  · unfold canForce
    decide
  refine step (u := 6) (v := 7) ?_ ?_
  · unfold canForce
    decide
  refine step (u := 7) (v := 8) ?_ ?_
  · unfold canForce
    decide
  refine step (u := 2) (v := 3) ?_ ?_
  · unfold canForce
    decide
  refine step (u := 3) (v := 4) ?_ ?_
  · unfold canForce
    decide
  refine step (u := 8) (v := 9) ?_ ?_
  · unfold canForce
    decide
  have hfull : (insert 9 (insert 4 (insert 3 (insert 8 (insert 7
      (insert 2 (insert 1 (insert 6 ({0, 5} : Finset (Fin 10)))))))))) = Finset.univ := by
    decide
  rw [hfull]
  exact .full

private theorem figure_number : number figure = 2 := by
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨{0, 5}, by decide, figure_fill⟩
  · refine lower_bound figure 2 (by decide) (fun v => (figureNeighbors v).toFinset)
      (by decide) ?_
    intro v w hw
    exact List.mem_toFinset.mp hw

private def squareNeighbors (v : Fin 10) : Finset (Fin 10) :=
  Finset.univ.filter fun w => v ≠ w ∧ (figure.Adj v w ∨
    ∃ x : Fin 10, figure.Adj v x ∧ figure.Adj x w)

private theorem square_edge {v w : Fin 10} (h : w ∈ squareNeighbors v) :
    (power figure 2).Adj v w := by
  obtain ⟨hne, hpath⟩ := (Finset.mem_filter.mp h).2
  refine ⟨hne, ?_⟩
  rcases hpath with hadj | ⟨x, hvx, hxw⟩
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
    decide
  · calc
      figure.edist v w ≤ figure.edist v x + figure.edist x w := figure.edist_triangle
      _ = 2 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvx,
        SimpleGraph.edist_eq_one_iff_adj.mpr hxw, one_add_one_eq_two]

private theorem square_lower : 5 ≤ number (power figure 2) := by
  refine lower_bound (power figure 2) 5 (by decide) squareNeighbors ?_
    (fun _ _ => square_edge)
  intro v
  fin_cases v <;> decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  have h := conjecture (Fin 10) figure 1 (by decide)
  rw [power_one, figure_number] at h
  change (number (power figure 2) : ℤ) ≤ 2 * (2 : ℤ) - 1 at h
  have hlower : (5 : ℤ) ≤ (number (power figure 2) : ℤ) := by exact_mod_cast square_lower
  omega
