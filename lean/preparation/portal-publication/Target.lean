import Mathlib

/-- Graph power joins distinct vertices at distance at most the exponent.
Extended distance is infinite between different components. -/
noncomputable def GraphPowerForcing.power {V : Type} (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, G.edist_comm.le.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A black vertex can force its unique white neighbor. -/
def GraphPowerForcing.canForce {V : Type} (G : SimpleGraph V)
    (black : Finset V) (u v : V) : Prop :=
  u ∈ black ∧ v ∉ black ∧ G.Adj u v ∧
    ∀ w : V, G.Adj u w → w ∉ black → w = v

/-- A finite sequence of forces can turn every vertex black. -/
inductive GraphPowerForcing.Fills {V : Type} [Fintype V]
    (G : SimpleGraph V) : Finset V → Prop
  | full : GraphPowerForcing.Fills G Finset.univ
  | step {black : Finset V} {u v : V} :
      (force : GraphPowerForcing.canForce G black u v) →
      GraphPowerForcing.Fills G (Finset.cons v black force.2.1) → GraphPowerForcing.Fills G black

/-- The minimum cardinality of a zero forcing set. -/
noncomputable def GraphPowerForcing.number {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ black : Finset V, black.card = n ∧ GraphPowerForcing.Fills G black}

/-- The TxGraffiti conjecture as restated in arXiv:2610.03892v1, equation (2). -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
    (GraphPowerForcing.number (GraphPowerForcing.power G (t + 1)) : ℤ) ≤
      2 * (GraphPowerForcing.number (GraphPowerForcing.power G t) : ℤ) - 1
