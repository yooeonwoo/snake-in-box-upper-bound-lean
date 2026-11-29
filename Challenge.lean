module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Lattice.Nat

@[expose] public section

universe u

namespace SnakeInBox

open SimpleGraph symmDiff

/-- A graph on the power set of `Fin n`, where two sets are adjacent if they differ by a single element. -/
def Hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) := fromRel fun a b => (a ∆ b).card = 1

/-- A subgraph `G'` is a 'snake' of length `k` in graph `G` if it is an induced path of length `k`. -/
def IsSnakeInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u v : V, ∃ (P : G.Walk u v), P.IsPath ∧ G' = P.toSubgraph ∧ P.length = k

/-- The length of the longest induced path (or 'snake') in a graph `G`. -/
noncomputable def LongestSnakeInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsSnakeInGraphOfLength G S k}

/-- The length of the longest snake for the `Hypercube n` graph. -/
noncomputable def LongestSnakeInTheBox (n : ℕ) : ℕ := LongestSnakeInGraph <| Hypercube n

/-- For `n ≥ 1`, an upper bound on the length of the longest snake in a box is `2 ^ (n - 1)`
(Danzer and Klee, 1967, Theorem B). -/
theorem snake_upper_bound (n : ℕ) (hn : 1 ≤ n) : LongestSnakeInTheBox n ≤ 2 ^ (n - 1) := by
  sorry

end SnakeInBox
