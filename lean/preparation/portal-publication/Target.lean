import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Nat.Sqrt

def sparseOrder {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ k

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    sparseOrder F 1 → sparseOrder D 2 → (F ⊔ D).Colorable 5
