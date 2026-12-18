import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Chain

/-- Count vertices on simple paths whose ambient degrees are weakly monotone. -/
def CaroLauriZarbDegreeMonotone.HasDegreeMonotonePathBound {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ (u v : Fin n) (p : G.Walk u v), p.IsPath →
    ((p.support.IsChain fun a b => G.degree a ≤ G.degree b) ∨
      (p.support.IsChain fun a b => G.degree b ≤ G.degree a)) →
    p.support.length ≤ r

/-- Increasing positive part sizes list each partition once. -/
def CaroLauriZarbDegreeMonotone.ValidParts (n r : ℕ) (sizes : List ℕ) : Prop :=
  sizes.length = r ∧ sizes.sum = n ∧ sizes.Pairwise (· < ·) ∧
    ∀ a ∈ sizes, 1 ≤ a

/-- Count cross-part vertex pairs in a complete multipartite graph. -/
def CaroLauriZarbDegreeMonotone.edgeCount : List Nat → Nat
  | [] => 0
  | a :: tail => a * tail.sum + CaroLauriZarbDegreeMonotone.edgeCount tail

def CaroLauriZarbDegreeMonotone.graphEdgeCounts (n r : ℕ)
    (condition : SimpleGraph (Fin n) → Prop) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj),
    letI := d
    condition G ∧ CaroLauriZarbDegreeMonotone.HasDegreeMonotonePathBound G r ∧
      G.edgeFinset.card = m}

def CaroLauriZarbDegreeMonotone.distinctPartEdgeCounts (n r : ℕ)
    (score : List ℕ → ℕ) : Set ℕ :=
  {m | ∃ sizes, CaroLauriZarbDegreeMonotone.ValidParts n r sizes ∧ score sizes = m}

/-- Caro, Lauri, and Zarb, Degree Monotone Paths, arXiv:1405.1812v1, §5, p. 16. -/
def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, 3 ≤ k → (k - 1) * (k + 2) / 2 ≤ n → ∃ m,
    IsGreatest (CaroLauriZarbDegreeMonotone.graphEdgeCounts n (k - 1) SimpleGraph.Connected) m ∧
    IsGreatest (CaroLauriZarbDegreeMonotone.distinctPartEdgeCounts n (k - 1)
      CaroLauriZarbDegreeMonotone.edgeCount) m
