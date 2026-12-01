import Mathlib

/-!
# Smith's conjecture: two longest cycles in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2609.20724
Credit: @haplesswanderer

Source text (recorded by M. Grötschel, "On intersections of longest cycles", in
Graph Theory and Combinatorics, Academic Press 1984; conjecture due to S. Smith;
described as open in arXiv:2609.20724):

  "for every k >= 2, any two longest cycles of a k-connected graph have at least
  k vertices in common."

Formalization notes:
* Graphs are finite simple graphs (`SimpleGraph V` with `Fintype V`), the standard
  setting for this conjecture.
* `k`-connected is the standard vertex-connectivity statement for finite graphs
  (κ(G) ≥ k): more than k vertices, and deleting any set of fewer than k vertices
  leaves a connected graph. Mathlib has no NConnected yet, so it is spelled out as
  `IsKConnected` below, exactly as in the Hippchen statement file.
* The source ranges k over the naturals with k ≥ 2; the sharpness example
  K_{k,n−k} (n ≥ 3k) is commentary, not part of the claim, so it stays out.
* A "cycle" is Mathlib's `Walk.IsCycle` (Combinatorics/SimpleGraph/Paths.lean): a
  closed walk `p : G.Walk u u` that is a non-empty trail (`IsCircuit`) whose only
  repeated vertex is the basepoint `u` (`p.support.tail.Nodup`). `p.length` is the
  number of edges. A "longest cycle" is a cycle of maximum length among all cycles
  of `G`.
* The support of a closed walk lists the basepoint twice (first and last);
  `support.toFinset` removes that repeat, giving the true vertex set of the cycle,
  so "at least k vertices in common" is the stated cardinality bound on the
  intersection of the two vertex sets.
-/

namespace OMA.S_smith_longest_cycles_conjecture

open SimpleGraph Finset

/-- A finite graph `G` on `V` is `k`-connected: it has more than `k` vertices, and
removing any fewer than `k` vertices leaves it connected. This is the standard
κ(G) ≥ k for finite graphs; Mathlib lacks it, so it is defined here. Removing `S`
is the induced subgraph `G.induce Sᶜ` on the complement of `S`. -/
def IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- `p` is a longest cycle of `G`: it is a cycle (`Walk.IsCycle`), and no cycle of
`G` — based anywhere, of any positive length — is longer than `p`. Length counts
edges. -/
def IsLongestCycle {V : Type} (G : SimpleGraph V) {u : V} (p : G.Walk u u) : Prop :=
  p.IsCycle ∧ ∀ {v : V} (q : G.Walk v v), q.IsCycle → q.length ≤ p.length

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k → IsKConnected G k →
    ∀ {u w : V} (p : G.Walk u u) (q : G.Walk w w),
    IsLongestCycle G p → IsLongestCycle G q →
    k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
