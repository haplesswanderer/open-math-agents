import Mathlib

/-!
# Bondy's small cycle double cover conjecture

Source: https://arxiv.org/abs/2506.10604
Credit: @haplesswanderer

Source text (J. A. Bondy, Small cycle double covers of graphs, in Cycles and Rays,
NATO ASI Ser. C 301, 1990; as stated by the catalogue, see also Jooken, Seamone
and Zamfirescu, arXiv:2506.10604, who treat it as open):

  Every simple bridgeless graph on n >= 3 vertices has a cycle double cover (a
  family of cycles covering every edge exactly twice) consisting of at most
  n - 1 cycles.

Formalization notes:
* Graphs are finite simple graphs: `SimpleGraph V` with `Fintype V`, and
  n = |V| is `Fintype.card V`; the hypothesis n >= 3 is `3 ≤ Fintype.card V`,
  and the bound n - 1 is truncated natural subtraction (harmless since n >= 3).
* A cycle of G is encoded (as `IsCycle` below) as a subgraph `C : G.Subgraph`
  with a nonempty edge set, connected (`Subgraph.Connected`), and of Mathlib
  subgraph degree exactly 2 at every vertex of `C` (`C.degree v = 2`,
  quantified over `v : V` with `v ∈ C.verts`; the degree of a subgraph at a
  vertex outside it is 0, so restricting to the vertices of `C` is the
  2-regularity condition on its own support). A finite connected 2-regular
  simple graph is precisely a single cycle, and 2-regularity alone would also
  allow vertex-disjoint unions of cycles, so the connectivity requirement is
  included deliberately. Since `C : G.Subgraph`, its vertices and edges
  automatically lie in G. We use `G.Subgraph` rather than `G.Finsubgraph` (a
  subtype of `G.Subgraph`): with `Fintype V` every subgraph is already
  finite, and only `G.Subgraph` carries the `Fintype` instance needed to form
  a `Finset` of subgraphs.
* Mathlib's `Subgraph.degree` needs a structural `Fintype` of the neighbor
  set; a subgraph's vertex set is an arbitrary set, so that instance only
  exists after `classical`, which is why `IsCycle` and `IsDoubleCover` are
  stated inside `by classical`. Only the proposition, never a computed
  value, depends on the choice.
* The family of cycles is a `Finset G.Subgraph`: a finite set, so no cycle is
  listed twice; the exactly-twice count below then counts the members of the
  family that contain each edge, which is the standard finite formulation of
  a cycle double cover.
* Exactly twice: `IsDoubleCover` says that for every edge e of G (as a pair
  `e : Sym2 V` in `G.edgeSet`) exactly two members C of the family have
  `e ∈ C.edgeSet`.
* Bridgeless: `IsBridgeless` says no edge of G is a bridge in the sense of
  Mathlib's `SimpleGraph.IsBridge` (deleting it separates its endpoints),
  together with the standing normalization card V >= 2 (a graph with fewer
  than two vertices has no edges at all, so the no-bridge condition alone
  would be vacuous there).
-/

namespace OMA.S_bondy_small_cycle_double_cover

open SimpleGraph Finset

/-- `C` is a cycle of `G`: a subgraph with at least one edge, connected, and
of degree exactly 2 (`Subgraph.degree`) at every one of its vertices. A finite
connected 2-regular simple graph is exactly one cycle, so this is the usual
notion of a cycle of `G` (connectedness is required so that a disjoint union
of two cycles does not count as a single cycle). -/
def IsCycle {V : Type} [Fintype V] {G : SimpleGraph V} (C : G.Subgraph) : Prop := by
  classical
  exact C.edgeSet.Nonempty ∧ C.Connected ∧
    ∀ v : V, v ∈ C.verts → C.degree v = 2

/-- `G` is bridgeless: it has at least two vertices and no edge of `G` is a
bridge (Mathlib's `SimpleGraph.IsBridge`, which takes the edge as a pair
`e : Sym2 V`). -/
def IsBridgeless {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

/-- The finite family `cycles` of subgraphs of `G` is a double cover of the
edges of `G`: every edge of `G` lies in the edge sets of exactly two members
of the family. Membership of a subgraph edge set is decided classically. -/
def IsDoubleCover {V : Type} {G : SimpleGraph V} (cycles : Finset G.Subgraph) : Prop := by
  classical
  exact ∀ e ∈ G.edgeSet, (cycles.filter fun C => e ∈ C.edgeSet).card = 2

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 3 ≤ Fintype.card V → IsBridgeless G →
    ∃ cycles : Finset G.Subgraph, cycles.card ≤ Fintype.card V - 1 ∧
      (∀ C ∈ cycles, IsCycle C) ∧ IsDoubleCover cycles := by
  sorry

end OMA.S_bondy_small_cycle_double_cover
