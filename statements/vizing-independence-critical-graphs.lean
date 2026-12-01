import Mathlib

/-!
# Vizing's independence number conjecture for edge-chromatic critical graphs

Source: https://arxiv.org/abs/1805.05996
Credit: @haplesswanderer

Source text (Cao, Chen, Jing and Shan, arXiv:1805.05996, introduction; the conjecture is
due to Vizing, 'Some unsolved problems in graph theory', Uspekhi Mat. Nauk 23 (1968)):

  A graph G with maximum degree Δ is Δ-critical if it is connected, has chromatic index
  Δ + 1 (class 2), and G − e is Δ-edge-colourable for every edge e. Conjecture (Vizing):
  every Δ-critical graph on n vertices has independence number at most n/2.

Formalization notes:
* Graphs are finite simple graphs (`SimpleGraph V` with `[Fintype V]`), the standard
  setting for this conjecture; 'on n vertices' just names n = |V|.
* Δ is Mathlib's `SimpleGraph.maxDegree : ℕ` (Combinatorics/SimpleGraph/Finite.lean, the
  maximum of `G.degree v : ℕ`), so it is used directly rather than redefined.
* An `m`-edge-colouring is a function on the edge set itself, i.e. on the subtype
  `{ e : Sym2 V // e ∈ G.edgeSet }`, not on all of `Sym2 V`. With a `Sym2 V → Fin m`
  encoding an edgeless graph on a nonempty vertex set would fail to be 0-colourable (the
  function type would be empty), so the one-vertex graph would wrongly come out class 2
  and the conjecture would be false as stated. On the edge subtype,
  `IsEdgeColourable G m` says exactly χ′(G) ≤ m for every m (colourability is monotone
  in m), so the pair of conjuncts below says exactly χ′(G) = Δ + 1.
* Two edges share a vertex when their images as sets of vertices (the `SetLike` instance
  on `Sym2`) meet; distinct adjacent edges of a simple graph meet in exactly one vertex.
* G − e is Mathlib's `G.deleteEdges {e}`: it removes exactly the edge e from the edge
  set (`deleteEdges_adj`) and leaves the vertex set (hence Δ) untouched.
* The conjunct `IsEdgeColourable G (Δ + 1)` is the upper half of 'chromatic index
  Δ + 1'; for simple graphs it is Vizing's theorem, but it is included as stated in the
  source and no appeal to Vizing is needed to state anything here.
* The independence number is the maximum cardinality of an independent set
  (Mathlib's `SimpleGraph.IsIndepSet`) over `Finset V`; this is α(G) for finite graphs.
* 'α ≤ n/2' for integers α, n is written `2 * α ≤ n`, equivalent over ℕ; n is
  `Fintype.card V`.
-/

namespace OMA.S_vizing_independence_critical_graphs

/-- `G` is `m`-edge-colourable: some colouring of the edges of `G` with the `m` colours
of `Fin m` gives distinct colours to any two distinct edges sharing a vertex. This says
exactly that the chromatic index χ′(G) is at most `m`. -/
def IsEdgeColourable {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ c : { e : Sym2 V // e ∈ G.edgeSet } → Fin m,
    ∀ (e₁ e₂ : { e : Sym2 V // e ∈ G.edgeSet }),
      e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.val ∧ v ∈ e₂.val) → c e₁ ≠ c e₂

/-- `G` is Δ-critical (Δ = `G.maxDegree`), following the source verbatim: `G` is
connected, has chromatic index Δ + 1 (the pair of conjuncts: not Δ-edge-colourable, i.e.
class 2, and (Δ + 1)-edge-colourable), and `G − e` is Δ-edge-colourable for every edge
`e` of `G`, where Δ is the maximum degree of `G` itself. -/
def IsCritical {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.Connected ∧
    ¬ IsEdgeColourable G G.maxDegree ∧
      IsEdgeColourable G (G.maxDegree + 1) ∧
      ∀ e ∈ G.edgeSet, IsEdgeColourable (G.deleteEdges {e}) G.maxDegree

/-- The independence number α(G): the largest size of a pairwise non-adjacent set of
vertices (Mathlib's `IsIndepSet`); the empty set counts as independent. -/
def independenceNumber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.powerset (Finset.univ : Finset V)).sup
    fun s => if G.IsIndepSet (s : Set V) then s.card else 0

/-- **Vizing's independence number conjecture (1968).** Every Δ-critical graph on n
vertices has independence number at most n/2. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsCritical G →
    2 * independenceNumber G ≤ Fintype.card V := by
  sorry

end OMA.S_vizing_independence_critical_graphs
