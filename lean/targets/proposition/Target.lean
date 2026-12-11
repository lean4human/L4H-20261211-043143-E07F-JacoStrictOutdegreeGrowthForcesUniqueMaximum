import Mathlib

/-- Append the right endpoint for the next positive label. -/
def KokFiniteJaco.extendEndpoints (table : Array ℕ) (n : ℕ) : Array ℕ :=
  let indegree := ((Finset.range n).filter fun i => 1 ≤ i ∧ n ≤ table[i]!).card
  table.push (2 * n - indegree)

/-- Entry zero is a placeholder. The other entries are the arc endpoints. -/
def KokFiniteJaco.endpointTable : ℕ → Array ℕ
  | 0 => (Array.empty : Array ℕ).push 0
  | n + 1 => KokFiniteJaco.extendEndpoints (KokFiniteJaco.endpointTable n) (n + 1)

def KokFiniteJaco.jacoRight (n : ℕ) : ℕ :=
  (KokFiniteJaco.endpointTable n).back!

/-- Adjacency after forgetting the orientation of the forward arcs. -/
def KokFiniteJaco.Adj (i j : ℕ) : Prop :=
  (i < j ∧ j ≤ KokFiniteJaco.jacoRight i) ∨
    (j < i ∧ i ≤ KokFiniteJaco.jacoRight j)

abbrev KokFiniteJaco.Vertex (n : ℕ) := ↑(Finset.Icc 1 n)

def KokFiniteJaco.jaco (n : ℕ) : SimpleGraph (KokFiniteJaco.Vertex n) where
  Adj a b := KokFiniteJaco.Adj a.1 b.1
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h => h.elim (fun h => Nat.lt_irrefl _ h.1) (fun h => Nat.lt_irrefl _ h.1)⟩

instance KokFiniteJaco.decAdj (n : ℕ) : DecidableRel (KokFiniteJaco.jaco n).Adj := by
  intro a b
  simp only [KokFiniteJaco.jaco, KokFiniteJaco.Adj]
  infer_instance

/-- Count the forward arcs from the vertex in the infinite digraph. -/
def KokFiniteJaco.outdegree (i : ℕ) : ℕ := KokFiniteJaco.jacoRight i - i

/-- Collect the labels of all vertices with maximum total degree. -/
noncomputable def KokFiniteJaco.jaconian (n : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun v : KokFiniteJaco.Vertex n =>
    (KokFiniteJaco.jaco n).degree v = (KokFiniteJaco.jaco n).maxDegree).map
    (Function.Embedding.subtype _)

/-- The conjectured lemma of Kok, Fisher, Wilkens, Mabula and Mukungunugwa. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    KokFiniteJaco.outdegree (n - 1) < KokFiniteJaco.outdegree n →
    KokFiniteJaco.outdegree n < KokFiniteJaco.outdegree (n + 1) →
    KokFiniteJaco.jaconian n = {KokFiniteJaco.outdegree n}
