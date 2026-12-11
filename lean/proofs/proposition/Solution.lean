-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet

open D5.S0.Certificates
open D5.S3.ConceptDynamics.GraphColoring

private theorem kokEndpointTable_eq (n : ℕ) :
    KokFiniteJaco.endpointTable n = JacoExponentialDominationRefutation.endpointTable n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [KokFiniteJaco.endpointTable, JacoExponentialDominationRefutation.endpointTable, ih] <;> rfl

private theorem kokRight_eq (i : ℕ) :
    KokFiniteJaco.jacoRight i = JacoExponentialDominationRefutation.jacoRight i :=
  congrArg (fun table : Array ℕ => table.back!) (kokEndpointTable_eq i)

private theorem kokOutdegree_eq (i : ℕ) :
    KokFiniteJaco.outdegree i = JacoEndpointBeatty.beattyOut i := by
  rw [KokFiniteJaco.outdegree, kokRight_eq, JacoEndpointBeatty.endpoint_eq_beatty]
  omega

private theorem kokGraph_eq (n : ℕ) :
    KokFiniteJaco.jaco n = JacoDomPathDiameterRefutation.jaco n := by
  ext a b
  simp only [KokFiniteJaco.jaco, JacoDomPathDiameterRefutation.jaco, KokFiniteJaco.Adj,
    JacoExponentialDominationRefutation.Adj, kokRight_eq]

private noncomputable def maximumLabels (n : ℕ) (G : SimpleGraph (KokFiniteJaco.Vertex n))
    [DecidableRel G.Adj] : Finset ℕ :=
  (Finset.univ.filter fun v : KokFiniteJaco.Vertex n => G.degree v = G.maxDegree).map
    (Function.Embedding.subtype _)

private theorem maximumLabels_congr (n : ℕ) (G H : SimpleGraph (KokFiniteJaco.Vertex n))
    (h : G = H) (decG : DecidableRel G.Adj) (decH : DecidableRel H.Adj) :
    @maximumLabels n G decG = @maximumLabels n H decH := by
  subst H
  have same : decG = decH := Subsingleton.elim _ _
  cases same
  rfl

private theorem kokJaconian_eq (n : ℕ) :
    KokFiniteJaco.jaconian n = JacoMaximumSet.jaconian n := by
  unfold KokFiniteJaco.jaconian JacoMaximumSet.jaconian
  exact maximumLabels_congr n _ _ (kokGraph_eq n) (KokFiniteJaco.decAdj n) inferInstance

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ hleft hright
  simp only [kokOutdegree_eq] at hleft hright
  rw [kokJaconian_eq, kokOutdegree_eq]
  exact JacoMaximumSet.strict_out_singleton n hleft hright
