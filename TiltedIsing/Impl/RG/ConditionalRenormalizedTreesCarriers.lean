-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesEffectiveKernels
public import TiltedIsing.Impl.RG.ReferenceModelFinite
public import TiltedIsing.Impl.RG.InfraredCovariance
public import TiltedIsing.Impl.RG.InfraredCovarianceGramShell
public import TiltedIsing.Impl.RG.ForestFormulaTensor
public import TiltedIsing.Impl.RG.GramHadamardNode
public import TiltedIsing.Impl.RG.ShortMemoryExponents
public import TiltedIsing.Impl.RG.ShortMemoryCombinatorialBounds

import Mathlib.Tactic

/-!
# Conditional renormalized tree carriers and first internal estimates

This begins the internal route for `thm:conditional-renormalized-trees`.
The combinatorial carriers below are finite rooted trees with scale labels,
connected field clusters, and norm-admissible kernel endpoints. The finite
reference coefficients and infrared shell propagators are the concrete APIs
already defined by `ReferenceModelFinite` and `InfraredCovariance`.

## Statement — `thm:conditional-renormalized-trees`

Source: Theorem 5.17 [`thm:conditional-renormalized-trees`]. The faithful source statement
is the following (recorded here before its analytic endpoint-space and
localization interfaces are available in Lean):

> For any fixed sufficiently small ε, the bulk dimer initial data can be
> chosen with 𝔈(V₀) ≤ δ, where δ → 0 as β → ∞. In particular, after splitting
> into Fermi flavors and separating the local jets, the first-step kernels
> are admissible initial endpoints for the induction and tree bound of GMT20
> Eqs. (6.30)–(6.31), Prop. 3; the positive tree-length weight in
> `eq:bulk-small-kernel` also supplies the spatial moments needed for
> localization. The source-marked norm `eq:source-marked-norm` supplies the
> corresponding spatial moments for source endpoints, including coincident
> and repeated source marks. The free edge source is an O(ρ) input, not an
> interaction endpoint tending to zero with β.
>
> Assume δ ≤ ε and that a prescribed history, through scale j, has local
> dimensionless coefficients of modulus at most ε, with normalization
> ratios satisfying |Zₖ₊₁/Zₖ − 1| ≤ ε. Assume also the uniform shell and
> differentiated Gram bounds of `lem:infrared-covariance` for the normalized
> propagators. Then the source-free renormalized expansion and its localized
> beta functions are analytic in this history and in V₀ on a smaller
> polydisc, uniformly in j.
>
> After the engineering dimension of a root coefficient is removed, the sum
> of trees containing an initial R₀ endpoint is bounded by
> Cδ 2^(−ϑj). A marked local endpoint or propagator on scale k has the
> additional bound C2^(−ϑ(j−k)) times its dimensionless marked norm and the
> activities of the other endpoints. These estimates also hold after one
> parameter derivative, with the differentiated activity replaced by its
> derivative. Constants are independent of any cutoff on the degree or
> spatial range of V₀.

### Graph decomposition and each step's statement

* `thm:conditional-renormalized-trees#endpoint-verification`
 (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): from the first-step bulk and source-marked kernel
 bounds, verify the initial endpoint norms for every even degree and
 infrared scale; the initial remainder has norm at most Cδ and each
 localized initial endpoint gains at least one scale power, uniformly in
 degree and spatial range.
* `thm:conditional-renormalized-trees#short-memory-summation`
 (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): for all even degrees, marked scales k ≤ j, and one
 parameter derivative, internal vertices have negative scaling dimension
 and the marked tree sum has short-memory decay 2^(−ϑ(j−k)), uniformly in
 degree and spatial range.
* `thm:conditional-renormalized-trees#truncation-limit`
 (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): uniformly over degree and range truncations, pass the
 short-memory estimates to the analytic limit on smaller complex
 polydiscs, including source marks and the separate free-source endpoint.

The cited GMT estimates behind the endpoint-verification dependencies `thm:bulk-first-step`,
`eq:bulk-small-kernel`, `eq:infrared-endpoint-norm`, and
§5.4.1 [`sec:infrared-scales`] are internal proof work;
they are not hypotheses in this module.
-/

@[expose] public section

open Classical
open TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.RG

/-! ## Norm-admissible kernel endpoints -/

/-- The manuscript's ordered interaction kernel family. A field carries its
four-valued color/Fermi label and lattice position separately, as in
`W_{0,n}(α;x)`. -/
abbrev ConditionalRGOrderedKernelFamily :=
  ∀ n : ℕ, (Fin n → Fin 4) → (Fin n → ℤ × ℤ) → ℂ

/-- The source degree parameter, with its full range `0 < ε < 1`. -/
abbrev ConditionalRGDegreeParameter := {x : ℝ // 0 < x ∧ x < 1}

/-- The diameter of the positions in an ordered field tuple. -/
noncomputable def conditionalRGTupleDiameter {n : ℕ}
    (x : Fin n → ℤ × ℤ) : ℝ :=
  sSup (Set.range fun ij : Fin n × Fin n =>
    momentumNorm ((x ij.1).1 - (x ij.2).1, (x ij.1).2 - (x ij.2).2))

/-- One edge of the infrared minimum-tree weight
`sqrt(s₀ |x-y|)`. -/
noncomputable def conditionalRGScaledEdgeLength (s₀ : ℝ)
    (x y : ℤ × ℤ) : ℝ :=
  Real.sqrt (s₀ * momentumNorm (x.1 - y.1, x.2 - y.2))

/-- Spanning-tree length on the ordered field positions, counting each
undirected edge once by the order on `Fin n`. -/
noncomputable def conditionalRGPositionTreeCost {n : ℕ} (s₀ : ℝ)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ T.Adj i j then conditionalRGScaledEdgeLength s₀ (x i) (x j) else 0

/-- The source minimum spanning-tree length `ell_{s₀}(x)` on the ordered
field positions. -/
noncomputable def conditionalRGPositionTreeLength {n : ℕ} (s₀ : ℝ)
    (x : Fin n → ℤ × ℤ) : ℝ :=
  sInf {r : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧
    r = conditionalRGPositionTreeCost s₀ x T}

/-- The exact source endpoint norm `E(V₀)`. The
supremum is over the root position `x₁`; the root label and all other
labels/positions are summed. The factors are `ε⁻ⁿ s₀^(n/2−2)/(n−1)!`,
the squared diameter moment, and the exponential minimum-tree weight. -/
noncomputable def conditionalRGInfraredEndpointNorm
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x})
    (W : ConditionalRGOrderedKernelFamily) : ℝ≥0∞ :=
  ∑' n : ℕ,
    if hn : 2 ≤ n ∧ Even n then
      ENNReal.ofReal
        (Real.rpow ε.val (-(n : ℝ)) *
          Real.rpow s₀.val ((n : ℝ) / 2 - 2) /
            (Nat.factorial (n - 1) : ℝ)) *
        ⨆ root : ℤ × ℤ, ∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
          if x ⟨0, by omega⟩ = root then
            ENNReal.ofReal
              (‖W n α x‖ * (1 + s₀.val * conditionalRGTupleDiameter x) ^ 2 *
                Real.exp (2 * κ.val * conditionalRGPositionTreeLength s₀.val x))
          else 0
    else 0

/-- Ordered source kernels are alternating under simultaneous permutations
of field labels and positions. -/
structure ConditionalRGOrderedKernels where
  kernel : ConditionalRGOrderedKernelFamily
  alternating : ∀ n : ℕ, ∀ i j : Fin n, i ≠ j →
    ∀ α : Fin n → Fin 4, ∀ x : Fin n → ℤ × ℤ,
      kernel n (fun k => α (Equiv.swap i j k))
        (fun k => x (Equiv.swap i j k)) = - kernel n α x

/-- The source classes of tree endpoints at Theorem 5.17 [`thm:conditional-renormalized-trees`]. Every endpoint
is carried by its actual ordered-support kernel; `bound` certifies the
anchored absolute kernel norm, so endpoint activity is not an
independent formal weight. -/
inductive ConditionalRGEndpointRole where
  | initialRemainder
  | localCoefficient
  | propagator
  deriving DecidableEq, Repr

/-- The anchored support norm for a single first-integration coefficient,
before converting it to the full ordered infrared endpoint norm. -/
structure ConditionalRGAnchoredKernelMajorant
    (a c : {x : ℝ // 0 < x}) where
  coefficient : Finset FieldOccurrence → ℂ
  bound : ℝ≥0∞
  anchored_norm_le : anchoredKernelNorm coefficient a c ≤ bound

/-- A norm-admissible endpoint in the literal endpoint class at
Theorem 5.17 [`thm:conditional-renormalized-trees`]. Its norm is the source's full ordered norm `E`, including
the localizing diameter moment and minimum-tree weight. -/
structure ConditionalRGKernelEndpoint
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) where
  role : ConditionalRGEndpointRole
  kernels : ConditionalRGOrderedKernels
  bound : ℝ≥0∞
  endpoint_norm_le : conditionalRGInfraredEndpointNorm ε s₀ κ kernels.kernel ≤ bound

/-- A cluster is a finite nonempty field-occurrence support together with
its actual connected contraction graph. -/
structure ConditionalRGCluster where
  support : Finset FieldOccurrence
  support_nonempty : support.Nonempty
  contractionGraph : SimpleGraph {x : FieldOccurrence // x ∈ support}
  connected : contractionGraph.Connected

/-- A vertex of the Gallavotti–Nicolò hierarchy records its infrared scale,
field cluster, and the actual endpoint kernels attached to it. -/
structure ConditionalRGTreeVertex
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) where
  scale : ℕ
  cluster : ConditionalRGCluster
  endpoints : List (ConditionalRGKernelEndpoint ε s₀ κ)

/-- Finite rooted cluster trees, with an arbitrary finite family of children
at each vertex (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
inductive ConditionalRenormalizedTree
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) where
  | vertex : ConditionalRGTreeVertex ε s₀ κ →
      List (ConditionalRenormalizedTree ε s₀ κ) →
        ConditionalRenormalizedTree ε s₀ κ

/-- The scale at the root of a finite renormalized tree. -/
def ConditionalRenormalizedTree.rootScale
    {ε : ConditionalRGDegreeParameter} {s₀ κ : {x : ℝ // 0 < x}} :
      ConditionalRenormalizedTree ε s₀ κ → ℕ
  | .vertex v _ => v.scale

/-- The field cluster at the root of a finite renormalized tree. -/
def ConditionalRenormalizedTree.rootCluster
    {ε : ConditionalRGDegreeParameter} {s₀ κ : {x : ℝ // 0 < x}} :
      ConditionalRenormalizedTree ε s₀ κ → ConditionalRGCluster
  | .vertex v _ => v.cluster

/-- Root-to-leaf scale order and cluster nesting for the finite
Gallavotti–Nicolò carrier. Children are at no higher scale than their parent
and their clusters lie inside the parent's cluster. -/
def ConditionalRenormalizedTree.IsScaleNested
    {ε : ConditionalRGDegreeParameter} {s₀ κ : {x : ℝ // 0 < x}} :
      ConditionalRenormalizedTree ε s₀ κ → Prop
  | .vertex v children =>
      ∀ child ∈ children,
        child.rootScale ≤ v.scale ∧
          child.rootCluster.support ⊆ v.cluster.support ∧ child.IsScaleNested

/-- The actual first-integration coefficient is anchored-norm bounded
whenever its positive cumulant majorant has the stated bound. This
helper precedes conversion to the full source infrared endpoint norm
(Step 5 of the proof of Proposition 5.12 [`st:first-trees`]). -/
noncomputable def conditionalFirstIntegrationAnchoredMajorant_of_absoluteBound
    {I : Type*} (w : I → Finset FieldOccurrence → ℂ)
    (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞)
    (habs : ∀ x : FieldOccurrence,
      (∑' i, ∑' S : Finset FieldOccurrence,
        if x ∈ S then ENNReal.ofReal
          (‖w i S‖ * c.val^S.card * Real.exp (a.val * anchoredTreeLength S)) else 0)
        ≤ δ) : ConditionalRGAnchoredKernelMajorant a c :=
  { coefficient := firstTreeEffectiveKernel w
    bound := δ
    anchored_norm_le := firstTreeEffectiveKernel_norm_le_of_absolute_bound w a c δ habs }

/-! ## Concrete finite-cutoff and shell endpoints -/

/-- The all-order connected coefficient after the finite list of concrete
reference-model shell integrations, using the actual Berezin integrations
and local quartic interaction. -/
noncomputable def conditionalFiniteCutoffConnectedKernel
    (M : ConcreteFiniteReferenceModel) (order : ℕ) : Algebra M.n :=
  M.connectedCoefficient order

/-- In the one-shell case the finite-cutoff coefficient is the actual
connected coefficient of the concrete Gaussian integration. -/
theorem conditionalFiniteCutoffConnectedKernel_singleShell
    (M : ConcreteFiniteReferenceModel) (shells : Fin 2 → Finset ℕ)
    (hsteps : M.shellSelections = [shells]) (order : ℕ) :
    conditionalFiniteCutoffConnectedKernel M order =
      diracConnectedCoefficient (M.covariance shells)
        (diracShiftedInteraction (fun x flavor => M.index (x, flavor))) order := by
  exact M.connectedCoefficient_singleStep shells hsteps order

/-- The actual unphased infrared shell propagator at a lattice displacement
(Lemma 5.18 [`lem:infrared-covariance`]). -/
noncomputable def conditionalRGShellPropagator
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  shellCovarianceInterpolation D j flavor ((x.1 : ℝ), (x.2 : ℝ))

/-- The interpolated shell endpoint agrees with the source's lattice
covariance. -/
theorem conditionalRGShellPropagator_eq_latticeCovariance
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    conditionalRGShellPropagator D j flavor x = shellCovariance D j flavor x := by
  exact shellCovarianceInterpolation_at_lattice D j flavor x

/-- The concrete shell endpoint has the annular Gram representation
with uniform `C √s_j` vector bounds (Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem conditionalRGShellEndpoint_has_uniform_gram (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasInfraredGramRepresentation D j (shellCovariance D j flavor)
        (C * Real.sqrt (infraredScale D j)) :=
  shellCovariance_uniform_gram D

/-! ## Forest interpolation and the first determinant-tree estimate -/

/-- The actual minimum-path interpolation on a finite tree has unit Gram
vectors (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem conditionalRenormalizedTree_forest_minimumPath_gram
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (h : Sym2 V → ℝ)
    (hh : ∀ e ∈ G.edgeSet, h e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : V → EuclideanSpace ℝ V,
      (∀ i, ‖v i‖ = 1) ∧
      (∀ i j (p : G.Walk i j), p.IsPath →
        inner ℝ (v i) (v j) = forestPathMinimum h p) ∧
      (∀ i j, ¬ G.Reachable i j → inner ℝ (v i) (v j) = 0) :=
  forest_minimumPath_unitGram G hG h hh

/-- Multiplying any actual covariance Gram kernel by the forest
minimum-path interpolation preserves a Gram representation, so the
determinant of every such tree minor is bounded by the product of its
endpoint norms. This is the internal determinant step used for differentiated
trees in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem conditionalRenormalizedTree_interpolatedDeterminant_bound
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : SimpleGraph (Fin n)) (h : Sym2 (Fin n) → ℝ)
    (left right : Fin n → H) :
    ‖(Matrix.of fun i j =>
        inner ℂ (left i) (right j) * (forestInterpolation G h i j : ℂ)).det‖ ≤
      (∏ i, ‖left i‖) * ∏ j, ‖right j‖ := by
  obtain ⟨v, hinterp, hv⟩ := forestInterpolation_tensor_gram (V := Fin n) (H := H) G h
  let u : Fin n → TensorProduct ℂ H (EuclideanSpace ℂ (Fin n)) :=
    fun i => left i ⊗ₜ[ℂ] v i
  let w : Fin n → TensorProduct ℂ H (EuclideanSpace ℂ (Fin n)) :=
    fun i => right i ⊗ₜ[ℂ] v i
  have hmatrix : Matrix.of (fun i j =>
      inner ℂ (left i) (right j) * (forestInterpolation G h i j : ℂ)) =
      Matrix.of (fun i j => inner ℂ (u i) (w j)) := by
    ext i j
    exact (hinterp i j (left i) (right j)).symm
  rw [hmatrix]
  calc
    ‖(Matrix.of fun i j => inner ℂ (u i) (w j)).det‖ ≤
        (∏ i, ‖u i‖) * ∏ j, ‖w j‖ := gramHadamardNode _ u w
    _ = (∏ i, ‖left i‖) * ∏ j, ‖right j‖ := by
      simp [u, w, hv]

/-! ## The first available scaling clause -/

/-- Every nonconstant even internal vertex has scaling dimension at most
minus one (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem conditionalRenormalizedTrees_internalVertexDimension
    (f : ℕ) (hf : Even f) (hf₂ : 2 ≤ f) :
    (2 : ℝ) - (f : ℝ) / 2 - shortMemoryLocalizationGain f ≤ -1 :=
  shortMemory_internal_dimension_neg f hf hf₂

/-- The degree, branching-shape, and polynomial mark sums have a uniform
short-memory bound on every finite cutoff (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). This is the
internal numerical majorant for the renormalized-tree estimate; identifying
the actual localized RG amplitudes with its summands still requires the
scale-wise localization/rescaling recursion. -/
theorem conditionalRenormalizedTrees_combinatorialShortMemoryBound
    (r t : ℕ) (D ε : ℝ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hsmall : 4 * Real.sqrt (D ^ 2 * ε) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℕ) (d : ℕ),
      (((d : ℝ) + 1) ^ t *
        (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ)))) *
        (∑ n ∈ A, ((n : ℝ) + 1) ^ r * D ^ n *
          ∑ T ∈ shortMemorySkeletons n, ε ^ shortMemorySkeletonEndpoints T) ≤
      C * (2 : ℝ) ^ (-(shortMemoryExponent * (d : ℝ))) :=
  shortMemory_branching_degree_mark_cutoff_bound r t D ε hD hε hsmall

end TiltedIsing.Impl.RG
