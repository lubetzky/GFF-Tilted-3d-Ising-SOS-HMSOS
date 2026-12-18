-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StatementCards
public import TiltedIsing.Impl.RG.SignedLatticeReadout
public import TiltedIsing.Impl.RG.JointConvergenceCards
import Mathlib.Tactic

/-! # The on-band marked decomposition

Statements and definitions only. Nothing below is proved except two small identities
(`latticeKernelReadout_eq_sourceFamily`, `fieldDifference_succ_eq_latticeStep`); nothing is a premise
of a theorem; `Packet9MarkedBudgetCard` is not asserted anywhere.

Source: the displayed shell comparison
`eq:smooth-source-kernel-comparison` (§5.7.1 [`sec:sharp-source-flow`]) and the paragraph that defines `ΔW`
(§5.7.1 [`sec:sharp-source-flow`]); the removal of the localized one-source mass bilinear on the Fourier ball `U`
(§5.7.1 [`sec:sharp-source-flow`]); `lem:marked-source-comparison` with `eq:marked-source-convolution`
(Lemma 5.32 [`lem:marked-source-comparison`]); the telescoping at a restart and the block pruning (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]);
`lem:all-order-reference-sampling` (Lemma 5.19 [`lem:all-order-reference-sampling`]); `lem:gaussian-uv-input` and the anchored norm
with one occurrence fixed (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]).

## What the decomposition is

`ΔW_{j;n,m}` is NOT a number and not a norm of a difference of kernels. It is the difference of the
two ACTUAL signed expansions, namely the lattice signed kernel
`W^lat_{j;n,m} = coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A n α x) e`
(`Packet8NativeTrajectoryAt.latticeKernelReadout`, with the extracted scalar increment for `n = 0`)
and the continuum signed kernel `W^cont_{j;n,m}` of the plane infrared recursion, written as
`local part + finitely many groups of marked terms` on each side (§5.7.1 [`sec:sharp-source-flow`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]):

* the PURE LOCAL trees (local vertices, common reference coefficients, linear dressed lines): the
 paper identifies them as the same multilinear functional on the surviving band (Lemma 5.19 [`lem:all-order-reference-sampling`];
 the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). The field `local_sampling` states an equality of
 pairings: for annular source profiles with Fourier support in `U`, the lattice open-leg Taylor pairing
 of the local part equals the integral of the plane local density against the continuum profiles,
 with the open legs at lattice positions;
* the localized one-source mass bilinear is not removed from the kernels: `lat_decomp` decomposes
 the full lattice family. The paper removes it for sources with Fourier support in `U` after finitely
 many starting shells, by momentum conservation (§5.7.1 [`sec:sharp-source-flow`]). The
 starting shells and their nonlocal terms are part of the initial kernels, i.e.
 of the groups of scale `0`; nothing is dropped by a free parameter;
* every other term (a mark on an irrelevant endpoint, a covariance, a normalized running
 coefficient, a normalization ratio or a Gram determinant, a nonlocal opposite-flavor, multisource
 or coincident-source endpoint) is a SURVIVING MARKED GROUP, with a scale `t` and its own kernel
 (Lemma 5.32 [`lem:marked-source-comparison`], `eq:marked-source-convolution`; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]);
* `‖ΔW‖_{1,j}` is the SUM over the surviving groups of their anchored bounds in their respective
 measures: `packet9JointAnchoredNorm` for lattice groups (sums), `packet9PlaneAnchoredNorm`
 for continuum groups (integrals). The budget is `Packet9OnBandDecomposition.budget`.
* THE IDENTITY MUST SURVIVE INSERTION ABOVE A RESTART (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]: `expand each incoming
 kernel at J into its previously integrated trees ... applied before collapsing the trees at J`).
 A decomposition at one shell is therefore not a free object: the groups of shell `j + 1` that are
 `inherited` are exactly the images, under the shell-`j` Gaussian step, of the marks present at
 shell `j` (fields `lat_restart`, `plane_restart`); the others are the marks created by the step
 `j` (initial remainder at `j = 0`, then a covariance, history or density difference at scale `j`).
 The decomposition is one object for ALL shells (`Packet9OnBandDecomposition`), not one per `j`.

## Ingredients that are NOT yet Lean objects, and how the definition refers to them

(1) The continuum signed shell kernels `W^cont_{j;n,m}` of the plane infrared recursion at the
selected coupling, started from the `(M, L)`-limit of `referenceUV_torusRestoredOrderedCoefficient`
(`ReferenceUVTorusRestoredOrderedFamily.lean`) with the density coefficients `c_{r,ω}` of
`thm:sharp-source-flow` built. The definition refers to them through the structure
`Packet9PlaneSignedExpansion` (fields `kernel`, `free`, `step`, `kernel_succ`), whose fields are the
objects that must be defined; it fixes only the shape (complex measures on plane positions,
`referenceUV_torusRestoredOrderedCoefficient`'s type) and the recursion of the lattice.
(2) The position-space Gaussian step on vector measures (`step`): the plane analogue of
`sourceRGRawGaussianStep`.
(3) The marked-tree expansions of `thm:conditional-renormalized-trees` and
`lem:marked-source-comparison` for sourced trees (`CoefficientRgRawKernelEnvelope.lean`,
`CoefficientRgRawKernelSpatial.lean` list them as not done). The groups of the decomposition are
indexed by a finite set `Fin (latCount j)`, `Fin (planeCount j)`: each group stands for the analytic
sum of the trees with the same kind of mark at the same scale (the `polynomially many choices of the
marked levels` and `finite block partitions` of the proof of Proposition 5.56 [`prop:smooth-source-cumulants`] only change the constants); the
definition does not know which trees are summed; it knows only the kernel of each group, its scale,
whether it is inherited, and the identities below.
(4) The marked-tree bound of each group (`eq:marked-source-convolution`) is a PROOF obligation of
the statement, not a field.
(5) The plane anchored norm is defined here (`packet9PlaneAnchoredNorm`): the anchor and weight
conventions are listed in its docstring.

Conventions (HEURISTIC readings). (a) Plane positions are in
`ReferenceSamplingPlane` (the lattice integer coordinates embedded by `referenceLatticePoint`), the
plane diameter is Euclidean while the lattice weight uses the sup metric of `ℝ × ℝ`
(`rgIntegerDisplacement`); the two differ by a factor at most `√2` in the exponent of the weight, absorbed
by `κ` (the statement asserts the existence of SOME `κ`). (b) The plane legs carry `JetLeg` labels (color
and Taylor jet), as the lattice legs do, and the plane sources carry the edge color `r: Fin 3`
(the chirality sum with `c_{r,ω}` is inside the plane kernel), so that the lattice and plane
sampling identity is label for label. (c) The anchored cell is the unit ball about the anchor
(a unit-scale cell changes the norm by a bounded factor). (d) The degree-zero slot of the lattice
family carries the extracted scalar `T.shellSource j`, as in `latticeKernelReadout`. (e) The decomposition
is of the source-dependent field part `δ_j` and of the scalar increment, not of the constant ordinary
input, so only `m ≥ 1` is decomposed. (f) The `n = 0` slot of the shell-`j` input is NOT subject to a restart equation for the kernels
`n ≠ 0` (the inputs of degree below two are never contracted: HEURISTIC, read off
`SourceRGVacuumColorDatum.length`, `CoefficientRgSourceAction.lean`); the scalar increment of
shell `j` is an output of step `j` and its inherited marks are tied to the kernels of shell `j` by
`lat_scalar_restart` (with the lattice `sourceRGSourceOnlyIncrement`).

## KNOWN WEAKNESSES

(W1) The groups that are NOT inherited (the marks created by step `j`) are constrained only by the
two decompositions and the sampling: the kinds of mark (covariance, history, density, normalization
or Gram mark, nonlocal endpoint) are not Lean objects, so nothing forces a new group to be one of
them. A decomposition with a small budget therefore says that both actual expansions are within the
summed anchored norms of a common band-limited local part, with the inherited marks following the
step; this is implied by the source statement but is weaker in kind than `the pure local trees`.
(W2) No plane scalar restart is stated: it needs the plane analogue of `sourceRGSourceOnlyIncrement`
(a further missing ingredient). (W3) The groups are finitely many per shell and independent of the
order `m`; they bundle the block partitions of the sources and the choices of marked levels of
the proof of Proposition 5.56 [`prop:smooth-source-cumulants`], which can only lower the budget (a norm of a sum is at most the sum of the norms), so
the statement is implied by the source statement. (W4) `local_sampling` is stated for the profiles
`a_{k,i}` of the statement (annular, `packet9TransportAnnulus ε R k ⊆ U`), not for arbitrary
band-limited sources, and at the lattice leg positions. (W5) `Packet9PlaneSignedExpansion` has no tie
to the `(M, L)`-limit of `referenceUV_torusRestoredOrderedCoefficient` and `free`, `step` are
unconstrained beyond `kernel_succ`: they are the objects to be defined.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The source-dependent part of the actual signed lattice expansion at shell `j`, as ONE raw
family: for `n ≥ 1` the source-dependent field part `δ_j(A)` of the incoming kernel
(`sourceRGSourceFieldDifference`, the proof of Lemma 5.33 [`lem:source-shell-summability`]), for `n = 0` the extracted scalar increment of
the shell `T.shellSource j` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). The constant ordinary input is not included. -/
noncomputable def latticeSourceFamily (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) : SourceRGRawKernel :=
  fun n α z =>
    if n = 0 then T.shellSource j A
    else sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField j A n α z

/-- For `m ≥ 1` (or `n = 0`) the signed readout `W_{j;n,m}` is the Taylor readout of the source
family: positive Taylor order kills the constant ordinary input (`signedLatticeReadout_eq_fieldDifference`). -/
theorem latticeKernelReadout_eq_sourceFamily (T : Packet8NativeTrajectoryAt hb hx w d) (j n : ℕ)
    (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) {m : ℕ} (hm : 0 < m)
    (e : Fin m → CoefficientRgEdge) :
    T.latticeKernelReadout j n α z e =
      coefficientRgSourceTupleReadout (fun E A => T.latticeSourceFamily j E A n α z) e := by
  by_cases hn : n = 0
  · subst hn
    simp [latticeKernelReadout, signedScalarReadout, latticeSourceFamily]
  · rw [T.latticeKernelReadout_of_pos j hn, T.signedLatticeReadout_eq_fieldDifference j n α z hm e]
    simp [latticeSourceFamily, hn]

/-- The normalized Gaussian step of shell `j` on raw kernels: integration with the shell-`j` pairing
and the field normalization of the prescribed history (the operator inside
`sourceRGSourceFieldDifference`, the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
noncomputable def latticeStep (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (X : SourceRGRawKernel) : SourceRGRawKernel :=
  sourceRGRawNormalize (T.prescription.normalization j)
    (sourceRGRawGaussianStep (sourceRGPairing T.native T.shells j) X)

/-- The lattice recursion of the source-dependent field in terms of `latticeStep`: the field part
at shell `j + 1` is the step of the full input minus the step of the ordinary input. -/
theorem fieldDifference_succ_eq_latticeStep (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) :
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField (j + 1) A =
      sourceRGRawSub
        (T.latticeStep j (sourceRGRawAdd
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
          (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j A)))
        (T.latticeStep j
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value) := by
  funext n a z
  simp only [latticeStep, sourceRGSourceFieldDifference, sourceRGRawNormalize, sourceRGRawSub]
  ring

end Packet8NativeTrajectoryAt

namespace Weak51

open TiltedIsing.Impl.Transfer

/-! ### The continuum side: plane kernels, the plane anchored norm, the missing recursion -/

/-- A signed continuum kernel with `f` fermion legs and `q` sources: for each word of jet legs and
each word of edge colors of the sources, a complex measure on the plane positions of the legs and
the sources. This is the type of `referenceUV_torusRestoredOrderedCoefficient`
(`ReferenceUVTorusRestoredOrderedFamily.lean`) with the plane `ReferenceSamplingPlane` for
`ℝ × ℝ`, the leg words `JetLeg` and the edge colors `Fin 3` in place of the chirality words (the
chirality sum with `c_{r,ω}` is inside the kernel; CONVENTION (b)). -/
abbrev Packet9PlaneKernel (f q : ℕ) : Type :=
  (Fin f → JetLeg) → (Fin q → Fin 3) → VectorMeasure ((Fin f ⊕ Fin q) → ReferenceSamplingPlane) ℂ

/-- A plane state: the plane kernels of all fermion degrees `f` and source orders `q`. -/
abbrev Packet9PlaneState : Type := ∀ f q : ℕ, Packet9PlaneKernel f q

/-- **The plane anchored norm** (the continuum analogue of `packet9JointAnchoredNorm`;
`lem:gaussian-uv-input` the proof of Lemma 5.49 [`lem:gaussian-uv-input`]: `the integral in the relative field and source positions
with one occurrence fixed, with weight (1 + diam X)^2 exp(c ℓ₁(X))`, and the norm `with one
coordinate fixed` of Lemma 5.32 [`lem:marked-source-comparison`]). For each anchor `a ∈ ℤ²` the total
variation of the kernel over the set of configurations that have an occurrence (a leg or a source) in
the unit ball about `referenceLatticePoint a`, with the weight `ρ^f / f! * s^{jetWordOrder α} * exp (κ √(s · diam X))` of the joint anchored norm (the derivative
weight is that of the leg word `α` of the kernel), summed over the finitely many leg and color words. CONVENTIONS (a), (c) of the module docstring. -/
noncomputable def packet9PlaneAnchoredNorm {f q : ℕ} (K : Packet9PlaneKernel f q)
    (κ : ℝ) (ρ s : ℝ≥0) : ℝ≥0∞ :=
  ⨆ a : ℤ × ℤ, ∑ α : Fin f → JetLeg, ∑ r : Fin q → Fin 3,
    ∫⁻ X in {X : (Fin f ⊕ Fin q) → ReferenceSamplingPlane |
        ∃ i, X i ∈ Metric.ball (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm a)) 1},
      ENNReal.ofReal ((ρ : ℝ) ^ f / (f.factorial : ℝ) * (s : ℝ) ^ jetWordOrder α *
        Real.exp (κ * Real.sqrt ((s : ℝ) * Metric.diam (Set.range X)))) ∂(K α r).variation

/-- THE CONTINUUM SIGNED EXPANSION. NOT YET A LEAN OBJECT: the fields are the objects that must be
defined (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]), the structure records their shape and the
lattice-like recursion that the decomposition uses.

* `kernel j` is the source-dependent part of the plane signed kernels `W^cont_{j;n,m}` at shell `j`
  (all `n`, `m`; the degree-zero kernels are the plane scalar shells; `m ≥ 1` only is meaningful);
* `free j` is the source-free (ordinary) plane kernel entering shell `j`;
* `step j` is the normalized shell-`j` Gaussian step on plane states (position-space contraction with
  the shell propagator of the reference model, the plane analogue of `latticeStep`);
* `kernel_succ`: for `n ≠ 0` the source-dependent part at shell `j + 1` is the step of the full input
  minus the step of the ordinary input, as on the lattice
  (`fieldDifference_succ_eq_latticeStep`).

Its start `kernel 0` is the `(M, L)`-limit of `referenceUV_torusRestoredOrderedCoefficient` and
its scalar shells are the plane scalar shells `gmt20PlaneShellScalar` (`SignedReferenceShells.lean`)
when paired with profiles; neither tie is a field here (they are proof obligations of the
definition to come). -/
structure Packet9PlaneSignedExpansion where
  kernel : ℕ → Packet9PlaneState
  free : ℕ → Packet9PlaneState
  step : ℕ → Packet9PlaneState → Packet9PlaneState
  kernel_succ : ∀ (j : ℕ) (n : ℕ), n ≠ 0 → ∀ (m : ℕ) (α : Fin n → JetLeg) (r : Fin m → Fin 3),
    kernel (j + 1) n m α r =
      step j (fun f q α r => free j f q α r + kernel j f q α r) n m α r -
        step j (free j) n m α r

/-! ### The decomposition on the band `U` -/

/-- A family of source-dependent raw kernels, the type of `T.runningSourceInput j` and of a marked
lattice group. -/
abbrev Packet9LatticeFamily : Type :=
  ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → SourceRGRawKernel

/-- **The on-band marked decomposition of the two actual signed expansions** (module
docstring). For the selected trajectory `T`, the continuum expansion `W` and the Fourier ball `U`:

* groups of surviving marked terms at every shell `j`, finitely many on each side (`latCount j`,
 `planeCount j`), each with a scale `t ≤ j`, a kernel (a raw lattice family, a plane state), and a flag
 `inherited` (inside the integrated subtree) or created by the step;
* the pure local parts `latLocal j` (a lattice family) and `planeLocal j n m` (a function on plane
 positions, used as a density with respect to Lebesgue measure in `plane_decomp`; this representation is
 a choice of the structure, since Lemma 5.19 [`lem:all-order-reference-sampling`] compares values of localized trees, not densities);
* `lat_decomp`, `plane_decomp`: the two actual expansions equal local part plus the sum of the groups;
* `local_sampling`: for annular source profiles with Fourier support in `U`, the lattice open-leg
 Taylor pairing of `latLocal` equals the integral of `planeLocal` against the continuum profiles, with
 the open legs at lattice positions (the paper's identification of the pure local trees on the band:
 Lemma 5.19 [`lem:all-order-reference-sampling`]; §5.7.1 [`sec:sharp-source-flow`]);
* `lat_restart`, `plane_restart`, `lat_scalar_restart`: the identity survives insertion above a
 restart: the inherited groups at shell `j + 1` are the images of the marks at shell `j`
 under the step, `Step (ordinary + local + marks) - Step (ordinary + local)`.

NOTHING in the structure is a free real number. A structure value is a statement about two actual
kernels: the groups are constrained by `lat_decomp`, `plane_decomp` and the restart fields, and the
local parts by `local_sampling`. That field tests the sources but reads `planeLocal` at lattice leg
positions; for `n ≥ 1` these form a null set, while `plane_decomp` determines `planeLocal` only almost
everywhere, so the local parts are not pinned on `U`. `OnBandTestedDecomposition.lean` tests the legs
as well. -/
structure Packet9OnBandDecomposition
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d)
    (W : Packet9PlaneSignedExpansion) (U : Set ReferenceSamplingPlane) where
  latCount : ℕ → ℕ
  planeCount : ℕ → ℕ
  latScale : ∀ j, Fin (latCount j) → ℕ
  planeScale : ∀ j, Fin (planeCount j) → ℕ
  latInherited : ∀ j, Fin (latCount j) → Bool
  latScalarInherited : ∀ j, Fin (latCount j) → Bool
  planeInherited : ∀ j, Fin (planeCount j) → Bool
  latKernel : ∀ j, Fin (latCount j) → Packet9LatticeFamily
  planeKernel : ∀ j, Fin (planeCount j) → Packet9PlaneState
  latLocal : ℕ → Packet9LatticeFamily
  planeLocal : ℕ → ∀ n m : ℕ, (Fin n → JetLeg) → (Fin m → Fin 3) →
    ((Fin n ⊕ Fin m) → ReferenceSamplingPlane) → ℂ
  latScale_le : ∀ j τ, latScale j τ ≤ j
  planeScale_le : ∀ j τ, planeScale j τ ≤ j
  /-- The actual lattice expansion is the local part plus the groups. -/
  lat_decomp : ∀ (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
    T.latticeSourceFamily j E A = fun n α z =>
      latLocal j E A n α z + ∑ τ : Fin (latCount j), latKernel j τ E A n α z
  /-- The actual continuum expansion is the pure local density plus the groups, for `m ≥ 1`. -/
  plane_decomp : ∀ (j n m : ℕ), 1 ≤ m → ∀ (α : Fin n → JetLeg) (r : Fin m → Fin 3),
    W.kernel j n m α r =
      volume.withDensityᵥ (planeLocal j n m α r) +
        ∑ τ : Fin (planeCount j), planeKernel j τ n m α r
  /-- On the band `U`, the pure local trees agree: for the annular profiles whose Fourier support
  lies in `U`, the lattice open-leg Taylor pairing of the local part equals the integral of the plane
  local density against the continuum extension of the profiles, at the lattice leg positions. -/
  local_sampling : ∀ (j n m : ℕ), 1 ≤ m → ∀ (a : Fin m → TiltedIsing.Impl.Height.EdgeSourceProfiles) (ε R : ℝ)
      (S : ℕ × ℕ → ℝ), Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, packet9TransportAnnulus ε R k ⊆ U →
      ∀ (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ),
        packet9TaylorPairing (fun E A => latLocal j E A n α z) (packet9LatticeProfiles a k) =
          (m.factorial : ℂ) * ∑ r : Fin m → Fin 3,
            ∫ Y : Fin m → ReferenceSamplingPlane,
              planeLocal j n m α r (Sum.elim
                (fun l => referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (z l))) Y) *
                ∏ i, (((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
                  packet9ComplexProfile (a i) k (r i) ((((k : ℕ) : ℝ)⁻¹) • Y i))
  /-- RESTART, lattice, fermion degrees `n ≥ 1`: the inherited groups at shell `j + 1` sum to the
  marks of shell `j` pushed through the step. -/
  lat_restart : ∀ (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
      (n : ℕ) (_hn : n ≠ 0) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ),
    (∑ τ : Fin (latCount (j + 1)),
        if latInherited (j + 1) τ then latKernel (j + 1) τ E A n α z else 0) =
      sourceRGRawSub
        (T.latticeStep j (sourceRGRawAdd
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
          (fun n α z => latLocal j E A n α z + ∑ τ : Fin (latCount j), latKernel j τ E A n α z)))
        (T.latticeStep j (sourceRGRawAdd
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
          (latLocal j E A))) n α z
  /-- RESTART, lattice scalar (`n = 0`): the inherited scalar groups at shell `j` are the marks of
  the incoming kernels pushed through the extraction of the source-only scalar of shell `j`. -/
  lat_scalar_restart : ∀ (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
      (α : Fin 0 → JetLeg) (z : Fin 0 → ℤ × ℤ),
    (∑ τ : Fin (latCount j), if latScalarInherited j τ then latKernel j τ E A 0 α z else 0) =
      sourceRGSourceOnlyIncrement (sourceRGPairing T.native T.shells j)
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
          (fun n α z => latLocal j E A n α z + ∑ τ : Fin (latCount j), latKernel j τ E A n α z) -
        sourceRGSourceOnlyIncrement (sourceRGPairing T.native T.shells j)
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
          (latLocal j E A)
  /-- RESTART, continuum, fermion degrees `n ≥ 1`. -/
  plane_restart : ∀ (j n : ℕ), n ≠ 0 → ∀ (m : ℕ) (α : Fin n → JetLeg) (r : Fin m → Fin 3),
    (∑ τ : Fin (planeCount (j + 1)), if planeInherited (j + 1) τ then planeKernel (j + 1) τ n m α r
      else 0) =
      W.step j (fun f q α r => W.free j f q α r +
          (volume.withDensityᵥ (planeLocal j f q α r) +
            ∑ τ : Fin (planeCount j), planeKernel j τ f q α r)) n m α r -
        W.step j (fun f q α r => W.free j f q α r +
          volume.withDensityᵥ (planeLocal j f q α r)) n m α r

/-- **The remainder budget** `‖ΔW_{j;n,m}‖_{1,j}`: the sum of the anchored
bounds of the surviving marked groups, lattice sums through the joint anchored norm and integrals through
`packet9PlaneAnchoredNorm`, both at the infrared scale `s` of shell `j`, with the spatial weight `κ`
and the degree reserve `ρ`. -/
noncomputable def Packet9OnBandDecomposition.budget
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d}
    {W : Packet9PlaneSignedExpansion} {U : Set ReferenceSamplingPlane}
    (D : Packet9OnBandDecomposition T W U) (κ : ℝ) (ρ s : ℝ≥0) (j n m : ℕ) : ℝ≥0∞ :=
  (∑ τ : Fin (D.latCount j), packet9JointAnchoredNorm (D.latKernel j τ) κ ρ s n m) +
    ∑ τ : Fin (D.planeCount j), packet9PlaneAnchoredNorm (D.planeKernel j τ n m) κ ρ s

/-- **On-band kernel comparison** (eq. (5.70) [`eq:smooth-source-kernel-comparison`], §5.7.1 [`sec:sharp-source-flow`]): on the
selected trajectory `T`, with the continuum expansion `W` and the Fourier ball `U`, there are a
spatial weight `κ > 0`, a degree reserve `ρ > 0` and ONE on-band marked decomposition `D` (for all
shells, fermion degrees and source orders) such that, for every source order `m ≥ 1` there is
`C_m ≥ 0`, depending on `m` alone, with
`s_j^{n/2 + m - 2} ‖ΔW_{j;n,m}‖_{1,j} ≤ C_m 2^{-j/128}`
for every `n ≥ 2` and every shell `j`, and for `n = 0` when `m ≥ 2` (the scalar term extracted on a
single shell). Here `s_j = infraredScale T.native.shell j` and `‖ΔW‖_{1,j}` is `D.budget`. The
cold threshold (the choice of `T`) precedes `m`; `κ`, `ρ` and `D` are chosen before `m`, as the
decomposition is one object. NB. Nothing here proves `ΔW` small: the budget is the sum of anchored
norms of the SURVIVING groups; the pure local trees do not appear in it. -/
def Packet9MarkedBudgetCard
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d)
    (W : Packet9PlaneSignedExpansion) (U : Set ReferenceSamplingPlane) : Prop :=
  ∃ (κ : ℝ) (ρ : ℝ≥0), 0 < κ ∧ 0 < ρ ∧ ∃ D : Packet9OnBandDecomposition T W U,
    ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (2 ≤ n ∨ (n = 0 ∧ 2 ≤ m)) → ∀ j : ℕ,
      ENNReal.ofReal (infraredScale T.native.shell j ^ ((n : ℝ) / 2 + m - 2)) *
          D.budget κ ρ (infraredScale T.native.shell j).toNNReal j n m ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * j))

end Weak51

end TiltedIsing.Impl.RG

end
