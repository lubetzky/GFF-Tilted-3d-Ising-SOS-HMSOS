-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.OnBandDecomposition
public import TiltedIsing.Impl.RG.PlaneShellCard
import Mathlib.Tactic

/-! # TESTED on-band decomposition

Statements and definitions only. A tested variant of `Packet9OnBandDecomposition` /
`Packet9MarkedBudgetCard` of `OnBandDecomposition.lean` (only its declarations
`latticeSourceFamily`, `latticeStep`, `Packet9LatticeFamily` are used here).

STATUS. The plane signed expansion `W` enters
here ONLY as the type `Packet9PlaneTestedFunctional` of a parameter `Wtest`, so
`Packet9MarkedBudgetShape` is NOT the statement (the pin of `Wtest` is the missing object, named in the
docstring of `Packet9PlaneTestedFunctional`). Nothing here is asserted anywhere.

Source (the paper): `eq:smooth-source-kernel-comparison` and the paragraph
that defines `ΔW` (§5.7.1 [`sec:sharp-source-flow`]); the Fourier ball `U` and the mass-bilinear exclusion
(§5.7.1 [`sec:sharp-source-flow`]); the shrinking of `U` and the pure local trees (§5.7.1 [`sec:sharp-source-flow`]); the restart
(the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]); `lem:all-order-reference-sampling` (Lemma 5.19 [`lem:all-order-reference-sampling`]); `lem:marked-source-comparison`
(Lemma 5.32 [`lem:marked-source-comparison`]).

The pure local parts are identified as MULTILINEAR FUNCTIONALS with the legs and the sources
tested on the surviving band, not as a plane density read at lattice points (which are null
slices, `E2`, while `plane_decomp` pinned the density only almost everywhere, `E1`).
The sources are tested against Schwartz profiles with Fourier support in the ball `U`, the legs
against slow-field test functions with Fourier support in the ball of the quasi-particle supports
(`Packet9LegBandTest`). The plane local part and the plane groups are complex measures
(`Packet9PlaneMeasure`: a density against an arbitrary σ-finite base, so singular parts, such as
two open legs at the source vertex, are allowed). The one-source mass bilinear is NOT
removed from the kernels (`lat_decomp` is of the full family); it is removed by the TEST:
for sources with Fourier support in `U` and legs with Fourier support in the leg ball, its pairing
vanishes because the phase `e^{2iωp⁺·x}` cannot be cancelled (§5.7.1 [`sec:sharp-source-flow`]: the exclusion is
"momentum conservation" with surviving fields, not a property of kernels at fixed positions), so it
contributes `0` to the tested lattice local part and the identity of tested local parts is the
same multilinear functional on the surviving band (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).

 `U` is not a parameter: it is the ball `packet9BandBall r` about zero (in the Mathlib
frequency variable, `‖w‖ < r / 2π`) with `Packet9BandRadius`: `r < dist(2p⁺, 2πℤ²) / 4`
(§5.7.1 [`sec:sharp-source-flow`]; `dist(2p⁺, 2πℤ²) = packet9BandGap`, `packet9BandGap_eq`) and the sampling margin of
Lemma 5.19 [`lem:all-order-reference-sampling`] with one source momentum added (`8 s₀ ‖A⁻¹‖ + r < 2π`: HEURISTIC reading of
`shrinking U so that one source momentum at a bilinear vertex preserves the strict sampling margin`,
§5.7.1 [`sec:sharp-source-flow`]). The radius is chosen (`∃ r`) before the decomposition. Since the tested identities
only weaken as `r` decreases, `∃ r` is equivalent to all small `r`.

## Conventions (HEURISTIC readings)

(a) Plane kernels live in the SYMBOL coordinates of the lattice kernels (`z: Fin n → ℤ × ℤ`,
`selectedPatchFourierCoord e.1 = (e.1.1, -e.1.2)` for the edge `e`): legs are tested at `φ(z)` as
points of the plane (`referenceLatticePoint`), sources at the honeycomb point
`(X 0, - X 1)` (`packet9Reflect`) because the sampled profile reads `e.1`
(`smoothSource_latticeProfile`). Reading the legs at the symbol coordinates but the
source profile at `Y i` itself, while the anchored norm uses one cell for all positions, mixes the two charts: HEURISTIC
reading (the reflection preserves the balls
and the gap, so no radius is affected). That the kernel depends on the edge only through
`selectedPatchFourierCoord e.1` is a convention.
(b) The lattice legs of a kernel carry the Fermi character of the translation law of `JetKernel`
(`JetKernel.translate`): the slow-field test multiplies by the inverse of the per-leg character
`renormalizedLatticeCharacter P_l`, `P_l = infraredSignedMomentum α_l.1 (p ∘ infraredLabelFlavor)`,
whose sum over the legs is `jetWordMomentum` (so the tested functional is translation invariant).
The plane kernel is a kernel of slow fields (no characters). (c) The lattice test pairing sums
over all leg positions with `tsum` and the plane pairing integrates; both are junk (`0`) when not
summable resp. integrable. A group with finite anchored norm and a source profile in `𝓢` is
summable (integrable), so the junk cannot trivialize a surviving group; local parts are
constrained through the identity (`lat_decomp`, `plane_decomp`) with the actual objects. (d) The
test class is Schwartz with `HasCompactSupport (𝓕 ·)` and `tsupport (𝓕 ·)` in the closed ball of
the stated radius; the source profile is `Fin 3 → 𝓢` (edge colours), tested at scale `k = 1`
(dilations are again tests). (e) The plane scalar slot (`n = 0`) of `Wtest` is pinned to
`packet9PlaneShell` by `Packet9PlaneTestedScalarPin`.
(f) The plane restart (`plane_restart`) is NOT stated: it needs the plane Gaussian
step, the second missing object (see `Packet9PlaneTestedFunctional`). (g) `latScale`, `planeScale`
constrain nothing and are omitted.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG

namespace Weak51

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference

/-! ### The Fourier ball `U` -/

/-- `dist(2p⁺, 2πℤ²)` (§5.7.1 [`sec:sharp-source-flow`]: "the distance from `2p⁺` to `2πℤ²`"), as the torus distance
between the two zero classes `p⁺ = p 0` and `p⁻ = p 1 = -p⁺` of the adapted datum (`opposite_zeros`). -/
noncomputable def packet9BandGap (D : AdaptedInfraredCutoffData) : ℝ :=
  momentumTorusDistance (D.shell.p 0) (D.shell.p 1)

/-- The gap is the distance from `2p⁺` to the lattice `2πℤ²`. -/
theorem packet9BandGap_eq (D : AdaptedInfraredCutoffData) :
    packet9BandGap D = sInf {r : ℝ | ∃ m n : ℤ,
      r = momentumNorm (2 * (D.shell.p 0).1 - 2 * Real.pi * m,
        2 * (D.shell.p 0).2 - 2 * Real.pi * n)} := by
  unfold packet9BandGap momentumTorusDistance
  rw [D.opposite_zeros]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg]
  constructor <;> rintro ⟨m, n, h⟩ <;> refine ⟨m, n, ?_⟩ <;> rw [h] <;> congr 1 <;> ext <;>
    simp <;> ring

/-- The radius of the quasi-particle momentum supports of the lines at the starting scale:
`2 s₀ ‖A⁻¹‖` (Lemma 5.19 [`lem:all-order-reference-sampling`]: "support of radius `2 s₀ ‖A⁻¹‖`"), `s₀ = d⋆`. -/
noncomputable def packet9LegBandRadius (D : AdaptedInfraredCutoffData) : ℝ :=
  2 * D.shell.dStar.val * ‖D.A.symm.toContinuousLinearMap‖

/-- The admissible radii of `U` (§5.7.1 [`sec:sharp-source-flow`]: "radius less than one quarter of this bound"; §5.7.1 [`sec:sharp-source-flow`]:
after shrinking, so that one source momentum at a bilinear vertex preserves the strict sampling margin
`8 s₀ ‖A⁻¹‖ < 2π` of `lem:all-order-reference-sampling`: HEURISTIC reading, the margin with the source
momentum `r` added). -/
def Packet9BandRadius (D : AdaptedInfraredCutoffData) (r : ℝ) : Prop :=
  0 < r ∧ 4 * r < packet9BandGap D ∧
    8 * D.shell.dStar.val * ‖D.A.symm.toContinuousLinearMap‖ + r < 2 * Real.pi

/-- The Fourier ball `U` about zero of momentum radius `r`, in the Mathlib frequency variable `w`
(momentum `q = 2π w`, as in `packet9TransportAnnulus`). -/
def packet9BandBall (r : ℝ) : Set ReferenceSamplingPlane :=
  Metric.ball 0 (r / (2 * Real.pi))

/-- A band ball of positive radius is nonempty: `U = ∅` is not available. -/
theorem packet9BandBall_nonempty {r : ℝ} (hr : 0 < r) : (packet9BandBall r).Nonempty :=
  ⟨0, Metric.mem_ball_self (div_pos hr (by positivity))⟩

/-! ### Tested multilinear functionals -/

/-- Reflection of the second coordinate: the honeycomb coordinates of an edge `e.1` and its symbol
coordinates `selectedPatchFourierCoord e.1 = (e.1.1, -e.1.2)` differ by it (convention (a)). -/
def packet9Reflect (x : ReferenceSamplingPlane) : ReferenceSamplingPlane :=
  WithLp.toLp 2 ![x 0, -x 1]

/-- A leg test function: Schwartz with Fourier support in the closed ball of the quasi-particle
supports (momentum radius `packet9LegBandRadius D`, frequency radius divided by `2π`). -/
def Packet9LegBandTest (D : AdaptedInfraredCutoffData) (φ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Prop :=
  HasCompactSupport (𝓕 (φ : ReferenceSamplingPlane → ℂ)) ∧
    tsupport (𝓕 (φ : ReferenceSamplingPlane → ℂ)) ⊆
      Metric.closedBall 0 (packet9LegBandRadius D / (2 * Real.pi))

/-- A source test: a triple of Schwartz profiles (one per edge colour) with Fourier support in the
band ball `U` of radius `r`. -/
def Packet9SourceBandTest (r : ℝ) (a : Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ c, HasCompactSupport (𝓕 (a c : ReferenceSamplingPlane → ℂ)) ∧
    tsupport (𝓕 (a c : ReferenceSamplingPlane → ℂ)) ⊆ packet9BandBall r

/-- The slow-field weight of one leg: the inverse of the Fermi character of the leg
(`JetKernel.translate`, convention (b)). -/
noncomputable def packet9LegSlowWeight (p : Fin 2 → ℝ × ℝ) (a : JetLeg) (z : ℤ × ℤ) : ℂ :=
  (renormalizedLatticeCharacter (infraredSignedMomentum a.1 (p (infraredLabelFlavor a.1))) z)⁻¹

/-- The lattice multilinear functional of a raw source-dependent family `F` (such as
`latticeSourceFamily`) on the jet word `α`, slow-field leg tests `φ` and edge-colour source
profiles `a`: the Taylor pairing (`packet9TaylorPairing`: `m! ∑_e W(e) ∏ A_i(e_i)`) of the family
summed over the leg positions against the tests. -/
noncomputable def packet9LatticeTested (p : Fin 2 → ℝ × ℝ) (F : Packet9LatticeFamily) {n m : ℕ}
    (α : Fin n → JetLeg) (φ : Fin n → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ)) : ℂ :=
  packet9TaylorPairing
    (fun E A => ∑' z : Fin n → ℤ × ℤ, F E A n α z *
      ∏ l, (packet9LegSlowWeight p (α l) (z l) *
        φ l (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm (z l)))))
    (fun i => smoothSource_latticeProfile 1 (a i))

/-- A locally finite complex measure on `X`: a measurable density against a σ-finite base measure.
This is the type of the plane kernels: the restored ordered coefficients
`referenceUV_torusRestoredOrderedCoefficient` are finite measures on the torus cell of total
variation of order `L²`, so their plane limit is NOT a `VectorMeasure` (which has finite total
variation); and singular parts (a base supported on a coincidence set) are allowed. -/
structure Packet9PlaneMeasure (X : Type*) [MeasurableSpace X] where
  base : Measure X
  sigmaFinite : SigmaFinite base
  density : X → ℂ
  measurable_density : Measurable density

/-- A plane signed kernel with `n` legs and `m` sources: for each jet word and each word of edge
colours a complex measure on the positions of the `n` legs and the `m` sources, in the symbol
coordinates of the lattice kernels (convention (a)). -/
abbrev Packet9PlaneKernelR (n m : ℕ) : Type :=
  (Fin n → JetLeg) → (Fin m → Fin 3) →
    Packet9PlaneMeasure ((Fin n ⊕ Fin m) → ReferenceSamplingPlane)

/-- The plane multilinear functional of a plane kernel: `m! ∑_r ∫ ∏ φ_l(Y_l) ∏ a_i(r_i)(refl X_i) dK`
(the plane counterpart of `packet9LatticeTested`, with the legs at their positions and the sources
at the honeycomb points). -/
noncomputable def packet9PlaneTested {n m : ℕ} (K : Packet9PlaneKernelR n m)
    (α : Fin n → JetLeg) (φ : Fin n → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ)) : ℂ :=
  (m.factorial : ℂ) * ∑ r : Fin m → Fin 3,
    ∫ X, ((∏ l, φ l (X (Sum.inl l))) *
        ∏ i, a i (r i) (packet9Reflect (X (Sum.inr i)))) * (K α r).density X ∂(K α r).base

/-- **The plane anchored norm** of a plane kernel, for the weight (`lem:gaussian-uv-input` the proof of Lemma 5.49 [`lem:gaussian-uv-input`] and Lemma 5.32 [`lem:marked-source-comparison`]): the supremum over
the anchor `a ∈ ℤ²` of the integral, with respect to the variation `‖density‖ · base`, over the
configurations with an occurrence in the unit ball about the anchor, of the weight
`ρ^n / n! * s^{jetWordOrder α} * exp (κ √(s · diam X))`, summed over the jet and colour words. -/
noncomputable def packet9PlaneMeasureAnchoredNorm {n m : ℕ} (K : Packet9PlaneKernelR n m)
    (κ : ℝ) (ρ s : ℝ≥0) : ℝ≥0∞ :=
  ⨆ a : ℤ × ℤ, ∑ α : Fin n → JetLeg, ∑ r : Fin m → Fin 3,
    ∫⁻ X in {X : (Fin n ⊕ Fin m) → ReferenceSamplingPlane |
        ∃ i, X i ∈ Metric.ball (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm a)) 1},
      ENNReal.ofReal ((ρ : ℝ) ^ n / (n.factorial : ℝ) * (s : ℝ) ^ jetWordOrder α *
        Real.exp (κ * Real.sqrt ((s : ℝ) * Metric.diam (Set.range X)))) *
        ‖(K α r).density X‖ₑ ∂(K α r).base

/-! ### The plane tested functional (the missing object) -/

/-- **THE MISSING OBJECT.** The type of the tested plane signed expansion
`Wtest j n m α φ a` = `W^cont_{j;n,m}` of the plane infrared recursion at the selected coupling,
paired with the jet word `α`, slow-field leg tests `φ` and edge-colour source profiles `a` (the
density coefficients `c_{r,ω}` of `thm:sharp-source-flow` inside: convention (b)). It is a PARAMETER of everything below: no Lean object of this type exists, and the statement
cannot be written until one is defined. What must be defined (Lemma 5.51 [`lem:reference-terminal-tail`]):

(O1) `Wtest 0` and the open legs at shell `0`: the plane limit (`M → ∞`, then `L → ∞`) of the
restored ordered coefficients `referenceUV_torusRestoredOrderedCoefficient` at the selected
coupling, tested. These are finite measures on the torus cell of mass `≍ L²`; the limit exists as a
locally finite measure only (`Packet9PlaneMeasure`).
(O2) The plane reference Gaussian step: position-space contraction with the plane shell propagator
(inverse Fourier transform of the absorbed shell multiplier `P.shellCovariance / L²`), with the
logarithm, the field normalization `(1 + z_j)⁻¹` and the kinetic absorption of `gmt20SignedPotential`:
the plane analogue of `sourceRGRawGaussianStep` composed with `sourceRGRawNormalize`, on complex
measures with open legs and `m` sources. `gmt20SignedPotential` (`SignedReferenceShells.lean`)
is its torus Fourier-mode version, and no dictionary from the Fourier-mode algebra
(`phiMode`, `Alg (irDim c L)`) to position-space tests exists (chirality ↔ colour of `JetLeg`,
`L`-powers of the mode coefficients, jets ↔ momentum monomials, the ordered-monomial signs).
(O3) The scalar slots (`n = 0`) are the only part that has a Lean object:
`Packet9PlaneTestedScalarPin`. -/
abbrev Packet9PlaneTestedFunctional : Type :=
  ℕ → ∀ (n m : ℕ), (Fin n → JetLeg) → (Fin n → 𝓢(ReferenceSamplingPlane, ℂ)) →
    (Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ)) → ℂ

/-- The scalar slots of `Wtest` are the plane scalar shells
`ΔS_j^{ref}` of `gmt20PlaneShellScalar` (`packet9PlaneShell`) on the profiles
`J_{i,ω} = ∑_r c_{r,ω} a_{i,r}` (the density coefficients `c`, the native run of `D` at the coupling
`g`, with the ties of `Packet9TestedScalarBoundsCard`). -/
def Packet9PlaneTestedScalarPin (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (Wtest : Packet9PlaneTestedFunctional) : Prop :=
  ∀ (j m : ℕ) (a : Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ)),
    Wtest j 0 m (fun i => i.elim0) (fun i => i.elim0) a =
      packet9PlaneShell D g (fun i ω => ∑ r, c r ω • a i r) j

/-! ### The decomposition -/

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights} {d : ℝ}

/-- **The tested on-band marked decomposition** of the two actual signed expansions. `Wtest` is the tested plane expansion (the missing object), `r` the radius
of the band ball `U = packet9BandBall r`.

* surviving marked groups at every shell `j`, finitely many on each side, with `inherited` flags
 (inside the integrated subtree) or created by the step: lattice groups are raw families, plane
 groups are complex measures;
* the pure local parts `latLocal` (raw families) and `planeLocal` (complex measures, singular
 parts allowed);
* `lat_decomp`: the actual lattice expansion is the local part plus the groups (the FULL family:
 the mass bilinear is removed by the tests, not here);
* `plane_decomp`: on the band tests the tested plane expansion is the tested local part plus the
 tested groups;
* `local_sampling`: on the band tests the lattice and the plane local parts are the SAME
 multilinear functional (§5.7.1 [`sec:sharp-source-flow`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`], `lem:all-order-reference-sampling`);
* `lat_restart`, `lat_scalar_restart`: the identity survives insertion above a restart:
 the inherited lattice groups at shell `j + 1` are the images of the marks at shell `j` under the
 step. The plane restart is not stated (the plane Gaussian step is the missing object O2).

Nothing is a free real number. The decomposition is NOT a statement about a norm of `ΔW`: it is the
identity `W^lat - Wtest = ∑ lattice groups - ∑ plane groups` on the band tests, with the local parts
cancelling by `local_sampling` (`tested_eq_of_no_groups`). -/
structure Packet9OnBandDecompositionR
    (T : Packet8NativeTrajectoryAt hb hx w d) (Wtest : Packet9PlaneTestedFunctional) (r : ℝ) where
  latCount : ℕ → ℕ
  planeCount : ℕ → ℕ
  latInherited : ∀ j, Fin (latCount j) → Bool
  latScalarInherited : ∀ j, Fin (latCount j) → Bool
  latKernel : ∀ j, Fin (latCount j) → Packet9LatticeFamily
  planeKernel : ∀ j, Fin (planeCount j) → ∀ n m : ℕ, Packet9PlaneKernelR n m
  latLocal : ℕ → Packet9LatticeFamily
  planeLocal : ℕ → ∀ n m : ℕ, Packet9PlaneKernelR n m
  /-- The actual lattice expansion is the local part plus the groups. -/
  lat_decomp : ∀ (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
    T.latticeSourceFamily j E A = fun n α z =>
      latLocal j E A n α z + ∑ τ : Fin (latCount j), latKernel j τ E A n α z
  /-- On the band tests the tested plane expansion is the tested local part plus the tested groups. -/
  plane_decomp : ∀ (j n m : ℕ), 1 ≤ m → ∀ (α : Fin n → JetLeg)
      (φ : Fin n → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ)),
    (∀ l, Packet9LegBandTest T.native (φ l)) → (∀ i, Packet9SourceBandTest r (a i)) →
    Wtest j n m α φ a = packet9PlaneTested (planeLocal j n m) α φ a +
      ∑ τ : Fin (planeCount j), packet9PlaneTested (planeKernel j τ n m) α φ a
  /-- The pure local parts are the same multilinear functional on the band. -/
  local_sampling : ∀ (j n m : ℕ), 1 ≤ m → ∀ (α : Fin n → JetLeg)
      (φ : Fin n → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ)),
    (∀ l, Packet9LegBandTest T.native (φ l)) → (∀ i, Packet9SourceBandTest r (a i)) →
    packet9LatticeTested T.native.shell.p (latLocal j) α φ a =
      packet9PlaneTested (planeLocal j n m) α φ a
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
  /-- RESTART, lattice scalar (`n = 0`). -/
  lat_scalar_restart : ∀ (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
      (α : Fin 0 → JetLeg) (z : Fin 0 → ℤ × ℤ),
    (∑ τ : Fin (latCount j), if latScalarInherited j τ then latKernel j τ E A 0 α z else 0) =
      sourceRGSourceOnlyIncrement (sourceRGPairing T.native T.shells j)
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
          (fun n α z => latLocal j E A n α z + ∑ τ : Fin (latCount j), latKernel j τ E A n α z) -
        sourceRGSourceOnlyIncrement (sourceRGPairing T.native T.shells j)
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
          (latLocal j E A)

/-- **The remainder budget** `‖ΔW_{j;n,m}‖_{1,j}`: the sum of the anchored bounds
of the surviving marked groups, lattice sums through `packet9JointAnchoredNorm`) and integrals
through `packet9PlaneMeasureAnchoredNorm`, both at the scale `s` of shell `j`. -/
noncomputable def Packet9OnBandDecompositionR.budget
    {T : Packet8NativeTrajectoryAt hb hx w d} {Wtest : Packet9PlaneTestedFunctional} {r : ℝ}
    (D : Packet9OnBandDecompositionR T Wtest r) (κ : ℝ) (ρ s : ℝ≥0) (j n m : ℕ) : ℝ≥0∞ :=
  (∑ τ : Fin (D.latCount j), packet9JointAnchoredNorm (D.latKernel j τ) κ ρ s n m) +
    ∑ τ : Fin (D.planeCount j), packet9PlaneMeasureAnchoredNorm (D.planeKernel j τ n m) κ ρ s

/-- **Probe.** A decomposition without any group forces `Wtest` to be the actual
tested lattice expansion on the band tests: `Wtest = 0` with no groups
is possible only if the tested lattice expansion vanishes on the band. -/
theorem Packet9OnBandDecompositionR.tested_eq_of_no_groups
    {T : Packet8NativeTrajectoryAt hb hx w d} {Wtest : Packet9PlaneTestedFunctional} {r : ℝ}
    (D : Packet9OnBandDecompositionR T Wtest r)
    (hlat : ∀ (j : ℕ) (_ : Fin (D.latCount j)), False)
    (hpl : ∀ (j : ℕ) (_ : Fin (D.planeCount j)), False)
    (j n m : ℕ) (hm : 1 ≤ m) (α : Fin n → JetLeg) (φ : Fin n → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ))
    (hφ : ∀ l, Packet9LegBandTest T.native (φ l)) (ha : ∀ i, Packet9SourceBandTest r (a i)) :
    Wtest j n m α φ a = packet9LatticeTested T.native.shell.p (T.latticeSourceFamily j) α φ a := by
  have : IsEmpty (Fin (D.latCount j)) := ⟨fun τ => hlat j τ⟩
  have : IsEmpty (Fin (D.planeCount j)) := ⟨fun τ => hpl j τ⟩
  have hF : T.latticeSourceFamily j = D.latLocal j := by
    funext E A
    simpa using D.lat_decomp j E A
  rw [D.plane_decomp j n m hm α φ a hφ ha, hF, D.local_sampling j n m hm α φ a hφ ha]
  simp

/-- **Probe, `Wtest = 0`.** The construction (`W := 0`, no groups, the local
part equal to the actual lattice expansion) is a decomposition only if the tested lattice expansion
vanishes on every band test. Since `U = packet9BandBall r` is a nonempty ball
(`packet9BandBall_nonempty`) and not a free set, the identity `local_sampling` is a genuine
constraint; with `U = ∅` the band tests would not exist and the constraint would be void. -/
theorem Packet9OnBandDecompositionR.lattice_tested_eq_zero_of_zero_expansion
    {T : Packet8NativeTrajectoryAt hb hx w d} {r : ℝ}
    (D : Packet9OnBandDecompositionR T (fun _ _ _ _ _ _ => 0) r)
    (hlat : ∀ (j : ℕ) (_ : Fin (D.latCount j)), False)
    (hpl : ∀ (j : ℕ) (_ : Fin (D.planeCount j)), False)
    (j n m : ℕ) (hm : 1 ≤ m) (α : Fin n → JetLeg) (φ : Fin n → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → Fin 3 → 𝓢(ReferenceSamplingPlane, ℂ))
    (hφ : ∀ l, Packet9LegBandTest T.native (φ l)) (ha : ∀ i, Packet9SourceBandTest r (a i)) :
    packet9LatticeTested T.native.shell.p (T.latticeSourceFamily j) α φ a = 0 :=
  (D.tested_eq_of_no_groups hlat hpl j n m hm α φ a hφ ha).symm

/-! ### The statement shape (NOT the statement: `Wtest` is a parameter, see `Packet9PlaneTestedFunctional`) -/

/-- **The shape of the statement** (`eq:smooth-source-kernel-comparison`): there are a spatial weight `κ > 0`, a degree reserve `ρ > 0`, a band radius `r`
(`Packet9BandRadius`) and ONE tested decomposition (for all shells, fermion degrees and source
orders) such that for every source order `m ≥ 1` there is `C_m ≥ 0`, depending on `m` alone, with
`s_j^{n/2 + m - 2} ‖ΔW_{j;n,m}‖_{1,j} ≤ C_m 2^{-j/128}` for every `n ≥ 2` and every shell `j`, and
for `n = 0` when `m ≥ 2`. Here `s_j = infraredScale T.native.shell j` and `‖ΔW‖_{1,j}` is
`D.budget`. THIS IS ONLY THE SHAPE: `Wtest` is free here; with a free `Wtest` the
shape is satisfiable only if the tested lattice expansion is small on the band
(`tested_eq_of_no_groups`: the trivial construction is blocked). -/
def Packet9MarkedBudgetShape
    (T : Packet8NativeTrajectoryAt hb hx w d) (Wtest : Packet9PlaneTestedFunctional) : Prop :=
  ∃ (κ : ℝ) (ρ : ℝ≥0) (r : ℝ), 0 < κ ∧ 0 < ρ ∧ Packet9BandRadius T.native r ∧
    ∃ D : Packet9OnBandDecompositionR T Wtest r,
      ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (2 ≤ n ∨ (n = 0 ∧ 2 ≤ m)) → ∀ j : ℕ,
        ENNReal.ofReal (infraredScale T.native.shell j ^ ((n : ℝ) / 2 + m - 2)) *
            D.budget κ ρ (infraredScale T.native.shell j).toNNReal j n m ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * j))

end Weak51

end TiltedIsing.Impl.RG

end
