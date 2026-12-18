-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SourceTransportComparison
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularInfraredEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
import Mathlib.Tactic

/-! # Statements for the missing infrastructure

Statements and definitions only; nothing here is proved except the one consistency identity
`packet9_cutoff_eq_band_sum`. Some of these Props are hypotheses of theorems elsewhere, such as
`packet9NativeLatticeTestedTelescope_of_sourceShellByEdgeSet`.

Source: `prop:smooth-source-cumulants` (Proposition 5.56 [`prop:smooth-source-cumulants`]) and its proof (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]; line
numbers are those of the paper),
`eq:smooth-source-kernel-comparison` (§5.7.1 [`sec:sharp-source-flow`]), `lem:marked-source-comparison`
(Lemma 5.32 [`lem:marked-source-comparison`]), `lem:reference-terminal-tail` (Lemma 5.51 [`lem:reference-terminal-tail`]).
* `Packet9SelectedLawGermCard`: the selected-law germ, quantified over the 
 `Packet8NativeLawSelection`; `Packet9ResponseIsProducer` is its trajectory-free core.
* `packet9JointAnchoredNorm`: the joint one-anchor norm of a signed lattice row.
* The two tested scalar bounds at `J` are not stated in this file. They are stated on the plane scalar shells of the signed reference recursion in
 `PlaneShellCard.lean` (`Packet9TestedScalarBoundsCard`), on the new definition
 `SignedReferenceShells.lean` (`gmt20PlaneShellScalar`). The last section of this
 file states the needed definition. Only the lattice-side helpers
 (`packet9TaylorPairing`, `Packet9TaylorPairingSummable`, `packet9LatticeProfiles`) and the
 bare-band auxiliaries remain.
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann

/-! ### The response record is the lattice producer (core) -/

/-- Core of the selected-law germ. The bulk response record `B` of a law carries exactly the given ultraviolet
scalars `uv` and scale terms `shell` of a lattice producer (Theorem 5.34 [`thm:bulk-source-functional`]); by `series_eq` of the record, its source germ `limit` on the polydisc
`‖A‖ < radius` is then the producer's `coefficientRgSourceSeriesLimit uv shell`, so this core
carries no separate `limit` conjunct. The full statement instantiates `uv := T.uvSource`,
`shell := T.shellSource` at the matched native trajectory `T` selected with the law `ν`
(Theorem 5.44 [`thm:fixed-sector-limit`]); that instance is
`Packet9SelectedLawGermCard` below. -/
def Packet9ResponseIsProducer {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    (uv : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ)
    (shell : ∀ E : Finset CoefficientRgEdge, ℕ → CoefficientRgFiniteSource E → ℂ) : Prop :=
  (∀ E, (B.sourceFunctional E).ultraviolet = uv E) ∧
  (∀ E j, (B.sourceFunctional E).scaleTerm j = shell E j)

/-- The selected-law germ (full statement). One law/weight selection `sel` (with the
matched native trajectory `T = sel.trajectory …` selected together with the law `ν`, and the
second cumulant of `ν` tied to the response pair of `T` by `sel.member`) such that, at every cold
parameter `β` above its threshold and every slope `(x, y) ∈ F.K`, the law `ν` is the prescribed
sector local limit (Theorem 5.44 [`thm:fixed-sector-limit`]) and carries ONE bulk response
record `B` (Theorem 5.34 [`thm:bulk-source-functional`], and the response bound
`eq:bulk-response-decay`, Theorem 5.34 [`thm:bulk-source-functional`]ff) whose ultraviolet scalar and shell scale terms on every finite
edge support are those of `T`, namely `T.uvSource` and `T.shellSource`. Hence, by `series_eq`, the
source germ `(B.sourceFunctional E).limit` of `B` equals `T.sourceLimit` on the polydisc
`‖A‖ < radius` of every finite edge set `E`; this is why the statement carries no separate `limit`
conjunct. The identification of the edge cumulants of `ν` with the
bulk source coefficients is the sentence `Its edge cumulants are the bulk source coefficients`
(Theorem 5.44 [`thm:fixed-sector-limit`]), carried by the fields `cumulant_eq` and `coefficient_is_source_derivative` of `B`
(`CoefficientRgBulkSourceCarrier.lean`).

This is the same `ν, T, B` at each parameter,
not a `ν, B` chosen after the torus. The statement adds no hypothesis; `Admissible F` is a
binder only. Remarks. (a) The split of the source between `S_UV` and the shell
terms is as follows: `T.uvSource` adds the connected vacuum contraction of the outer-to-native
covariance correction to the first-integration scalar (§5.5.1 [`sec:bulk-sources`];
`CommonSignedTreeTorusT3SuccessorHeightNativeMember.lean`). The germ is unaffected;
the per-shell clauses inherit this split. (b) The polydisc `‖A‖ < radius` is the
`‖A‖_∞ < ρ_F` of `thm:bulk-source-functional` (Theorem 5.34 [`thm:bulk-source-functional`]). (c) The equalities of `ultraviolet`
and `scaleTerm` hold on the whole space of sources, which is harmless. (d) The premise
must use this one `sel` for the response record and for the density statement `Packet8NativeSelectedDensityAt`
(`CommonSignedTreeTorusT3SuccessorHeightNativeMember.lean`), as `Packet8NativeLawSelection`
already does for the member. -/
def Packet9SelectedLawGermCard (F : Family) (_hF : Admissible F) : Prop :=
  ∃ sel : Packet8NativeLawSelection F,
    ∀ (β : ℝ) (hβ : sel.threshold ≤ β) (hb : β ∈ (F.D.slice β).betaRange)
      (x y : ℝ) (hx : (x, y) ∈ F.K),
      CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
        (coefficientRgSlopeMemSlice F.range hx β) (sel.lawAndWeight β hβ hb x y hx).1 ∧
      ∃ B : CoefficientRgBulkSourceResponseData (sel.lawAndWeight β hβ hb x y hx).1,
        (∀ E, (B.sourceFunctional E).ultraviolet =
          (sel.trajectory β hβ hb x y hx).uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j =
          (sel.trajectory β hβ hb x y hx).shellSource (E := E) j

/-! ### The joint one-anchor norm of a signed lattice row -/

/-- The joint one-anchor norm `‖·‖_{1,j}` (Lemma 5.32 [`lem:marked-source-comparison`],
and the weight of `eq:source-marked-norm`, Theorem 5.13 [`thm:bulk-first-step`]) of the signed rows of a source-dependent
lattice kernel family `K E A n α x` (the field part at the source `A` supported on `E`, e.g.
`fun E A => sourceRGSourceFieldDifference D shells H V₀ (δ₀ E) j A`), at fermion degree `n` and
source order `m`, scale `s = s_j = infraredScale D.shell j`, spatial weight `κ`, degree reserve `ρ`.
The reserve `ρ` and the scale `s` are `ℝ≥0`, so that `ρ, s ≥ 0` is built in (the real
`ENNReal.ofReal` would otherwise zero the terms for `ρ < 0` or `s < 0`).

The signed row is `W(α, x; e) = coefficientRgSourceTupleReadout (fun E A => K E A n α x) e`,
the Taylor coefficient `(1/m!) ∂_e` over ORDERED tuples `e` of edges (repeated edges allowed), so
the sum over ordered `e` equals the sum over multi-indices of the absolute Taylor coefficients of
`eq:source-marked-norm`. The norm is the supremum over one anchor `a ∈ ℤ²` of the sum, over
all fermion legs and positions and all source edges, of the terms whose position set contains `a`:
this is the `sup_x ∑_{(S,𝔪): x ∈ 𝒮(S,𝔪)}` of `eq:source-marked-norm`, with the sources summed
jointly with the fermions rather than held fixed (contrast `runningSourceFixedRow` ).

Conventions. (i) Fermion legs are ordered with the factor `1/n!` (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`],
`JetKernel.degreeNorm`, `JetKernelNorm.lean`); this must agree with the normalization of
the raw kernel `K`. (ii) The degree reserve is `ρ ^ n` (Lemma 5.32 [`lem:marked-source-comparison`]). (iii) The derivative weight is
`s ^ jetWordOrder α` as in `JetKernel.sectorNorm` (`JetKernelNorm.lean`). (iv) Each source
edge contributes the single point `selectedPatchFourierCoord e.1` to the support and to the
diameter, as in `sourceRGFixedMarkOutgoingWeight` (the second vertex of the edge differs by a
bounded displacement; §5.5.1 [`sec:bulk-sources`]). (v) The exponential weight `exp (κ √(s · diam))` is the whole of
the connecting weight and of the two-moment localization reserve. The source lists the localization
moments and the connecting weight separately (Lemma 5.32 [`lem:marked-source-comparison`]; Lemma 5.49 [`lem:gaussian-uv-input`]);
since `(1 + x)² ≤ C_δ e^{δ√x}`, the norm at `κ` dominates the source's norm at any `κ' < κ`. So the
consumer, when it is stated, uses SOME small `κ` (a fixed or existential `κ`, not every
`κ`), and the localization moments are measured in the units of `s_j` (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; HEURISTIC
reading, the source does not display the units). (vi) The dimensional factor `s ^ (n/2 + m - 2)` is
NOT part of the norm, it multiplies it, as in the display `eq:smooth-source-kernel-comparison`
(eq. (5.70) [`eq:smooth-source-kernel-comparison`]). (vii) The ordered tuples `e` with the Taylor coefficient `(1/m!) ∂` follow
§5.5.1 [`sec:bulk-sources`]. (ix) A plane (measure) version is NOT defined. -/
noncomputable def packet9JointAnchoredNorm
    (K : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → SourceRGRawKernel)
    (κ : ℝ) (ρ s : ℝ≥0) (n m : ℕ) : ℝ≥0∞ :=
  ⨆ a : ℤ × ℤ, ∑' (z : Fin n → JetLeg × (ℤ × ℤ)) (e : Fin m → CoefficientRgEdge),
    if a ∈ Set.range (fun k => (z k).2) ∪
        Set.range (fun k => selectedPatchFourierCoord (e k).1) then
      ENNReal.ofReal ((ρ : ℝ) ^ n / (n.factorial : ℝ) * (s : ℝ) ^ jetWordOrder (fun k => (z k).1) *
        sourceRGFixedMarkOutgoingWeight κ (s : ℝ) (fun k => (z k).2) e *
        ‖coefficientRgSourceTupleReadout
          (fun E A => K E A n (fun k => (z k).1) (fun k => (z k).2)) e‖)
    else 0

/-! ### Lattice-side and bare-band auxiliaries (the main statement itself is NOT stated)

Everything in this section is an auxiliary of the blocked statement; see the last section of this
file. The lattice side (the Taylor pairing against the lattice profiles, with summability) is
faithful to the source; the bare partial band is NOT the continuum object of the per-shell
clauses and must not be used as one. -/

/-- The signed `m`-source Taylor pairing `m! ∑_e W(e) ∏_i A_i(e_i)` of a lattice scalar family
`G` (a family of functions of the finite source on each edge set `E`) against `m` absolutely
summable edge profiles, where `W(e) = coefficientRgSourceTupleReadout G e`. For summable profiles
and an `m`-th order analytic `G` it is the mixed derivative of `G` at zero along the `A_i`,
without truncating the profiles to a finite edge set (the unmarked functionals agree only on the
Fourier support, the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]; the truncation to `F` is a separate step, the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
The sum is a `tsum`, which is junk (`0`) when it is not summable: every statement that uses this
pairing must also assert `Packet9TaylorPairingSummable`. -/
noncomputable def packet9TaylorPairing
    (G : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ) {m : ℕ}
    (A : Fin m → CoefficientRgEdge → ℂ) : ℂ :=
  (Nat.factorial m : ℂ) *
    ∑' e : Fin m → CoefficientRgEdge, coefficientRgSourceTupleReadout G e * ∏ i, A i (e i)

/-- The summability of the sum defining `packet9TaylorPairing G A`. The source asserts absolute convergence for the bulk cumulants against the lattice profiles
(`eq:bulk-response-decay` and `‖A_k‖_1 ≤ C k`, the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]); for the ultraviolet scalar and
for the individual shell scalars it is part of what a statement must assert. -/
def Packet9TaylorPairingSummable
    (G : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ) {m : ℕ}
    (A : Fin m → CoefficientRgEdge → ℂ) : Prop :=
  Summable fun e : Fin m → CoefficientRgEdge => coefficientRgSourceTupleReadout G e * ∏ i, A i (e i)

/-- The `t`-th BARE band coefficient of the actual adapted annular reference at the period `B`,
cutoff `N` and coupling `g`: the terminal coefficient of the Gaussian functional with the
covariance of the bare shells `N, N-1, …, N-t+1`, with no absorption of the kinetic jet and no
rescaling of the fields. This is the intermediate value `u t` in
`referenceLatticeHigherAnnularCutoff_eq_shellIncrements_belowGap`
(`ReferenceLatticeHigherAnnularInfraredEndpoint.lean`). Its value at `t = N` is the integrated
ultraviolet scalar; its increments `u(t+1) - u(t)` are NOT the
scalar shells of the signed reference recursion (see the last section) and must not be used as the
continuum side of any per-shell clause. -/
noncomputable def packet9ReferenceBandCoefficient
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
    (N : ℕ) (g : ℂ) (t : ℕ) : ℂ :=
  let D := referenceLatticeDatum χ B hB N
  let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
  let Y A := IsNilpotent.exp (referenceLatticeCarrierInteraction D g v) *
    referenceLatticeCarrierHigherSourceProduct D sources A
  let W (t : ℕ) A := gaussianCovarianceFunctional
    (referenceLatticeCarrierDiagonalCovariance D (fun ω k => ∑ i ∈ Finset.range t,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B)
        ((N : ℤ) - (i : ℤ)) ω k)) (Y A)
  referenceTorus_terminalCoefficient (W t) (W t ∅)

/-- The consistency identity: at a period and cutoff below the momentum gap, the actual cutoff
coefficient is the zeroth BARE band coefficient plus the sum of the bare band increments
(`referenceLatticeHigherAnnularCutoff_eq_shellIncrements_belowGap`, restated through
`packet9ReferenceBandCoefficient`). It concerns the unabsorbed partial bands only. -/
theorem packet9_cutoff_eq_band_sum
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ c > (0 : ℝ), ∀ S ∈ K, ∀ a : ℝ, 0 < a → ∀ H : ℤ,
      a * (2 : ℝ) ^ H ≤ c → ∀ N : ℕ, H ≤ (N : ℤ) →
      ∀ (hB : (a • S).det ≠ 0) (χ : ReferenceLatticeProfile) (P : GMT20WardTorusParameters)
        {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
        (g : ℂ),
        referenceLatticeHigherAnnularCutoff P χ (a • S) hB J hcompact N g =
          packet9ReferenceBandCoefficient P χ (a • S) hB J hcompact N g 0 +
            ∑ t ∈ Finset.range (((N : ℤ) - H).toNat),
              (packet9ReferenceBandCoefficient P χ (a • S) hB J hcompact N g (t + 1) -
                packet9ReferenceBandCoefficient P χ (a • S) hB J hcompact N g t) := by
  obtain ⟨c, hc, h⟩ := referenceLatticeHigherAnnularCutoff_eq_shellIncrements_belowGap K hK hdet
  exact ⟨c, hc, fun S hS a ha H hH N hN hB χ P m J hcompact g =>
    h S hS a ha H hH N hN hB χ P J hcompact g⟩

/-- The sampled lattice profile list `A_{k,i}(x,r) = k⁻¹ a_{k,i,r}(x/k)` of
`eq:smooth-edge-source` as functions on all edges. -/
noncomputable def packet9LatticeProfiles {m : ℕ} (a : Fin m → EdgeSourceProfiles) (k : ℕ+) :
    Fin m → CoefficientRgEdge → ℂ :=
  fun i e => smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k) e

/-! ### The tested scalar bounds are not stated in this file: the definition they need (in `SignedReferenceShells.lean`)

The per-shell clauses of the proof of `prop:smooth-source-cumulants` (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]) compare the lattice scale term `S_j` with the PLANE scalar shell `ΔS_j^{ref}` of
the SIGNED REFERENCE RECURSION on the profiles `J_{i,ω}` (Lemma 5.51 [`lem:reference-terminal-tail`]:
`the plane scalar shells of the signed reference recursion on these profiles`, `UV-first, then
plane`). That recursion absorbs the scalar kinetic jet at every step, including the first
(the proof of Lemma 5.51 [`lem:reference-terminal-tail`]), rescales the fields by `a_j = (1 + z^R_{j+1})⁻¹` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]) and
puts the Gaussian vacuum normalization of each shell into the scalar separately (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
Only `S_UV + ∑_j S_j` is independent of this scheme; that the
increments of the bare partial band `packet9ReferenceBandCoefficient` differ from the signed shells
as soon as `g ≠ 0` is HEURISTIC.

NO LEAN OBJECT HAD these shells (before `SignedReferenceShells.lean`). The nearest objects are:
`gmt20NativePotential` (`O4ReferenceR1Candidate.lean`), the signed
recursion for ZERO sources, on the torus `L`, with `logNormalized` (scalar part set to zero,
`GMT17TwoBlockGrassmann.lean`); `gmt20NativeSourcePotential` and `gmt20NativeRawSource`, linear in ONE zero-transfer density source, without scalar part;
`Packet8ReferenceDensityHistory` (`ReferenceDensityHistory.lean`) and
`packet7C3ReferenceDensityHistory` (`Reference/C3NativeRun.lean`), which package only
`coupling, quartic, field, rawDensity`; and `referenceLatticeHigherAnnularFormalSourceLog_succ`
(`ReferenceLatticeHigherAnnularFormalShell.lean`), a scalar-retaining formal source log for `m`
sources, but with the BARE cumulative shells and no kinetic absorption.

THE DEFINITION NEEDED. In the reference model `packet7C3Parameters D`, `D = T.native`
(`GMT20Parameters`, UV profile `packet7C3UVProfile`, IR radius `packet7InitialRadius D`), at the
matched coupling `g`, and for a list of `m` annular profiles `J: Fin m → Bool → 𝓢(ℝ², ℂ)`, a
scalar-retaining, `m`-source version of `gmt20NativePotential`, with formal source variables
`t: Fin m`, consisting of: (i) the UV step `(V_0(t), S_UV(t))`, the field-dependent part and the
scalar of `log [Z^{UV}_{L,N}(g, ∑ t_i J_i) / Z^{UV}_{L,N}(g, 0)]` integrated over the UV band
(`gmt20NativeUVCovariance`), restricted to the scale-zero modes (`gmt20NativeRestrictModes`),
`N → ∞` first (`gmt20NativeUVRestart` is its `t = 0` part; `gmt20NativeUVInsertion` is the one
zero-transfer density; the Fourier-supported profile insertions have no analogue); (ii) the shell
step `j → j + 1`, with `z_j = scalarRatio (limitLocalValues (V_j(0)))` computed from the
ZERO-source flow at `g` only, `U_j(t) = gmt20NativeShellInput P c L z_j (V_j(t))` (field rescaling
by `(1 + z_j)⁻¹` and removal of the kinetic jet), `Z_{j+1}(t) = partialWick (shellCovariance c L j
z_j) (expTrunc (substitute U_j(t)))`, `V_{j+1}(t) = logNormalized Z_{j+1}(t)` and the SCALAR SHELL
`ΔS_j(t)` = the field-free part of `log Z_{j+1}(t)` less the scalar part of `U_j(t)` (the Gaussian
vacuum normalization of the shell); (iii) `ΔS_j^{ref}(J) = lim_{L → ∞} ∂_{t_1} ⋯ ∂_{t_m} ΔS_j(t)`
at `t = 0` (UV first, then plane), and the integrated UV scalar `S_UV^{ref}(J) = lim_{L → ∞}
∂_{t_1} ⋯ ∂_{t_m} S_UV(t)` at `t = 0`.

WHAT THE TESTED SCALAR BOUNDS SAY, AND THEIR TIES. (a) The lattice side is the Taylor pairing of `T.shellSource j`,
`(B.sourceFunctional E).scaleTerm j` and `(B.sourceFunctional E).ultraviolet` against
`packet9LatticeProfiles a k`, with `Packet9TaylorPairingSummable` asserted for each. (b) `D` is
`T.native`, `T = sel.trajectory β hβ hb x y hx`; `g = R.coupling T.quarticLimit` and
`c = dens.c` for the SAME `R: Packet8ReferenceDensityHistory T.native` and the density statement
`dens: Packet8NativeSelectedDensityAt (sel.member …) R C` (`CommonSignedTreeTorusT3SuccessorHeightNativeMember.lean`), which carries `c: Fin 3 → Fin 2 → ℂ`
while `packet9TransportedSource` takes `c: Fin 3 → Bool → ℂ`; the chirality convention
`Fin 2 ↔ Bool` is DONE, read off the dictionary (`referenceLatticeOrientedFlavor`,
`referenceLatticeFlavorChirality`) in `ChiralityDictionary.lean` and
`packet9FlavorChirality_iff_packet7C3Chirality` (`PlaneShellCard.lean`; the plane's black role
is the lattice's white label); `B` is the response record
at the same `(β, slope)`. The Ward parameters of the reference run are
`R.wardParameters T.quarticLimit` and its profile is `T.native.shell.referenceLatticeProfile`
(`CommonSignedTreeTorusT3SuccessorHeightCovarianceStatement.lean`). (c) The chart alignment
`s_0 = d⋆ ↔ 2⁰` is DONE with offset `0` (the lattice shell `j` at `infraredScale D.shell j =
d⋆ / 2^j` against the reference shell `h = -j`; `packet7C3_irProfile_eq` puts `d⋆` into the IR
radius): `packet9_irCutoff_alignment`, `packet9_infraredScale_zero`, `packet9_irShell_alignment`
(`PlaneShellCard.lean`), and the shell index `j` of `T.shellSource j` is the step `j → j + 1`
of the reference recursion. Not compiled: the identity of the native cutoff with
`adaptedInfraredShellCutoff`. (d) The tori: the per-shell bounds of the
source concern PLANE shells (`UV-first, then plane`), so `L → ∞` is inside the definition of
`ΔS_j^{ref}`; the passage to finite `(L, M)` is the separate paragraph the proof of Proposition 5.56 [`prop:smooth-source-cumulants`], i.e.
`Packet9FiniteCutoffSignedDensity`. If `L → ∞` is to be stated, the tori are
`√(V i) • Sh i` with `Sh i` in a compact set of unit-volume shapes and `V i → ∞` (as in
`packet9_largeScaleComparison_of_finiteCutoffSignedDensity`). (e) Summability of both pairings and
the bounds `1 ≤ k s_J < 2`, `j < J`, `m ≥ 3`, `b = 1/128`, `2^{-ℓ/4}`. -/

end TiltedIsing.Impl.RG.Weak51
