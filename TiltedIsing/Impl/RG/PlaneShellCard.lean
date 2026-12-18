-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SignedReferenceShells
public import TiltedIsing.Impl.RG.ChiralityDictionary
public import TiltedIsing.Impl.RG.StatementCards
public import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # The statement on the plane scalar shells of the signed reference recursion -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

/-! ### The chart alignment `s_0 = d⋆ ↔ 2⁰` and the chirality dictionary -/

theorem packet9_irCutoff_alignment (D : AdaptedInfraredCutoffData) (j : ℕ) (p : ℝ × ℝ) :
    (packet7C3Parameters D).irCutoff (packet7InitialRadius D) j p =
      GMT17Native.chartProfile
        (Real.sqrt (referenceLatticeOrientedMatrix D).det * GMT20Parameters.planeNorm p /
          infraredScale D.shell j) := by
  unfold GMT20Parameters.irCutoff
  rw [packet7C3_irProfile_eq]
  congr 1
  unfold infraredScale
  have hd : (D.shell.dStar : ℝ) ≠ 0 := D.shell.dStar.property.ne'
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

theorem packet9_infraredScale_zero (D : AdaptedInfraredCutoffData) :
    infraredScale D.shell 0 = D.shell.dStar.val := by
  simp [infraredScale]

theorem packet9_irShell_alignment (D : AdaptedInfraredCutoffData) (j : ℕ) (p : ℝ × ℝ) :
    (packet7C3Parameters D).irShell (packet7InitialRadius D) j p =
      GMT17Native.chartProfile
        (Real.sqrt (referenceLatticeOrientedMatrix D).det * GMT20Parameters.planeNorm p /
          infraredScale D.shell j) -
      GMT17Native.chartProfile
        (Real.sqrt (referenceLatticeOrientedMatrix D).det * GMT20Parameters.planeNorm p /
          infraredScale D.shell (j + 1)) := by
  unfold GMT20Parameters.irShell
  rw [packet9_irCutoff_alignment, packet9_irCutoff_alignment]

theorem packet9FlavorChirality_iff_packet7C3Chirality (D : AdaptedInfraredCutoffData)
    (f : Fin 2) :
    packet9FlavorChirality D f = true ↔
      packet7C3Chirality (referenceLatticeOrientedFlavor D f) = 1 := by
  rw [packet9FlavorChirality_eq_true_iff]
  unfold packet7C3Chirality
  by_cases h : referenceLatticeOrientedFlavor D f = 0
  · simp [h]
  · simp only [h, ite_false]
    decide

/-! ### The plane shells at the native run -/

/-- The Fourier data (at the physical momentum `k`) of the BARE density profile whose normalized
density `ρ_ω / n_ω` has the local profile `J_ω`: `Ĵ'_ω(k) = n_ω⁻¹ Ĵ_ω(k)` with
`Ĵ(k) = ∫ J(x) e^{-i k·x} dx = 𝓕 J (k / 2π)` (Mathlib's convention). `n_ω` is the initial
coefficient of the bare density of chirality `ω` (§5.7.1 [`sec:sharp-source-flow`]: "divide the bare density by
its initial coefficient `n_ω(g)`"; `Packet8ReferenceDensityHistory.density` divides by it), so that
the normalized reference density has `q_{ω,0} = 1` (§5.7.1 [`sec:sharp-source-flow`]) and the lattice density
coefficients are `Γ_{j,r;ωω} = c_{r,ω} q_{ω,j} + ⋯` (Proposition 5.50 [`thm:sharp-source-flow`]). The
Boolean chirality of `J` is the ℤˣ chirality of the native modes by `ω = true ↔ w = 1`
(`packet9FlavorChirality_iff_packet7C3Chirality`). The profile `J` is a function on the plane of
the integer coordinates of the lattice (`smoothSource_latticeProfile` samples it at
`referenceLatticePoint`), whose dual momentum is the physical momentum `k = M p` of GMT20 (the
linear dispersion `L_ω(q) = (Aq)₁ + i (Aq)₂` is `D̄_ω(q)`,
`linearDispersion_zero_eq_referenceLatticeGMT20Dispersion`): the chart is the identity here
and `Ĵ_i(𝓜 p)` of the proof of Proposition 5.50 [`thm:sharp-source-flow`] is `Ĵ_i` at `k = 𝓜 p`. The factor `d_ω/√Δ` of the proof of Proposition 5.50 [`thm:sharp-source-flow`] converts
to the model of GMTH17 and is not needed in the native model. -/
noncomputable def packet9BareProfileFourier {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (n : ℤˣ → ℂ) :
    Fin m → ℤˣ → ℝ × ℝ → ℂ :=
  fun i w k => (n w)⁻¹ * 𝓕 (J i (decide (w = 1)) : ReferenceSamplingPlane → ℂ)
    ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane))

/-- The initial outgoing coefficient `n_ω(g)` of the native bare density of chirality `w`
(`packet7C3OutgoingDensity` at `j = 0`: the raw coefficient over the field factor of the first
shell, the calibration of `packet7C3Density` and `Packet8ReferenceDensityHistory.density`). -/
noncomputable def packet9InitialDensity (D : AdaptedInfraredCutoffData) (g : ℝ) (w : ℤˣ) : ℂ :=
  packet7C3OutgoingDensity D g 0 w

/-- The plane scalar shell `ΔS_j^{ref}(J)` of the native reference run of `D` at the coupling
`g`: `gmt20PlaneShellScalar` for the native parameters `packet7C3Parameters D`, UV profile
`packet7C3UVProfile`, scale-zero radius `packet7InitialRadius D` (the transport of `d⋆`,
`packet9_irCutoff_alignment`), potential `packet7Gaussian`, coupling `g`, the normalization
sequence of the zero-source flow `gmt20NativeScalarRatios` (GMT20 (6.42), the convention of
`gmt20NativePotential` and of `packet7C3Field`: it is the source's `z^R` of the reference shells,
since the reference model absorbs the entire scalar jet at every step, the proof of Lemma 5.51 [`lem:reference-terminal-tail`]) and the bare profile data of
`packet9BareProfileFourier`. -/
noncomputable def packet9PlaneShell (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) : ℂ :=
  gmt20PlaneShellScalar (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian (g : ℂ)
    (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian (g : ℂ))
    (packet9BareProfileFourier J (packet9InitialDensity D g)) j

/-- The integrated ultraviolet scalar `S_UV^{ref}(J)` of the native reference run, with the data
of `packet9PlaneShell`. -/
noncomputable def packet9PlaneUVScalar (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : ℂ :=
  gmt20PlaneUVScalar (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian (g : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D g))

/-- The record `R` is the readout of the native run of `D` at the coupling `g`
(`packet7C3ReferenceDensityHistory` at `|g| < r`): the quartic, the field factor and the raw
density of the oriented flavor (`packet7C3Chirality (referenceLatticeOrientedFlavor D f)`). It
ties the calibration of the density coefficients `c` of `Packet8NativeSelectedDensityAt` to the
native run whose plane shells are compared. The packaged run satisfies it at `|g| < r` only given
`(packet7C3Field D g j).im = 0` (`C3NativeRun.lean`). -/
def Packet9ReferenceRunReadsNative (D : AdaptedInfraredCutoffData)
    (R : Packet8ReferenceDensityHistory D) (g : ℝ) : Prop :=
  ∀ (j : ℕ) (f : Fin 2),
    R.quartic g j = (packet7C3Quartic D g j).re ∧
    ((R.field g j).val : ℂ) = packet7C3Field D g j ∧
    R.rawDensity g j f =
      packet7C3RawDensity D g j (packet7C3Chirality (referenceLatticeOrientedFlavor D f))

/-! ### The two tested scalar bounds -/

/-- **The two tested scalar bounds at the observation scale `J` (core)**, on the plane
scalar shells of the signed reference recursion (`prop:smooth-source-cumulants`, proof,
the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]; `lem:reference-terminal-tail`, §5.7.1 [`sec:sharp-source-flow`]).

Data. `B` is the response record, `D` the native chart of the selected trajectory, `g`
the matched coupling, `c` the density coefficients `c_{r,ω}` of the selected record transported to
the plane chirality (`packet9ChiralityTransport`). The lattice side is the Taylor pairing
`packet9TaylorPairing` of the ultraviolet scalar `(B.sourceFunctional E).ultraviolet` and of the
scale terms `(B.sourceFunctional E).scaleTerm j` against the sampled profiles
`packet9LatticeProfiles a k`, whose summability is asserted. The continuum side is the plane
scalar shell `packet9PlaneShell D g (J_{i,ω} = ∑_r c_{r,ω} A_{k,i}(·, r))` of the signed reference
recursion (`L → ∞` inside, `UV` first) and the integrated ultraviolet scalar
`packet9PlaneUVScalar`. The lattice shell `j` is the step `j → j + 1` of the recursion, with
offset zero (`packet9_irShell_alignment`: both use `χ(·/s_j) - χ(·/s_{j+1})`, `s_0 = d⋆`).

Quantifiers as in Proposition 5.56 [`prop:smooth-source-cumulants`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]: for every `m ≥ 3`, annulus and seminorm bound there
are `k₀` and `C ≥ 0` such that for every annular profile list, every `k ≥ k₀` and every `J` with
`1 ≤ k s_J < 2`: the ultraviolet scalars are `≤ C k^{2-m}`, every shell `j < J` obeys
`|S_j - ΔS_j^{ref}| ≤ C (k s_j)^{2-m} 2^{-j/128}`, the sum over `j < J` is `≤ C k^{-1/128}`, and
the shells `J + ℓ` obey `≤ C 2^{-J/128} 2^{-ℓ/4}` for every `ℓ`. The bound `b = 1/128` is that of
eq. (5.79) [`eq:smooth-source-cumulants`]; eq. (5.70) [`eq:smooth-source-kernel-comparison`].

The shells `ΔS_j^{ref}` are exactly as stated in `gmt20PlaneShellScalar`; existence of the limits
and of the derivatives is part of `lem:reference-terminal-tail`, not asserted here. Where a limit
does not exist, `limUnder` returns an unspecified value (a `Classical.epsilon` choice), and
`iteratedFDeriv` returns `0` where the function is not differentiable. Every clause bounds an
expression containing `ΔS_j^{ref}` from above, so such junk can make the statement unprovable but never
vacuous. -/
def Packet9TestedScalarBoundsAt
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      ∀ _ha : Packet10UniformAnnularEdgeProfiles ε R S a, ∀ k : ℕ+, k₀ ≤ k →
        ∀ J : ℕ, 1 ≤ ((k : ℕ) : ℝ) * infraredScale D.shell J →
          ((k : ℕ) : ℝ) * infraredScale D.shell J < 2 →
        let A := packet9LatticeProfiles a k
        let Jp : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
          fun i ω => packet9TransportedSource c (a i) k ω
        let Δ : ℕ → ℂ := fun j =>
          packet9TaylorPairing (fun E => (B.sourceFunctional E).scaleTerm j) A -
            packet9PlaneShell D g Jp j
        Packet9TaylorPairingSummable (fun E => (B.sourceFunctional E).ultraviolet) A ∧
        (∀ j : ℕ, Packet9TaylorPairingSummable (fun E => (B.sourceFunctional E).scaleTerm j) A) ∧
        ‖packet9TaylorPairing (fun E => (B.sourceFunctional E).ultraviolet) A‖ ≤
          C * ((k : ℕ) : ℝ) ^ (2 - (m : ℝ)) ∧
        ‖packet9PlaneUVScalar D g Jp‖ ≤ C * ((k : ℕ) : ℝ) ^ (2 - (m : ℝ)) ∧
        (∀ j < J, ‖Δ j‖ ≤ C * (((k : ℕ) : ℝ) * infraredScale D.shell j) ^ (2 - (m : ℝ)) *
          (2 : ℝ) ^ (-(1 / 128 : ℝ) * j)) ∧
        ∑ j ∈ Finset.range J, ‖Δ j‖ ≤ C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) ∧
        ∀ l : ℕ, ‖Δ (J + l)‖ ≤ C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * (2 : ℝ) ^ (-(l : ℝ) / 4)

/-- **The statement at a selected law**, with the ties: for every cold temperature
and slope in `F.K`, the response record `B` (`Packet9ResponseIsProducer` with the
producers of the matched trajectory `T`), the record `R` and the density statement `M` at
the same member `sel.member`, `R` the readout of the native run of `T.native`
(`Packet9ReferenceRunReadsNative`), `D = T.native`, `g = R.coupling T.quarticLimit`,
`c = M.c` transported by the chirality dictionary, and `Packet9TestedScalarBoundsAt`. The selection
`sel` is a parameter: the premise must use ONE selection for both statements.

Disclosure D6. The tie `Packet9ReferenceRunReadsNative` is satisfied by the packaged
run `packet7C3ReferenceDensityHistory` at `|g| < r` only given `(packet7C3Field D g j).im = 0` for
every `j`, which is a hypothesis of the native run (`C3NativeRun.lean`), and
the density statement `M` is that of the native `R`. -/
def Packet9TestedScalarBoundsCard (F : Weak51.Family) (sel : Packet8NativeLawSelection F) :
    Prop :=
  ∀ (β : ℝ) (hβ : sel.threshold ≤ β) (hb : β ∈ (F.D.slice β).betaRange)
    (x y : ℝ) (hx : (x, y) ∈ F.K),
    ∃ B : CoefficientRgBulkSourceResponseData (sel.lawAndWeight β hβ hb x y hx).1,
      Packet9ResponseIsProducer B
        (fun E => (sel.trajectory β hβ hb x y hx).uvSource (E := E))
        (fun E j => (sel.trajectory β hβ hb x y hx).shellSource (E := E) j) ∧
      ∃ (R : Packet8ReferenceDensityHistory (sel.trajectory β hβ hb x y hx).native) (C : ℝ)
        (M : Packet8NativeSelectedDensityAt (sel.member β hβ hb x y hx) R C),
        Packet9ReferenceRunReadsNative (sel.trajectory β hβ hb x y hx).native R
          (R.coupling (sel.trajectory β hβ hb x y hx).quarticLimit) ∧
        Packet9TestedScalarBoundsAt B (sel.trajectory β hβ hb x y hx).native
          (R.coupling (sel.trajectory β hβ hb x y hx).quarticLimit)
          (packet9ChiralityTransport (sel.trajectory β hβ hb x y hx).native M.c)

end TiltedIsing.Impl.RG.Weak51
