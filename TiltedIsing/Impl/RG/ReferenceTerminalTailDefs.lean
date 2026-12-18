-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PlaneShellCard
import Mathlib.Tactic

/-! # `lem:reference-terminal-tail`: the finite-cutoff objects (definitions only)

Statement layer for `lem:reference-terminal-tail` (Lemma 5.51 [`lem:reference-terminal-tail`], the proof of Lemma 5.51 [`lem:reference-terminal-tail`]), written
at the concrete objects (`PlaneShellCard.lean`: `packet9PlaneShell`,
`packet9PlaneUVScalar`; `SignedReferenceShells.lean`: `gmt20SignedUVPotential`,
`gmt20SignedShellScalar`, `gmt20SignedUVScalar`). NO proof is attempted here; the statement
itself is in `ReferenceTerminalTail.lean`.

## What this file adds

* The FULL finite-cutoff partition value `Z_{L,M}(g, ∑_i t_i J_i)` of §5.7.1 [`sec:sharp-source-flow`]
 (`gmt20SignedFinitePartition`), the Gaussian expectation over ALL modes of the torus of period
 `L` with ultraviolet cutoff `M = N` of the exponential of the vertex plus the source term. The
 covariance is the cutoff `χ(2^{-N}|·|)` alone, `L² χ / D̄_ω` (GMT20 (4.3), `gmt20NativeUVCovariance`
 without the subtracted scale-zero cutoff). The Gaussian vacuum normalization is not included
 (`partialWick` is normalized); it is a source-independent constant and drops out of every
 `Z(g,t)/Z(g,0)`.
* The mixed derivative `K_{m,L,M}(g; J)` of `log[Z_{L,M}(g, ∑ t_i J_i)/Z_{L,M}(g, 0)]` at `t = 0`
 (`gmt20FiniteCutoffCumulant`; §5.7.1 [`sec:sharp-source-flow`]) and its UV-first limit
 (`gmt20UVFirstCumulant`: `N → ∞` at fixed period, Lemma 5.51 [`lem:reference-terminal-tail`]).
* The finite-period objects of the plane definitions, the data of `packet9PlaneShell` and
 `packet9PlaneUVScalar` before `L → ∞` (`packet9ShellScalarFun`, `packet9ShellScalarAt`,
 `packet9UVScalarFun`, `packet9UVScalarAt`), each tied to the definition by `rfl`.
* The complex-coupling plane shell of the last sentence of the lemma (Lemma 5.51 [`lem:reference-terminal-tail`]),
 `packet9PlaneShellC`, with the BARE profile data (the normalization `n_ω ≡ 1`): `n_ω(g)` of
 `packet9InitialDensity` is a function of the real coupling only.
* The norms of the lemma: the periodization `J_L` on the square torus of side `L` of the profile
 coordinates (§5.7.1 [`sec:sharp-source-flow`]; the chart is the identity, `packet9BareProfileFourier`), its `L¹` norm on a
 fundamental square and its supremum, and the same norms on `ℝ²` (eq. (5.71) [`eq:tested-reference-tail`]); the unit
 convention `packet9TorusSize` (see below).

## Conventions (HEURISTIC readings)

(a) *Torus size.* The source puts the first infrared cutoff at one by a fixed change of length units
(§5.7.1 [`sec:sharp-source-flow`]) and uses tori with `L ≥ 8` (Lemma 5.49 [`lem:gaussian-uv-input`]). In the native chart the plateau of the
scale-`j` cutoff has radius `s_j / √Δ` in determinant-one adapted momenta (`packet9_irCutoff_alignment`;
`packet7InitialRadius`), so the dimensionless size of the torus at scale `j` is
`L s_j / √Δ` (`packet9TorusSize`); the source's `L` is `packet9TorusSize D L 0` and "`L s_H` larger
than a fixed constant" is `c₀ ≤ packet9TorusSize D L H`.
(b) *Profile data.* The profile list `J: Fin m → Bool → 𝓢(ℝ², ℂ)` is chirality labelled, as in
`packet9PlaneShell`; its Fourier data on the torus are `packet9BareProfileFourier J n` (the
modes of the periodization, `gmt20NativeProfileInsertion`).
(c) *Norms.* The norm of the chirality-labelled profile `J_i = (J_{i,ω})_ω` is the sum over `ω`
of the `L¹` plus supremum norms; any other fixed combination changes only `C_m` (two chiralities).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock

/-! ### The full finite-cutoff partition value -/

/-- The covariance of the full model on the torus of period `L` with ultraviolet cutoff `N`:
`L² χ(2^{-N}|M⁻¹k|) / D̄_ω(k)` on the antiperiodic modes, GMT20 (4.3), with no infrared cutoff
(`gmt20NativeUVCovariance` minus its subtraction of the scale-zero covariance (6.6)). On a finite
torus there is no zero mode, so no infrared regularization is needed. -/
noncomputable def gmt20NativeFullCovariance (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) : Fin (irDim (gmt20NativeUVRadius N) L) → ℂ :=
  fun i =>
    let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
    let n := a.1.val
    (L : ℂ) ^ 2 * (χUV.cutoff P L N n : ℂ) / P.dispersion a.2 (P.modeMomentum L n)

/-- The finite-cutoff normalization `Z_{L,M}(g, 0)` of Lemma 5.51 [`lem:reference-terminal-tail`], `M = N`: the Gaussian
(vacuum-normalized) expectation over all modes of the torus of period `L` with cutoff `N` of the
exponential of the vertex `gmt20NativeUVVertex` (the interaction of GMT20 (4.11)--(4.12) with
coupling `u`). -/
noncomputable def gmt20FinitePartition (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (u : ℂ) (L : ℝ) (N : ℤ) : ℂ :=
  scalarPart (partialWick (gmt20NativeFullCovariance P χUV L N)
    (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N))))

/-- The sourced finite-cutoff partition value `Z_{L,M}(g, ∑_i t_i J_i)` of §5.7.1 [`sec:sharp-source-flow`]
(`M = N`): the same Gaussian expectation of the exponential of the vertex plus the source term
`gmt20SignedUVSourceTerm` of the periodized profiles (the source term is the Fourier form of
`∑_i t_i ∫_Λ J_i ρ`, `gmt20NativeProfileInsertion`). Identical profiles are allowed (§5.7.1 [`sec:sharp-source-flow`]). -/
noncomputable def gmt20SignedFinitePartition (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (N : ℤ) (t : Fin m → ℂ) : ℂ :=
  scalarPart (partialWick (gmt20NativeFullCovariance P χUV L N)
    (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N +
      gmt20SignedUVSourceTerm P χUV L N Jhat t))))

/-- At `t = 0` the sourced partition value is the unsourced one. -/
theorem gmt20SignedFinitePartition_zero (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (N : ℤ) :
    gmt20SignedFinitePartition P χUV v u Jhat L N 0 = gmt20FinitePartition P χUV v u L N := by
  simp [gmt20SignedFinitePartition, gmt20FinitePartition, gmt20SignedUVSourceTerm_zero]

/-- The finite-cutoff cumulant `K_{m,L,M}(g; J)` of §5.7.1 [`sec:sharp-source-flow`] (`M = N`): the mixed
derivative at `t = 0` of `log [Z_{L,M}(g, ∑_i t_i J_i) / Z_{L,M}(g, 0)]`. The logarithm is that of
a function equal to `1` at `t = 0`, as in `gmt20SignedUVScalar`. -/
noncomputable def gmt20FiniteCutoffCumulant (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (N : ℤ) : ℂ :=
  gmt20MixedDerivative fun t : Fin m → ℂ =>
    Complex.log (gmt20SignedFinitePartition P χUV v u Jhat L N t /
      gmt20SignedFinitePartition P χUV v u Jhat L N 0)

/-- The UV-first limit of `K_{m,L,M}`: `N → ∞` at fixed period (Lemma 5.51 [`lem:reference-terminal-tail`]: "UV-first, then
plane"). It is the value of `limUnder`; its existence is asserted separately in the statement. -/
noncomputable def gmt20UVFirstCumulant (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) : ℂ :=
  limUnder atTop fun N : ℤ => gmt20FiniteCutoffCumulant P χUV v u Jhat L N

/-- Sanity check of the normalization: at zero coupling the vertex vanishes and the
Gaussian-normalized partition value is `1`, so clause 1 of `lem:reference-terminal-tail` holds
at `g = 0`. -/
theorem gmt20FinitePartition_zero_coupling (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (L : ℝ) (N : ℤ) :
    gmt20FinitePartition P χUV v 0 L N = 1 := by
  simp [gmt20FinitePartition, gmt20NativeUVVertex, expTrunc_zero, partialWick_one, scalarPart_one]

end TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

/-! ### The torus size and the finite-period objects -/

/-- The dimensionless size of the torus of period `L` at scale `j`: `L s_j / √Δ`, where
`s_j = infraredScale D.shell j` and `Δ` is the determinant of the oriented dispersion (the plateau
of the scale-`j` cutoff has radius `s_j / √Δ` in the determinant-one adapted momenta of the native
chart, `packet9_irCutoff_alignment`). At `j = 0` this is the torus side `L` in the length units
that put the first infrared cutoff at one (§5.7.1 [`sec:sharp-source-flow`]), in which `L ≥ 8` (Lemma 5.49 [`lem:gaussian-uv-input`]). -/
noncomputable def packet9TorusSize (D : AdaptedInfraredCutoffData) (L : ℝ) (j : ℕ) : ℝ :=
  L * infraredScale D.shell j / Real.sqrt (referenceLatticeOrientedMatrix D).det

/-- The finite-period scalar shell function `t ↦ ΔS_j(t)` of the run at the coupling `g` with
the profile data of `packet9PlaneShell` (same arguments as `packet9PlaneShell`). -/
noncomputable def packet9ShellScalarFun (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) :
    (Fin m → ℂ) → ℂ :=
  fun t => gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian (g : ℂ)
    (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian (g : ℂ))
    (packet9BareProfileFourier J (packet9InitialDensity D g)) j L t

/-- The finite-period scalar UV function `t ↦ S_UV(t)` of the run (same arguments as
`packet9PlaneUVScalar`). -/
noncomputable def packet9UVScalarFun (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) : (Fin m → ℂ) → ℂ :=
  fun t => gmt20SignedUVScalar (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian (g : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D g)) L t

/-- The mixed derivative at `t = 0` of the shell function on the torus of period `L`: the quantity
whose `L → ∞` limit is `packet9PlaneShell`. -/
noncomputable def packet9ShellScalarAt (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) : ℂ :=
  gmt20MixedDerivative (packet9ShellScalarFun D g J j L)

/-- The mixed derivative at `t = 0` of the UV scalar function on the torus of period `L`: the
quantity whose `L → ∞` limit is `packet9PlaneUVScalar`. -/
noncomputable def packet9UVScalarAt (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) : ℂ :=
  gmt20MixedDerivative (packet9UVScalarFun D g J L)

/-- `packet9PlaneShell` is the `L → ∞` value (`limUnder`) of `packet9ShellScalarAt`. -/
theorem packet9PlaneShell_eq_limUnder (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) :
    packet9PlaneShell D g J j = limUnder atTop (packet9ShellScalarAt D g J j) := rfl

/-- `packet9PlaneUVScalar` is the `L → ∞` value (`limUnder`) of `packet9UVScalarAt`. -/
theorem packet9PlaneUVScalar_eq_limUnder (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    packet9PlaneUVScalar D g J = limUnder atTop (packet9UVScalarAt D g J) := rfl

/-- The finite-cutoff cumulant `K_{m,L,N}(g; J)` with the profile data of `packet9PlaneShell`:
the potential `packet7Gaussian`, the UV profile `packet7C3UVProfile`, the native parameters
`packet7C3Parameters D`, coupling `g`. -/
noncomputable def packet9FiniteCumulant (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (N : ℤ) : ℂ :=
  gmt20FiniteCutoffCumulant (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian (g : ℂ)
    (packet9BareProfileFourier J (packet9InitialDensity D g)) L N

/-- The UV-first limit `lim_{N→∞} K_{m,L,N}(g; J)` (`limUnder`). -/
noncomputable def packet9UVFirstCumulant (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) : ℂ :=
  gmt20UVFirstCumulant (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian (g : ℂ)
    (packet9BareProfileFourier J (packet9InitialDensity D g)) L

/-- The finite-cutoff normalization `Z_{L,M}(g, 0)` of the native reference model of `D`. -/
noncomputable def packet9FinitePartition (D : AdaptedInfraredCutoffData) (g : ℝ) (L : ℝ)
    (N : ℤ) : ℂ :=
  gmt20FinitePartition (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian (g : ℂ) L N

/-! ### The complex-coupling plane shell (Lemma 5.51 [`lem:reference-terminal-tail`]) -/

/-- The plane scalar shell `ΔS_j^{ref}` at a COMPLEX coupling `g`, for the BARE profile data
(`n_ω ≡ 1`: `packet9InitialDensity` is a function of the real coupling only). Same definition as
`packet9PlaneShell` otherwise: `gmt20PlaneShellScalar` with `u = g` and the normalization sequence
`gmt20NativeScalarRatios` at `g`. -/
noncomputable def packet9PlaneShellC (D : AdaptedInfraredCutoffData) (g : ℂ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) : ℂ :=
  gmt20PlaneShellScalar (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian g
    (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian g)
    (packet9BareProfileFourier J (fun _ => 1)) j

/-- The mixed derivative at `t = 0` of the shell function on the torus of period `L` at a complex
coupling and bare profile data: the quantity whose `L → ∞` limit is `packet9PlaneShellC`. -/
noncomputable def packet9ShellScalarAtC (D : AdaptedInfraredCutoffData) (g : ℂ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) : ℂ :=
  gmt20MixedDerivative fun t => gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g
    (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian g)
    (packet9BareProfileFourier J (fun _ => 1)) j L t

/-- `packet9PlaneShellC` is the `L → ∞` value (`limUnder`) of `packet9ShellScalarAtC`. -/
theorem packet9PlaneShellC_eq_limUnder (D : AdaptedInfraredCutoffData) (g : ℂ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) :
    packet9PlaneShellC D g J j = limUnder atTop (packet9ShellScalarAtC D g J j) := rfl

/-! ### Profiles and their norms (eq. (5.71) [`eq:tested-reference-tail`]) -/

/-- The profile with the density normalization `n_ω(g)` divided out: `Ĵ'_ω = n_ω⁻¹ Ĵ_ω`, the
profile whose Fourier data are those of `packet9BareProfileFourier J (packet9InitialDensity D g)`.
The source's profile list `J_i` of the lemma is this one when the lemma is applied through
`packet9PlaneShell`. -/
noncomputable def packet9NormalizedProfiles (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
  fun i ω => (packet9InitialDensity D g (if ω then 1 else -1))⁻¹ • J i ω

/-- The periodization `J_L(x) = ∑_{n ∈ ℤ²} J(x + L n)` of a profile on the square torus of side `L`
(§5.7.1 [`sec:sharp-source-flow`]: "periodize each profile on the adapted torus"; the chart is the identity,
`packet9BareProfileFourier`). -/
noncomputable def packet9Periodize (L : ℝ) (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (x : ReferenceSamplingPlane) : ℂ :=
  ∑' n : ℤ × ℤ, f (x + (WithLp.toLp 2 ![(n.1 : ℝ) * L, (n.2 : ℝ) * L] : ReferenceSamplingPlane))

/-- The fundamental square `[0, L)²` of the torus of side `L`. -/
def packet9TorusSquare (L : ℝ) : Set ReferenceSamplingPlane :=
  {x | ∀ i, 0 ≤ x i ∧ x i < L}

/-- `‖J_L‖₁`, the `L¹` norm of the periodization on the torus of side `L`. -/
noncomputable def packet9PeriodizedL1 (L : ℝ) (f : 𝓢(ReferenceSamplingPlane, ℂ)) : ℝ :=
  ∫ x in packet9TorusSquare L, ‖packet9Periodize L f x‖

/-- `‖J_L‖_∞`, the supremum of the periodization (finite for a Schwartz profile). -/
noncomputable def packet9PeriodizedSup (L : ℝ) (f : 𝓢(ReferenceSamplingPlane, ℂ)) : ℝ :=
  ⨆ x, ‖packet9Periodize L f x‖

/-- `‖J‖₁`, the `L¹` norm on `ℝ²`. -/
noncomputable def packet9PlaneL1 (f : 𝓢(ReferenceSamplingPlane, ℂ)) : ℝ :=
  ∫ x, ‖f x‖

/-- `‖J‖_∞`, the supremum norm on `ℝ²`. -/
noncomputable def packet9PlaneSup (f : 𝓢(ReferenceSamplingPlane, ℂ)) : ℝ :=
  ⨆ x, ‖f x‖

/-- The product `∏_i (‖J_i‖₁ + ‖J_i‖_∞)` of the lemma, the norm of the chirality-labelled profile
`J_i` being the sum over `ω` of the two norms (convention (c) of the module docstring), for the
pair of norms `(n₁, nSup)`. -/
noncomputable def packet9ProfileNormProduct {m : ℕ}
    (n₁ nSup : 𝓢(ReferenceSamplingPlane, ℂ) → ℝ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    ℝ :=
  ∏ i, ∑ ω, (n₁ (J i ω) + nSup (J i ω))

/-- The Fourier transforms (at the physical momentum `k`, convention of
`packet9BareProfileFourier`) of all components of the profile list vanish outside the disc of
radius `r`: the Fourier support of the profiles lies in the small momentum ball `U` of radius `r`
(Lemma 5.51 [`lem:reference-terminal-tail`]). -/
def Packet9FourierSupportedIn (r : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ (i : Fin m) (ω : Bool) (k : ℝ × ℝ), r ≤ GMT20Parameters.planeNorm k →
    𝓕 (J i ω : ReferenceSamplingPlane → ℂ)
      ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane)) = 0

end TiltedIsing.Impl.RG.Weak51
