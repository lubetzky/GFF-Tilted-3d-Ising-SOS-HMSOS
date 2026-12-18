-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import Mathlib.Tactic

/-! # `lem:reference-terminal-tail` (Lemma 5.51 [`lem:reference-terminal-tail`]): the statement only. Nothing here is proved except the unfolding lemmas listed below. The files
`ReferenceTerminalTailDefs.lean`, `ReferenceTerminalTail.lean` and
`ReferenceTerminalTailClause.lean` are imported.

## What is required and where each item is

* **Torus norms.** The adapted lattice `Λ_L = (Mᵀ)⁻¹ L ℤ²`, its fundamental domain,
 the periodization over it and the norms on it, with the lemma that the Fourier coefficients of the
 periodization are the data entering `gmt20NativeProfileInsertion`, are in
 `ReferenceTerminalTailAdapted.lean`. The tail clause of this file is stated on the plane only
 (`Packet9TerminalPlaneTail`), so no statement of this file uses a torus norm.
* **Ultraviolet convergence off `U`.** The analyticity `Packet9SourceAnalytic` of the source
 functions is split into its shell half
 (`Packet9ShellAnalytic`, asserted for every Schwartz list with `m ≥ 3`:
 `Packet9TerminalShellAnalytic`) and its ultraviolet half (`Packet9UVAnalytic`, asserted only for
 lists with Fourier support in the disc of radius `r ≤ r₀`, inside `Packet9InfraredSumAt`). For
 `m ≥ 3` and general Schwartz lists there are two readings, stated here as two
 separate Props that plug into the same clauses 1, 3, 4:
 - variant (ii) `Packet9TerminalUVOnU` (restricting `m ≥ 3` to `U`): the
 ultraviolet-complete conclusion `Packet9InfraredSumAt` for every `m ≥ 2` and every list with
 Fourier support in the disc of radius `r ≤ r₀` (`r₀` depending on `m`, independent of `g`);
 nothing is asserted about the ultraviolet scalar of a general Schwartz list.
 Assembled: `Packet9ReferenceTerminalTailU`.
 - variant (i) `Packet9TerminalUVDerivFirst` (differentiating first): for `m ≥ 3`
 and every Schwartz list, with the ultraviolet object that differentiates BEFORE the limit
 `N → ∞`: `packet9PlaneUVScalarDF = lim_L lim_N ∂_{t_1}⋯∂_{t_m} log[Z^{UV}_{L,N}(t)/Z^{UV}_{L,N}(0)]`
 (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]), identity `Packet9InfraredSumDFAt`; for `m = 2` the original conclusion
 `Packet9InfraredSumAt` on `U` (one `r₀`, as in `Packet9TerminalLimitIdentity`).
 Assembled: `Packet9ReferenceTerminalTailDF`.
 Which one the clause needs is proved in `ReferenceTerminalTailRepairedClause.lean`:
 `packet9TerminalTailClause_of_tailU` (variant (ii) suffices), and for variant (i) the exact
 missing piece is the ultraviolet analyticity of the four-source function on `U`
 (`packet9TerminalTailClause_of_tailDF_of_uvAnalytic`).
* **Plane tail.** The tail clause is the plane tail `Packet9TerminalPlaneTail`: shell limits for
 every Schwartz list with `m ≥ 2` and the plane form of the bound eq. (5.71)
 [`eq:tested-reference-tail`] on the tail of the plane shells (Lemma 5.51
 [`lem:reference-terminal-tail`]). The finite-torus form of the tail (`Packet9UVFirstLimit`, the
 difference `K_L - (S_UV,L + ∑_{j<H} ΔS_{j,L})` with the stop `c₀`, and the torus norms) is not part
 of this clause; see the docstring of `Packet9TerminalPlaneTail`. The plane conjuncts contain no
 ultraviolet scalar, so they are stated for every Schwartz list.
* **Complex coupling.** `Packet9TerminalDiscAnchored` adds to clause 4
 (`Packet9TerminalDisc`) the shell analyticity of `Packet9ShellAnalytic` at complex coupling with bare data (Lemma 5.49 [`lem:gaussian-uv-input`],
 the `γ^r` majorant is analytic in `u`) and per-shell holomorphy in `g` on the disc, read from
 the proof of Lemma 5.51 [`lem:reference-terminal-tail`] ("the common disc of the shell expansions"). The real-`g` link
 `packet9PlaneShell D g J = packet9PlaneShellC D g (packet9NormalizedProfiles D g J)` is PROVEN
 by unfolding (`packet9PlaneShell_eq_planeShellC_normalized`, no hypothesis), with the form under `n_ω(g) ≠ 0` (`packet9PlaneShellC_eq_planeShell_of_ne_zero`).

## Conventions

The statements use the following conventions, which are readings of Lemma 5.51
[`lem:reference-terminal-tail`]: `M = N`, `N ≥ 0`, torus size `L s_j/√Δ` (`packet9TorusSize`, `≥ 8`
at `j = 0`), one `g₀` for all clauses and all `m` (§5.7.1 [`sec:sharp-source-flow`]), `r₀` before `g`,
constants `C_m` depending on `D`, and the tail for `m ≥ 2` only.
The finite-`L` identity `K_L = S_UV,L + ∑_j ΔS_{j,L}` is not assumed anywhere; it enters only through
the limit identities `Packet9InfraredSumIdentity` and `Packet9InfraredSumDFAt`, which are
conclusions of the statements here. Whether the finite-`L` identity holds exactly with the absorbed
shells is not established in this repository.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference
open TwoBlock

/-! ### Finite-period scalar functions: the shell at complex coupling, the UV scalar before the
limit in `N` -/

/-- The finite-period scalar shell function `t ↦ ΔS_j(t)` at a COMPLEX coupling `g` with the bare
profile data (`n_ω ≡ 1`), the function whose mixed derivative at `t = 0` is `packet9ShellScalarAtC`
(same arguments as `packet9PlaneShellC`). -/
noncomputable def packet9ShellScalarFunC (D : AdaptedInfraredCutoffData) (g : ℂ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) : (Fin m → ℂ) → ℂ :=
  fun t => gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g
    (gmt20NativeScalarRatios (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian g)
    (packet9BareProfileFourier J (fun _ => 1)) j L t

/-- `packet9ShellScalarAtC` is the mixed derivative of `packet9ShellScalarFunC`. -/
theorem packet9ShellScalarAtC_eq (D : AdaptedInfraredCutoffData) (g : ℂ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) :
    packet9ShellScalarAtC D g J j L = gmt20MixedDerivative (packet9ShellScalarFunC D g J j L) :=
  rfl

/-- The finite-cutoff ultraviolet scalar function `t ↦ log[Z^{UV}_{L,N}(g, ∑ t_i J_i)/Z^{UV}_{L,N}(g,0)]`
of the run at the ultraviolet cutoff `N` (§5.7.1 [`sec:sharp-source-flow`]): the function whose `N → ∞`
limit at fixed `t` is `packet9UVScalarFun` (`packet9UVScalarFun_eq_limUnder`). -/
noncomputable def packet9UVScalarFunN (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (N : ℤ) : (Fin m → ℂ) → ℂ :=
  fun t => Complex.log
    (scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ)
        (packet9BareProfileFourier J (packet9InitialDensity D g)) L N t) /
      scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ)
        (packet9BareProfileFourier J (packet9InitialDensity D g)) L N 0))

/-- `packet9UVScalarFun` takes the limit `N → ∞` at fixed `t`, BEFORE any derivative in `t`
(`gmt20SignedUVScalar`; this is the order of limits the `packet9PlaneUVScalar`). -/
theorem packet9UVScalarFun_eq_limUnder (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) :
    packet9UVScalarFun D g J L = fun t => limUnder atTop fun N : ℤ => packet9UVScalarFunN D g J L N t :=
  rfl

/-- The derivative-first ultraviolet scalar at the cutoff `N` and period `L`: the mixed derivative
at `t = 0` of `packet9UVScalarFunN`. -/
noncomputable def packet9UVScalarDFAt (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (N : ℤ) : ℂ :=
  gmt20MixedDerivative (packet9UVScalarFunN D g J L N)

/-- The derivative-first ultraviolet scalar at period `L`: `lim_{N→∞}` (`limUnder`) of
`packet9UVScalarDFAt`; its existence is asserted separately (`Packet9UVDerivFirstLimit`). -/
noncomputable def packet9UVScalarDFLim (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) : ℂ :=
  limUnder atTop fun N : ℤ => packet9UVScalarDFAt D g J L N

/-- The derivative-first plane ultraviolet scalar `lim_{L→∞} lim_{N→∞} ∂_{t_1}⋯∂_{t_m}
log[Z^{UV}_{L,N}(t)/Z^{UV}_{L,N}(0)]` (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): the order of limits of
the option (i), as opposed to `packet9PlaneUVScalar`, which takes `N → ∞` before the
derivative in `t`. -/
noncomputable def packet9PlaneUVScalarDF (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : ℂ :=
  limUnder atTop fun L : ℝ => packet9UVScalarDFLim D g J L

/-! ### Bridge (B1), split -/

/-- **Bridge (B1), shell half.** For every period `L` with torus size at least `8`, every
finite-period scalar shell function `t ↦ ΔS_j(t)` (`packet9ShellScalarFun`) is analytic at `t = 0`.
Basis: the field-dependent kernels with `f ≥ 2` converge as `M → ∞` for every source order
(Lemma 5.49 [`lem:gaussian-uv-input`]), with the order-uniform majorant `b^m` (Lemma 5.49 [`lem:gaussian-uv-input`]), and the shell scalars of
index `h ≥ 1` have order-`m` norm at most `C b^{-m} 2^{h(2-m)}` (Lemma 5.49 [`lem:gaussian-uv-input`]). -/
def Packet9ShellAnalytic (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 → ∀ j : ℕ, AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0

/-- **Bridge (B1), ultraviolet half.** For every period `L` with torus size at least `8`, the finite
period ultraviolet scalar function `t ↦ S_UV(t)` (`packet9UVScalarFun`) is analytic at `t = 0`. It
needs the convergence of the ultraviolet scalar of source orders `1` and `2` as `N → ∞`, which the
source gives only for lists with Fourier support in `U`. It is asserted only for such lists. -/
def Packet9UVAnalytic (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 → AnalyticAt ℂ (packet9UVScalarFun D g J L) 0

/-- The bridge `Packet9SourceAnalytic` is the conjunction of the two halves. -/
theorem packet9SourceAnalytic_iff (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    Packet9SourceAnalytic D g J ↔ Packet9UVAnalytic D g J ∧ Packet9ShellAnalytic D g J :=
  ⟨fun h => ⟨fun L hL => (h L hL).1, fun L hL j => (h L hL).2 j⟩,
    fun h L hL => ⟨h.1 L hL, h.2 L hL⟩⟩

/-! ### Clause 2, shell half for every Schwartz list -/

/-- **Clause 2, shell half** (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). For real `|g| < g₀`, every
`m ≥ 3` and every Schwartz profile list `J` (chirality labelled): the shell half of bridge (B1),
`Packet9ShellAnalytic D g J`. The shell limits and the shell tail for every Schwartz list are in
`Packet9TerminalPlaneTail`. -/
def Packet9TerminalShellAnalytic (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  ∀ g : ℝ, |g| < g₀ → ∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 3 ≤ m →
    Packet9ShellAnalytic D g J

/-! ### Clause 2, ultraviolet half: the two variants for `m ≥ 3` -/

/-- **Variant (ii)**. For every `m ≥ 2`
there is `r₀ > 0` such that for every real `|g| < g₀`, every `0 < r ≤ r₀` and every list `J` of
`m` Schwartz profiles with Fourier support in the disc of radius `r` (the small momentum ball `U`,
Lemma 5.51 [`lem:reference-terminal-tail`]), the ultraviolet-complete conclusion `Packet9InfraredSumAt D g J` holds: analyticity of
both the shell and the ultraviolet functions (`Packet9SourceAnalytic`), the three limits
(`Packet9UVFirstLimit`, `Packet9PlaneShellLimits`, `Packet9PlaneUVLimit`) and the identity
`Packet9InfraredSumIdentity` (Lemma 5.51 [`lem:reference-terminal-tail`]). Basis: orders `≥ 3` Lemma 5.49 [`lem:gaussian-uv-input`], order `2`
Lemma 5.49 [`lem:gaussian-uv-input`] with the proof of Lemma 5.51 [`lem:reference-terminal-tail`], order `1` by parity. `r₀` is chosen after `m` and before `g`
(the reading "`U` read as `∃ r₀`"; the weaker dependence on `m`). Weaker than the
source for `m ≥ 3`, where the lemma is printed for Schwartz profiles (Lemma 5.51 [`lem:reference-terminal-tail`]). -/
def Packet9TerminalUVOnU (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ g : ℝ, |g| < g₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ), Packet9FourierSupportedIn r J →
      Packet9InfraredSumAt D g J

/-- The derivative-first plane ultraviolet scalar is a limit: for every period `L` with torus size
at least `8` the limit `N → ∞` of `packet9UVScalarDFAt` exists, and as `L → ∞` the limits
`packet9UVScalarDFLim` converge to `packet9PlaneUVScalarDF`. -/
def Packet9UVDerivFirstLimit (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  (∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
    ∃ K : ℂ, Tendsto (fun N : ℤ => packet9UVScalarDFAt D g J L N) atTop (𝓝 K)) ∧
  Tendsto (fun L : ℝ => packet9UVScalarDFLim D g J L) atTop (𝓝 (packet9PlaneUVScalarDF D g J))

/-- The conclusion of variant (i) for one list `J` at one coupling `g`: the UV-first limit of the
finite-cutoff cumulant exists (a derivative-first object, `packet9FiniteCumulant`), the derivative-first
ultraviolet scalar and the plane shells converge (`Packet9UVDerivFirstLimit`,
`Packet9PlaneShellLimits`), the plane shells are summable, and the UV-first, then plane, limit of
`K_{m,L,N}` is the derivative-first integrated ultraviolet scalar plus the sum of the plane scalar
shells (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). No analyticity of the ultraviolet
function is asserted. -/
def Packet9InfraredSumDFAt (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  Packet9UVFirstLimit D g J ∧ Packet9UVDerivFirstLimit D g J ∧ Packet9PlaneShellLimits D g J ∧
    Summable (fun j => packet9PlaneShell D g J j) ∧
    Tendsto (packet9UVFirstCumulant D g J) atTop
      (𝓝 (packet9PlaneUVScalarDF D g J + ∑' j, packet9PlaneShell D g J j))

/-- **Variant (i)**. For real `|g| < g₀`: for every `m ≥ 3` and every Schwartz list `J` the conclusion
`Packet9InfraredSumDFAt D g J` holds; for `m = 2` the original ultraviolet-complete conclusion
`Packet9InfraredSumAt D g J` holds on lists with Fourier support in the disc of radius
`r ≤ r₀`, with one `r₀ > 0` independent of `g` (as in `Packet9TerminalLimitIdentity`). -/
def Packet9TerminalUVDerivFirst (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  (∀ g : ℝ, |g| < g₀ → ∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 3 ≤ m →
    Packet9InfraredSumDFAt D g J) ∧
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ g : ℝ, |g| < g₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ), Packet9FourierSupportedIn r J →
      Packet9InfraredSumAt D g J

/-! ### Clause 3: the plane tail (the torus half is dropped) -/

/-- **Clause 3, plane half** (Lemma 5.51 [`lem:reference-terminal-tail`], `eq:tested-reference-tail` on `ℝ²`; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). For every `m ≥ 2` there is `C ≥ 0` such that for all real `|g| < g₀`
and all Schwartz profile lists `J`: the plane shells exist (`Packet9PlaneShellLimits`) and for every
`H` the series `∑_{j ≥ H} ΔS_j^{ref}` is summable with modulus at most
`C 2^{-H/2} ∏_i (‖J_i‖₁ + ‖J_i‖_∞)`, the norms on `ℝ²` of `packet9NormalizedProfiles D g J`.

The torus half of clause 3 (`Packet9UVFirstLimit`, the finite-torus difference
`K_L - (S_UV,L + ∑_{j<H} ΔS_{j,L})` with the stop `c₀`, and the torus norms) is omitted:
it was stated for the decomposition, whose coefficients `z_j` do not depend on `L`, while the
source's torus shells use running coefficients of the lifted plane action, "which can depend on
`L, M`" (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]); no consumer uses it. -/
def Packet9TerminalPlaneTail (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ, |g| < g₀ →
    ∀ J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      Packet9PlaneShellLimits D g J ∧
      ∀ H : ℕ, Summable (fun j => packet9PlaneShell D g J (j + H)) ∧
        ‖∑' j, packet9PlaneShell D g J (j + H)‖ ≤
          C * (2 : ℝ) ^ (-(H : ℝ) / 2) *
            packet9ProfileNormProduct packet9PlaneL1 packet9PlaneSup
              (packet9NormalizedProfiles D g J)

/-! ### Clause 4, anchored -/

/-- **Clause 4, anchored**. On the complex
disc `‖g‖ < g₀`, for bare profile data:

* (a) the B1 shell analogue: for every Schwartz pair, every period `L` with torus size at least `8`
  and every `j`, the shell function `t ↦ ΔS_j(t)` (`packet9ShellScalarFunC`) is analytic at `t = 0`
  (Lemma 5.49 [`lem:gaussian-uv-input`]: the `γ^r` majorant is analytic in `u`); so the mixed derivative in the
  clause is the Taylor coefficient and not `iteratedFDeriv` junk;
* (b) per-shell holomorphy in `g`: for every Schwartz pair and every `j` the plane shell
  `g ↦ packet9PlaneShellC D g J j` is differentiable (holomorphic) on the disc. HEURISTIC reading
  of the proof of Lemma 5.51 [`lem:reference-terminal-tail`] ("so `2Cg₀ < 1/4` suffices on the common disc of the shell expansions"): every
  shell expansion converges on the common disc; the consumer in the proof of Proposition 5.50 [`thm:sharp-source-flow`] ("holomorphic by the
  absolute estimate") needs it;
* (c) clause 4 `Packet9TerminalDisc` (shell limits, and the tail of the sum of the
  absolute values of the shells with `C` independent of the pair and of `g`).

The link of `packet9PlaneShellC` to `packet9PlaneShell` at real `g` is
`packet9PlaneShell_eq_planeShellC_normalized`. -/
def Packet9TerminalDiscAnchored (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  (∀ g : ℂ, ‖g‖ < g₀ → ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
    ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 → ∀ j : ℕ,
      AnalyticAt ℂ (packet9ShellScalarFunC D g J j L) 0) ∧
  (∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ), ∀ j : ℕ,
    DifferentiableOn ℂ (fun g : ℂ => packet9PlaneShellC D g J j) (Metric.ball (0 : ℂ) g₀)) ∧
  Packet9TerminalDisc D g₀

/-! ### The lemma, in the two variants -/

/-- The clauses common to both variants at the threshold `g₀`: the nonvanishing of the finite-cutoff
normalization (`Packet9TerminalNormalization`), the shell half of (B1) for every
Schwartz list with `m ≥ 3` (`Packet9TerminalShellAnalytic`), the plane tail
(`Packet9TerminalPlaneTail`) and the anchored complex-disc clause (`Packet9TerminalDiscAnchored`). -/
def Packet9TerminalCommon (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  Packet9TerminalNormalization D g₀ ∧ Packet9TerminalShellAnalytic D g₀ ∧
    Packet9TerminalPlaneTail D g₀ ∧ Packet9TerminalDiscAnchored D g₀

/-- **`lem:reference-terminal-tail`, variant (ii)** (`Packet9TerminalUVOnU`): there is `g₀ > 0` with
the common clauses and the ultraviolet-complete conclusion on lists supported in `U`, for every
`m ≥ 2`. This file states it and does not prove it. -/
def Packet9ReferenceTerminalTailU (D : AdaptedInfraredCutoffData) : Prop :=
  ∃ g₀ : ℝ, 0 < g₀ ∧ Packet9TerminalCommon D g₀ ∧ Packet9TerminalUVOnU D g₀

/-- **`lem:reference-terminal-tail`, variant (i)** (`Packet9TerminalUVDerivFirst`): there is
`g₀ > 0` with the common clauses and the derivative-first identity for every Schwartz list with
`m ≥ 3`, the ultraviolet-complete conclusion for `m = 2` on `U`. This file states it and does not
prove it. -/
def Packet9ReferenceTerminalTailDF (D : AdaptedInfraredCutoffData) : Prop :=
  ∃ g₀ : ℝ, 0 < g₀ ∧ Packet9TerminalCommon D g₀ ∧ Packet9TerminalUVDerivFirst D g₀

/-! ### The link of the complex-coupling shell to the real-coupling shell (D4) -/

/-- The point `(if w = 1 then 1 else -1) = w` of the chirality dictionary `ω = decide (w = 1)`. -/
theorem packet9_ite_decide_units (w : ℤˣ) : (if decide (w = 1) = true then (1 : ℤˣ) else -1) = w := by
  rcases Int.units_eq_one_or w with rfl | rfl <;> simp

/-- The bare Fourier data of the normalized profiles with `n_ω ≡ 1` are those of the original
profiles with the density normalization `n_ω(g)` (the definition of `packet9NormalizedProfiles`). -/
theorem packet9BareProfileFourier_normalized (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    packet9BareProfileFourier (packet9NormalizedProfiles D g J) (fun _ => 1) =
      packet9BareProfileFourier J (packet9InitialDensity D g) := by
  funext i w k
  simp only [packet9BareProfileFourier, packet9NormalizedProfiles, packet9_ite_decide_units,
    packet9_fourier_smul_apply, inv_one, one_mul]

/-- **The real-`g` link, by unfolding.** For real `g` the plane shell is the complex-coupling
plane shell with bare data of the density-normalized profiles
(`packet9NormalizedProfiles D g J`, the profile `n_ω(g)⁻¹ J_ω`); no hypothesis. -/
theorem packet9PlaneShell_eq_planeShellC_normalized (D : AdaptedInfraredCutoffData) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) :
    packet9PlaneShell D g J j = packet9PlaneShellC D (g : ℂ) (packet9NormalizedProfiles D g J) j := by
  unfold packet9PlaneShell packet9PlaneShellC
  rw [packet9BareProfileFourier_normalized]

/-- The same for the finite-period shell functions (every `j`, `L`, `t`). -/
theorem packet9ShellScalarFun_eq_shellScalarFunC_normalized (D : AdaptedInfraredCutoffData)
    (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) :
    packet9ShellScalarFun D g J j L =
      packet9ShellScalarFunC D (g : ℂ) (packet9NormalizedProfiles D g J) j L := by
  unfold packet9ShellScalarFun packet9ShellScalarFunC
  rw [packet9BareProfileFourier_normalized]

/-- The form: `packet9PlaneShellC D g J = packet9PlaneShell D g (n(g) ⊙ J)`
at real `g`, when the initial densities `n_ω(g)` are nonzero. -/
theorem packet9PlaneShellC_eq_planeShell_of_ne_zero (D : AdaptedInfraredCutoffData) (g : ℝ)
    (hn : ∀ w : ℤˣ, packet9InitialDensity D g w ≠ 0) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) :
    packet9PlaneShellC D (g : ℂ) J j =
      packet9PlaneShell D g
        (fun i ω => packet9InitialDensity D g (if ω then 1 else -1) • J i ω) j := by
  rw [packet9PlaneShell_eq_planeShellC_normalized]
  congr 2
  funext i ω
  simp only [packet9NormalizedProfiles]
  have h := hn (if ω then 1 else -1)
  rw [inv_smul_smul₀ h]

end TiltedIsing.Impl.RG.Weak51
