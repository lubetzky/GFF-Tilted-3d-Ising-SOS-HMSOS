-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
import Mathlib.Tactic

/-! # `lem:reference-terminal-tail` (Lemma 5.51 [`lem:reference-terminal-tail`]): the statement in Lean

Statement only. Nothing here is proved; the lemma is stated as the Prop
`Packet9ReferenceTerminalTail D` for the native chart `D`, at the concrete objects
`packet9PlaneShell`, `packet9PlaneUVScalar` (`PlaneShellCard.lean`) and
`gmt20SignedUVPotential` / `gmt20SignedShellScalar` / `gmt20SignedUVScalar`
(`SignedReferenceShells.lean`). The finite-cutoff objects (`Z_{L,M}`, `K_{m,L,M}`, the
periodized norms, the complex-coupling shell) are in `ReferenceTerminalTailDefs.lean`.

## The four clauses of the printed lemma

1. `Packet9TerminalNormalization` (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`], "This factor is nonzero",
 the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): for all sufficiently small real `|g|`, uniformly in `L, M`, `Z_{L,M}(g, 0) ≠ 0`.
2. `Packet9TerminalLimitIdentity` (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): for `m ≥ 3` and Schwartz
 profiles, the UV-first-then-plane limit of `K_{m,L,M}` is `S_UV^{ref} + ∑_j ΔS_j^{ref}`; for
 `m = 2` the same for profiles with Fourier support in the small momentum ball `U`.
3. `Packet9TerminalTail` (Lemma 5.51 [`lem:reference-terminal-tail`], `eq:tested-reference-tail`; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): the tail `C_m 2^{-H/2} ∏_i (‖J_{i,L}‖₁ + ‖J_{i,L}‖_∞)` at the stop `H` on the
 torus, and the same on the plane.
4. `Packet9TerminalDisc` (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`], "so `2Cg₀ < 1/4` suffices on the
 common disc of the shell expansions"): for `m = 2` the sum of the absolute values of the tested
 plane shells obeys the tail estimate on a complex disc `|g| < g₀`, independent of the profiles.

`Packet9ReferenceTerminalTail D` is `∃ g₀ > 0` with the four clauses at that `g₀`.

## Two FORMAL BRIDGE clauses that are not printed in the lemma

The definitions take the plane shells as `L → ∞` limits (`limUnder`) of the MIXED DERIVATIVE at
`t = 0` of a function of the formal sources whose `N → ∞` limit is itself a `limUnder`. For the
mixed derivative to be the `m`-th Taylor coefficient (so that the printed identity is not a
statement about `limUnder` junk and `iteratedFDeriv` junk), two facts are needed, and the lemma's
proof uses both (it identifies "the UV-first plane limit" of every shell, the proof of Lemma 5.51 [`lem:reference-terminal-tail`]):

* (B1) `Packet9SourceAnalytic`: for every period `L` with torus size at least `8` the scalar
 functions `t ↦ S_UV(t)` and `t ↦ ΔS_j(t)` are analytic at `t = 0`. Basis: the endpoint bound of
 `lem:gaussian-uv-input` is uniform in `L, M` AND in the source order (weight `b^m`, Lemma 5.49 [`lem:gaussian-uv-input`]),
 so the formal series in the sources converges uniformly on a polydisc, and the kernels converge as
 `M → ∞` (Lemma 5.49 [`lem:gaussian-uv-input`]), whence the limit function is analytic (Weierstrass).
* (B2) `Packet9UVFirstLimit`, `Packet9PlaneShellLimits`, `Packet9PlaneUVLimit`: the limits `N → ∞`
 of `K_{m,L,N}`, and `L → ∞` of the mixed derivative of every shell and of the UV scalar, EXIST
 (are `Tendsto`, not `limUnder`). Basis: the proof of Lemma 5.51 [`lem:reference-terminal-tail`].

Both are conjuncts of `Packet9InfraredSumAt` (so of clause 2) and (B2) for shells of clause 3. Both
are stronger than the conclusion of Lemma 5.51 [`lem:reference-terminal-tail`] (the UV-first,
then plane, limit of `K_{m,L,M}` equals the integrated ultraviolet scalar plus the sum of the
plane scalar shells). (B2) is stronger only in making explicit the existence of the limits that
define the right side. (B1) also asserts analyticity at `t = 0` of the scalar functions, which
Lemma 5.51 does not state; its basis is the argument from Lemma 5.49 [`lem:gaussian-uv-input`] above.

## Relation to `Packet8PlaneRunBilinear`

The `Packet8PlaneRunBilinear D g` (`WardInputsPairs.lean`) asserts that
the plane shells and the plane UV scalar of a chirality-coefficient-coupled pair are the bilinear
combinations of the labelled pairs. Its proof needs exactly (the own analysis): (i) the
four-source labelled scalar functions are analytic at `0` (the coupled function is `G ∘ A` with `A`
linear, so its mixed derivative is the bilinear combination of the mixed derivatives of `G`), and
(ii) the `L → ∞` limits of the labelled mixed derivatives exist. Here (i) is `Packet9SourceAnalytic`
at `m = 4` (clause 2 for `m ≥ 3`, for every Schwartz list, in particular the four-source labelled
list with the other chirality slot zero) and (ii) is `Packet9PlaneShellLimits` at `m = 2` (clause 3,
any Schwartz pair) for the shells and `Packet9PlaneUVLimit` at `m = 2` (clause 2, U-supported pairs)
for the UV scalar. So

 `Packet9ReferenceTerminalTail D` ⟹ (`∃ g₀ r₀`, for `|g| < g₀`, `0 < r ≤ r₀`)
 `Packet9PlaneRunBilinear D g r` below,

the mirror of the Prop with the UV clause restricted to U-supported pairs; the implication is a
short computation (the estimate: about 150 lines) NOT carried out here. NOTE: the UV clause of `Packet8PlaneRunBilinear D g` quantifies over ALL Schwartz pairs
`(J₁, J₂)`, but the lemma gives the plane limit of the `m = 2` UV scalar only for Fourier support in
`U` (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]: `Ŷ/v̂` is controlled only on `U`); for other pairs `packet9PlaneUVScalar`
is a `limUnder` junk value and the identity has no source. The consumers (the Ward and ultraviolet multiplier inputs) use only test
profiles supported in `U`.

(a) `M = N`, the UV radius `2^{N+1}`, range `N ≥ 0` (Lemma 5.49 [`lem:gaussian-uv-input`]: `0 ≤ h ≤ M`), and the torus range
`8 ≤ packet9TorusSize D L 0` (Lemma 5.49 [`lem:gaussian-uv-input`]), the stop `c₀ ≤ packet9TorusSize D L H` with `c₀` an
existential constant (Lemma 5.51 [`lem:reference-terminal-tail`]).
(b) ONE threshold `g₀`, independent of `m` and of the profiles (the lemma's first sentence "for all
sufficiently small real `|g|`"; §5.7.1 [`sec:sharp-source-flow`] "the smallness threshold independent of `m`"), and ONE radius
`r₀` of the small ball, independent of `g`. The constants `C_m` and `c₀` depend on `D` (the lemma is
a statement about one reference model; uniformity over the compact liquid set is not claimed here;
the statement `Packet9TestedScalarBoundsAt` is also per `D`).
(c) The tail clause is stated for `m ≥ 2`: the printed lemma gives no range, and its two limit
sentences cover `m ≥ 2` (`m = 1` is not covered).
(d) The finite-torus tail is the difference `K_L - (S_UV,L + ∑_{j<H} ΔS_j,L)` of the UV-first
cumulant and the finite-period scalar objects: "the contribution of all shells `j ≥ H`, including the
final integral" (Lemma 5.51 [`lem:reference-terminal-tail`]). At fixed `L` the shells vanish for `j` beyond the torus, so the last
admissible `H` has the final integral inside the remainder.
(e) Profiles. The lemma is applied through `packet9PlaneShell`, whose Fourier data are
`n_ω(g)⁻¹ Ĵ_ω`; the norms in clauses 3 are those of `packet9NormalizedProfiles D g J` (the profile
whose Fourier data these are), so no constant relating `n_ω(g)` to `1` is used. The complex-disc
clause 4 is for the BARE data (`n_ω ≡ 1`), the same thing up to the constants `n_ω(g)^{±1}`, which
are bounded for small `g` (§5.7.1 [`sec:sharp-source-flow`]: `n_ω(g) = 1 + O(g)`), but `n_ω` at complex `g` is not a Lean
object. Clause 4 is for every Schwartz pair (no support condition): "tested" is read as paired with
two profiles, and the support in `U` enters only through the UV scalar.
(f) The small ball `U` is the Euclidean disc of radius `r` in the physical momentum
`k` (`Packet9FourierSupportedIn`); the `r ≤ r₀` quantifier lets consumers shrink their ball (a ball
of the sup norm of radius `r` lies in the disc of radius `√2 r`).
(g) The nonvanishing clause 1 is for the Gaussian-normalized partition value (`partialWick` is
normalized); the Gaussian vacuum factor, nonzero, is not in it.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

/-! ### Clause 1: the finite-cutoff normalization -/

/-- **Clause 1** (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): for all real `|g| < g₀`, all torus sizes
`L ≥ 8` (`packet9TorusSize D L 0`) and all ultraviolet cutoffs `M = N ≥ 0`, the finite-cutoff
normalization `Z_{L,M}(g, 0)` (`packet9FinitePartition`, the Gaussian-normalized expectation over all
modes) is nonzero. -/
def Packet9TerminalNormalization (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  ∀ g : ℝ, |g| < g₀ → ∀ (L : ℝ) (N : ℤ), 8 ≤ packet9TorusSize D L 0 → 0 ≤ N →
    packet9FinitePartition D g L N ≠ 0

/-! ### Clause 2: the UV-first-then-plane limit identity -/

/-- **Bridge (B1), not printed.** For every period `L` with torus size at least `8`, the scalar
functions of the formal sources, `t ↦ S_UV(t)` (`packet9UVScalarFun`) and `t ↦ ΔS_j(t)` for every
`j` (`packet9ShellScalarFun`), are analytic at `t = 0`. Without it the `gmt20MixedDerivative`
(`iteratedFDeriv`, which is `0` off differentiability) of the definitions is not the Taylor
coefficient. Basis: the source-order-uniform endpoint bound of `lem:gaussian-uv-input`
(Lemma 5.49 [`lem:gaussian-uv-input`]) with the `M → ∞` convergence (Lemma 5.49 [`lem:gaussian-uv-input`]). It is what the 
`Packet8PlaneRunBilinear` needs for the four-source labelled list. -/
def Packet9SourceAnalytic (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
    AnalyticAt ℂ (packet9UVScalarFun D g J L) 0 ∧
      ∀ j : ℕ, AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0

/-- **Bridge (B2a), the UV-first limit exists** (Lemma 5.51 [`lem:reference-terminal-tail`] "UV-first", the proof of Lemma 5.51 [`lem:reference-terminal-tail`]: "at fixed `L`
the UV lemma gives convergence of the starting kernels", the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): at every period `L` with
torus size at least `8` the limit `N → ∞` of `K_{m,L,N}(g; J)` exists. -/
def Packet9UVFirstLimit (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
    ∃ K : ℂ, Tendsto (fun N : ℤ => packet9FiniteCumulant D g J L N) atTop (𝓝 K)

/-- **Bridge (B2b), the plane shells exist** (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]: "all shells through `H` have the
UV-first plane limit, with the correct signs"): for every `j` the mixed derivative of the
finite-period scalar shell converges as `L → ∞` to `ΔS_j^{ref}`, the value `packet9PlaneShell`
(that the `limUnder` value is the limit means that a limit exists). -/
def Packet9PlaneShellLimits (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ j : ℕ, Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (packet9PlaneShell D g J j))

/-- **Bridge (B2c), the plane UV scalar exists** (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]: "the UV scalar for `m ≥ 3`
converges by the same lemma; for `m = 2` use `Ŷ/v̂` on `U`"): the mixed derivative of the
finite-period UV scalar converges as `L → ∞` to `S_UV^{ref}`, the value `packet9PlaneUVScalar`. -/
def Packet9PlaneUVLimit (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  Tendsto (packet9UVScalarAt D g J) atTop (𝓝 (packet9PlaneUVScalar D g J))

/-- **The printed identity** (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]): the plane shells are summable and the
UV-first, then plane, limit of `K_{m,L,M}(g; J)` is the integrated ultraviolet scalar plus the sum
of the plane scalar shells of the signed reference recursion on these profiles. -/
def Packet9InfraredSumIdentity (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  Summable (fun j => packet9PlaneShell D g J j) ∧
    Tendsto (packet9UVFirstCumulant D g J) atTop
      (𝓝 (packet9PlaneUVScalar D g J + ∑' j, packet9PlaneShell D g J j))

/-- The conclusion of clause 2 for one profile list `J` at one coupling `g`: the printed identity
`Packet9InfraredSumIdentity` together with the bridges (B1) `Packet9SourceAnalytic`,
(B2) `Packet9UVFirstLimit`, `Packet9PlaneShellLimits`, `Packet9PlaneUVLimit`. -/
def Packet9InfraredSumAt (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  Packet9SourceAnalytic D g J ∧ Packet9UVFirstLimit D g J ∧ Packet9PlaneShellLimits D g J ∧
    Packet9PlaneUVLimit D g J ∧ Packet9InfraredSumIdentity D g J

/-- **Clause 2** (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). For real `|g| < g₀`: for `m ≥ 3` and
every Schwartz profile list `J` (chirality labelled, as in `packet9PlaneShell`) the conclusion
`Packet9InfraredSumAt D g J` holds; for `m = 2` it holds for every pair with Fourier support in the
disc of radius `r`, for every `r ≤ r₀`, with `r₀ > 0` independent of `g` ("the small momentum ball
`U`", Lemma 5.51 [`lem:reference-terminal-tail`]; the Gaussian multiplier `v̂` is bounded away from zero on `U`, the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
def Packet9TerminalLimitIdentity (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  (∀ g : ℝ, |g| < g₀ → ∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)), 3 ≤ m →
    Packet9InfraredSumAt D g J) ∧
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ g : ℝ, |g| < g₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ), Packet9FourierSupportedIn r J →
      Packet9InfraredSumAt D g J

/-! ### Clause 3: the tail estimate -/

/-- **Clause 3** (Lemma 5.51 [`lem:reference-terminal-tail`], `eq:tested-reference-tail`; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). There is a constant `c₀` such that for every `m ≥ 2` there is `C_m ≥ 0` such that
for all real `|g| < g₀` and all Schwartz profile lists `J`:

* on the torus: for all periods `L` with torus size at least `8` and every stop `H` with
  `c₀ ≤ packet9TorusSize D L H` (`L s_H` larger than a fixed constant), the contribution of all
  shells `j ≥ H`, including the final integral, namely the UV-first cumulant minus the finite-period
  UV scalar and the first `H` finite-period scalar shells, has modulus at most
  `C_m 2^{-H/2} ∏_i (‖J_{i,L}‖₁ + ‖J_{i,L}‖_∞)` for the periodized profiles `J_{i,L}`
  (`packet9Periodize`) of `packet9NormalizedProfiles D g J`; the UV-first limit exists
  (`Packet9UVFirstLimit`);
* on the plane: the plane shells exist (`Packet9PlaneShellLimits`) and for every `H` the series
  `∑_{j ≥ H} ΔS_j^{ref}` is summable with modulus at most `C_m 2^{-H/2} ∏_i (‖J_i‖₁ + ‖J_i‖_∞)`,
  the norms on `ℝ²` of the same profiles (Lemma 5.51 [`lem:reference-terminal-tail`]). -/
def Packet9TerminalTail (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  ∃ c₀ : ℝ, ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ, |g| < g₀ →
    ∀ J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      Packet9UVFirstLimit D g J ∧
      (∀ (L : ℝ) (H : ℕ), 8 ≤ packet9TorusSize D L 0 → c₀ ≤ packet9TorusSize D L H →
        ‖packet9UVFirstCumulant D g J L -
            (packet9UVScalarAt D g J L +
              ∑ j ∈ Finset.range H, packet9ShellScalarAt D g J j L)‖ ≤
          C * (2 : ℝ) ^ (-(H : ℝ) / 2) *
            packet9ProfileNormProduct (packet9PeriodizedL1 L) (packet9PeriodizedSup L)
              (packet9NormalizedProfiles D g J)) ∧
      Packet9PlaneShellLimits D g J ∧
      ∀ H : ℕ, Summable (fun j => packet9PlaneShell D g J (j + H)) ∧
        ‖∑' j, packet9PlaneShell D g J (j + H)‖ ≤
          C * (2 : ℝ) ^ (-(H : ℝ) / 2) *
            packet9ProfileNormProduct packet9PlaneL1 packet9PlaneSup
              (packet9NormalizedProfiles D g J)

/-! ### Clause 4: the complex disc for `m = 2` -/

/-- **Clause 4** (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). There is `C ≥ 0` such that for every
COMPLEX coupling `|g| < g₀` and every pair of Schwartz profiles (chirality labelled, bare data
`n_ω ≡ 1`, `packet9PlaneShellC`): the plane shells exist (`L → ∞` of the finite-period mixed
derivatives) and for every `H` the sum of the ABSOLUTE VALUES of the plane shells `j ≥ H` is
finite and at most `C 2^{-H/2} ∏_i (‖J_i‖₁ + ‖J_i‖_∞)`, uniformly in the two profiles and on the
whole disc. -/
def Packet9TerminalDisc (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ, ‖g‖ < g₀ → ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
    (∀ j : ℕ, Tendsto (packet9ShellScalarAtC D g J j) atTop (𝓝 (packet9PlaneShellC D g J j))) ∧
    ∀ H : ℕ, Summable (fun j => ‖packet9PlaneShellC D g J (j + H)‖) ∧
      ∑' j, ‖packet9PlaneShellC D g J (j + H)‖ ≤
        C * (2 : ℝ) ^ (-(H : ℝ) / 2) * packet9ProfileNormProduct packet9PlaneL1 packet9PlaneSup J

/-! ### The lemma -/

/-- **`lem:reference-terminal-tail`** (Lemma 5.51 [`lem:reference-terminal-tail`]) for the native chart `D`, at the concrete
 objects: there is `g₀ > 0` such that the four clauses hold: the finite-cutoff normalization is
nonzero (`Packet9TerminalNormalization`), the UV-first-then-plane limit of `K_{m,L,M}` is the
integrated ultraviolet scalar plus the sum of the plane scalar shells (`Packet9TerminalLimitIdentity`,
with the bridges B1, B2), the tail estimate (`Packet9TerminalTail`) and its complex-disc form for
`m = 2` (`Packet9TerminalDisc`). Not proved; this is the statement. -/
def Packet9ReferenceTerminalTail (D : AdaptedInfraredCutoffData) : Prop :=
  ∃ g₀ : ℝ, 0 < g₀ ∧ Packet9TerminalNormalization D g₀ ∧ Packet9TerminalLimitIdentity D g₀ ∧
    Packet9TerminalTail D g₀ ∧ Packet9TerminalDisc D g₀

/-! ### The clause the mirror of `Packet8PlaneRunBilinear` -/

/-- The profile pair whose source `i` carries chirality coefficient `a_i(ω)` times the profile
`J_i` in the chirality-`ω` slot; the definition of the `packet8CoupledProfiles`
(`WardInputs.lean`), repeated here because the file is not imported. -/
noncomputable def packet9CoupledProfiles (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
  ![fun ω => a₁ ω • J₁, fun ω => a₂ ω • J₂]

/-- The mirror of the `Packet8PlaneRunBilinear D g` (`WardInputsPairs.lean`; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]): the plane shells of a coefficient-coupled pair are the bilinear combinations of the
labelled pairs (every Schwartz pair), and the same for the plane UV scalar for pairs with Fourier
support in the disc of radius `r` (the lemma gives the plane UV limit only there, Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). It is implied by `Packet9ReferenceTerminalTail D` for `|g| < g₀`, `0 < r ≤ r₀` by
the argument in the module docstring; not proved here. -/
def Packet9PlaneRunBilinear (D : AdaptedInfraredCutoffData) (g r : ℝ) : Prop :=
  ∀ (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    (∀ j, packet9PlaneShell D g (packet9CoupledProfiles a₁ a₂ J₁ J₂) j =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
        packet9PlaneShell D g
          (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂) j) ∧
    (Packet9FourierSupportedIn r (packet9CoupledProfiles (fun _ => 1) (fun _ => 1) J₁ J₂) →
      packet9PlaneUVScalar D g (packet9CoupledProfiles a₁ a₂ J₁ J₂) =
        ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
          packet9PlaneUVScalar D g
            (packet9CoupledProfiles (Pi.single ω₁ 1) (Pi.single ω₂ 1) J₁ J₂))

end TiltedIsing.Impl.RG.Weak51
