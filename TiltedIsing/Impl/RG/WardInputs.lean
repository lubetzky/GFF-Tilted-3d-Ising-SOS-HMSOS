-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PlaneShellCard
import Mathlib.Tactic

/-! # The three plane-run inputs of `lem:low-momentum-density-comparison`

Statements and definitions only (nothing here is proved; `packet8_planeSide_tested` (`WardPlaneSide.lean`) takes the first
two, `Packet8WardMultiplierInput` and `Packet8UVMultiplierInput`, as hypotheses). Source: `lem:low-momentum-density-comparison` (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]),
`eq:tested-density-ward` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]), `lem:gaussian-uv-input` (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]), `eq:two-density-shell`
(the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]); ONE Prop per
producer, each stated AT THE CONCRETE objects of the plane run `packet9PlaneShell D g`,
`packet9PlaneUVScalar D g` (no existential plane objects), for the common data

* `D: AdaptedInfraredCutoffData` (the native chart of the selected trajectory),
* `g: ℝ` (the matched reference coupling, `R.coupling T.quarticLimit`),
* `U: Set (ℝ × ℝ)` (the ball of small native momenta `k` of the lemma).

The three inputs are `Packet8WardMultiplierInput` (the Ward multiplier of GMTH17
(5.10)--(5.12), (C.16)--(C.25)), `Packet8UVMultiplierInput` (the integrated
UV scalar `Ŷ/v̂`: `lem:gaussian-uv-input`) and `Packet8SharedBudgetInput` (the statement at the run, a parameter). The consequences drawn from them (coupling by
`c_{r,ω}`, rank-one form, `v ≠ 0` at large `β`, conjugate term, `eq:two-density-shell`, lattice
first moment, chart lemma) are not in this file.

Conventions (all native momentum `k`, the physical momentum of GMT20, `k = M p`, `M` of
`GMT20Parameters.chart`; see `HeightMomentumConvention.lean` for the height chart).
`Ĵ(k) = ∫ J e^{-ik·x} dx = 𝓕 J (k/2π)` (`packet9BareProfileFourier`); the plane pairing of two
profiles is `∫ dk/(2π)² Ĵ₁(-k) Ĵ₂(k) Ŝ(k)` (the proof of Proposition 5.50 [`thm:sharp-source-flow`]: "`∫ dp/(2π)²` in the plane, with
the two transforms evaluated at `-p, p`"), so for the test profiles of the proof of Proposition 5.50 [`thm:sharp-source-flow`]
(`Ĵ₁(-k) = ψ(k)`, `Ĵ₂ ≡ 1` near `supp ψ`) the pairing is `(2π)⁻² ∫ ψ Ŝ`.
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

/-! ### Profiles, pairing and the multiplier -/

/-- `Ĵ(k) = ∫ J(x) e^{-i k·x} dx = 𝓕 J (k / 2π)` (Mathlib's convention), the Fourier data of a
Schwartz profile in the convention of `packet9BareProfileFourier`. -/
noncomputable def packet8ProfileFourier (J : 𝓢(ReferenceSamplingPlane, ℂ)) (k : ℝ × ℝ) : ℂ :=
  𝓕 (J : ReferenceSamplingPlane → ℂ)
    ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1, k.2] : ReferenceSamplingPlane))

/-- The plane pairing of a real test `ψ` with a multiplier `M`: `(2π)⁻² ∫ ψ(k) M(k) dk`
(the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
noncomputable def packet8PlanePairing (ψ : ℝ × ℝ → ℝ) (M : ℝ × ℝ → ℂ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ∫ k, (ψ k : ℂ) * M k

open scoped ContDiff in
/-- The test profiles of the proof of Proposition 5.50 [`thm:sharp-source-flow`] for a real test `ψ ∈ C_c^∞(U \ {0})`: `Ĵ₁(-k) = ψ(k)`,
`Ĵ₂ ∈ C_c^∞(U \ {0})` and `Ĵ₂ ≡ 1` on a neighbourhood of `supp ψ`. -/
def Packet8WardTestProfiles (U : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U \ {0} ∧
  (∀ k, packet8ProfileFourier J₁ (-k) = (ψ k : ℂ)) ∧
  (∃ N : Set (ℝ × ℝ), IsOpen N ∧ tsupport ψ ⊆ N ∧ ∀ k ∈ N, packet8ProfileFourier J₂ k = 1) ∧
  HasCompactSupport (packet8ProfileFourier J₂) ∧ tsupport (packet8ProfileFourier J₂) ⊆ U \ {0}

/-- The profile pair whose source `i` carries chirality coefficient `a_i(ω)` times the profile
`J_i`, in the chirality-`ω` slot (`Bool`, `true = +`): bilinearity in the profiles
(the proof of Proposition 5.50 [`thm:sharp-source-flow`]: "Bilinearity allows complex profiles") is built in by quantifying over the
coefficient vectors; `a₁ = δ_ω`, `a₂ = δ_{ω'}` recovers the labelled pair `(ω, ω')` of the proof of Proposition 5.50 [`thm:sharp-source-flow`]. -/
noncomputable def packet8CoupledProfiles (a₁ a₂ : Bool → ℂ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
  ![fun ω => a₁ ω • J₁, fun ω => a₂ ω • J₂]

/-- The chirality `ω : Bool` (`true = +`) as a sign `±1 : ℤˣ`, the chirality labels of the native
modes (`packet9FlavorChirality_iff_packet7C3Chirality`: `true ↔ 1`). -/
def packet8ChiralitySign (ω : Bool) : ℤˣ := if ω then 1 else -1

/-- The Gaussian `v̂(k) = e^{-|𝓜⁻¹k|²/4}` of the native potential at the native momentum `k`
(the transform of the normalized Gaussian `π⁻¹ e^{-|y|²}` in adapted coordinates, `P.chartInv`;
`packet7C3_gaussian_eq`, `GMT20Inputs.lean` disclosure 3). -/
noncomputable def packet8WardGaussian (P : GMT20Parameters) (k : ℝ × ℝ) : ℝ :=
  Real.exp (-((P.chartInv k).1 ^ 2 + (P.chartInv k).2 ^ 2) / 4)

/-- The same-chirality Ward multiplier of the proof of Proposition 5.50 [`thm:sharp-source-flow`],
`c_ω(g)/(1 - τ² v̂(k)²) · conj L_ω(k)/L_ω(k)`, with `c_ω(g) = 1/(4πΔ n_ω(g)²)`, `τ = -g/(4πΔ)`
(`GMT20Parameters.tau`), `Δ = P.discriminant`, `n_ω = packet9InitialDensity D g` and
`L_ω = D̄_ω = P.dispersion ω` (the symbol of the GMT20 parameters `P = packet7C3Parameters D` of the
plane run, so that the same `P` serves the shells and the multiplier). -/
noncomputable def packet8WardSame (D : AdaptedInfraredCutoffData) (g : ℝ) (ω : Bool)
    (k : ℝ × ℝ) : ℂ :=
  let P := packet7C3Parameters D
  (1 / (4 * (Real.pi : ℂ) * (P.discriminant : ℂ) *
      packet9InitialDensity D g (packet8ChiralitySign ω) ^ 2)) /
    (1 - ((P.tau g : ℝ) : ℂ) ^ 2 * ((packet8WardGaussian P k : ℝ) : ℂ) ^ 2) *
    (starRingEnd ℂ (P.dispersion (packet8ChiralitySign ω) k) /
      P.dispersion (packet8ChiralitySign ω) k)

/-- The mixed Ward multiplier of the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`] (GMTH17 (5.11)): a constant `κ` times
`τ v̂(k)/(1 - τ² v̂(k)²)`, smooth at zero. -/
noncomputable def packet8WardMixed (D : AdaptedInfraredCutoffData) (g : ℝ) (κ : ℂ)
    (k : ℝ × ℝ) : ℂ :=
  let P := packet7C3Parameters D
  κ * ((P.tau g : ℝ) : ℂ) * ((packet8WardGaussian P k : ℝ) : ℂ) /
    (1 - ((P.tau g : ℝ) : ℂ) ^ 2 * ((packet8WardGaussian P k : ℝ) : ℂ) ^ 2)

/-- The `2 × 2` Ward multiplier in chirality: `packet8WardSame` on the diagonal, `packet8WardMixed`
with the constant `κ ω₁` off it. -/
noncomputable def packet8WardMultiplier (D : AdaptedInfraredCutoffData) (g : ℝ)
    (κ : Bool → ℂ) (ω₁ ω₂ : Bool) (k : ℝ × ℝ) : ℂ :=
  if ω₁ = ω₂ then packet8WardSame D g ω₁ k else packet8WardMixed D g (κ ω₁) k

/-! ### The three inputs -/

/-- **The Ward multiplier of the plane reference run** (producer: GMTH17
(5.10)--(5.12), (C.16)--(C.25), by differentiating the regulated generating function and taking
the cutoff limits; `eq:tested-density-ward` and the proof of Proposition 5.50 [`thm:sharp-source-flow`]).

For every pair of coefficient vectors `a₁, a₂ : Bool → ℂ` and every test pair `(ψ, J₁, J₂)` of
the proof of Proposition 5.50 [`thm:sharp-source-flow`] with Fourier support in `U \ {0}`: the plane shells of the run are absolutely
summable and shells plus integrated UV scalar equal the Ward pairing
`(2π)⁻² ∫ ψ(k) Σ_{ω₁ω₂} a₁(ω₁) a₂(ω₂) M_{ω₁ω₂}(k) dk`, the multiplier of
`packet8WardMultiplier`, at the concrete `D, g`.

The only existential is the constant `κ ω` of the mixed multiplier (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`] states
only "a constant times `τ v̂/(1 - τ² v̂²)`"), chosen before the tests.

OPEN CHOICES (none affects the consumers: they use only
`f_ω(0) ≠ 0` and smoothness, and every pairing constant is absorbed by the real symmetric `C` and
the nonzero `v`):
(a) the pairing constant `(2π)⁻²` is the source's plane pairing (the proof of Proposition 5.50 [`thm:sharp-source-flow`]) and the free-field
check `Ŝ = -(1/4π) κ̄/κ`; the source's displayed multiplier states no constant outside `c_ω(g)`;
(b) `c_ω(g) = 1/(4πΔ n_ω²)` has `n_ω⁻²` whereas `packet9BareProfileFourier` already divides each
profile by `n_ω` ( `PlaneShellCard.lean`), and the factor `d_ω/√Δ` of the proof of Proposition 5.50 [`thm:sharp-source-flow`] is
not in the native profile data: constants of type `d_ω d_{ω'}/Δ` may be missing;
(d) momentum: `L_ω = D̄_ω` and `v̂` are in the native momentum `k`; the height momentum is
`k = packet8ModeMomentum p` (`HeightMomentumConvention.lean`);
(e) the limit semantics of `packet9PlaneShell`, `packet9PlaneUVScalar` are `limUnder`: at a point
where the limit does not exist the value is junk, which can make this statement false but never
vacuous. -/
def Packet8WardMultiplierInput (D : AdaptedInfraredCutoffData) (g : ℝ) (U : Set (ℝ × ℝ)) :
    Prop :=
  ∃ κ : Bool → ℂ, ∀ (a₁ a₂ : Bool → ℂ) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    Packet8WardTestProfiles U ψ J₁ J₂ →
      Summable (fun j => ‖packet9PlaneShell D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) j‖) ∧
      (∑' j, packet9PlaneShell D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) j) +
          packet9PlaneUVScalar D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) =
        packet8PlanePairing ψ
          (fun k => ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * packet8WardMultiplier D g κ ω₁ ω₂ k)

/-- **The integrated ultraviolet scalar of the plane run** (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`] with
the proof of Lemma 5.49 [`lem:gaussian-uv-input`]: in canonical momentum `p' = 𝓜⁻¹k` the integrated
reference UV scalar for bare canonical sources is `Ŷ(p')/v̂(p')`, the numerator with a bounded first
derivative and the Gaussian denominator bounded away from zero, "its value at zero plus `O(|p|)`,
including its contact part").

The concrete `packet9PlaneUVScalar D g` of every coupled test pair is the pairing of a measurable
multiplier `UV ω₁ ω₂` with `ψ`, and `UV` is Lipschitz at zero on `U` with the constant `K`.
The plane objects are the concrete `packet9PlaneUVScalar D g`; the existential `UV` is bound to
them by the tested identity for EVERY test pair (it is determined almost everywhere on `U \ {0}`
by those values), so it cannot be chosen to absorb the lattice side.

OPEN CHOICE: the pairing constant of `packet8PlanePairing` (as for the Ward multiplier (a)); the multiplier is
stated for the labelled chirality pairs (it is the same `UV` of the integrated scalar for all
coefficient vectors by bilinearity). -/
def Packet8UVMultiplierInput (D : AdaptedInfraredCutoffData) (g : ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ (UV : Bool → Bool → ℝ × ℝ → ℂ) (K : ℝ), 0 ≤ K ∧ (∀ ω₁ ω₂, Measurable (UV ω₁ ω₂)) ∧
    (∀ (a₁ a₂ : Bool → ℂ) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles U ψ J₁ J₂ →
        packet9PlaneUVScalar D g (packet8CoupledProfiles a₁ a₂ J₁ J₂) =
          packet8PlanePairing ψ (fun k => ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ * UV ω₁ ω₂ k)) ∧
    ∀ ω₁ ω₂, ∀ k ∈ U, ‖UV ω₁ ω₂ k - UV ω₁ ω₂ 0‖ ≤ K * ‖k‖

/-- **The statement at the plane run** (`eq:smooth-source-kernel-comparison`
 at `m = 2`, `f = 0`; the producer of `eq:two-density-shell` the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`] together
with the lemma's own first-moment and local-sampling steps).

The statement `Packet9MarkedBudgetCard` (`OnBandDecomposition.lean`) is not imported
here. `Card3` stands for it as a predicate on the common data
`D, g, U` of the plane run `packet9PlaneShell D g`, `packet9PlaneUVScalar D g`. The consumer step is `eq:two-density-shell` for
`R_j = Dlat_j - Dpl_j` (`hR0`, `hR1` of `edgeSpectralExpansion_of_pointwiseDecomposition`); that step is not stated here. -/
def Packet8SharedBudgetInput
    (Card3 : AdaptedInfraredCutoffData → ℝ → Set (ℝ × ℝ) → Prop)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  Card3 D g U

end TiltedIsing.Impl.RG.Weak51
