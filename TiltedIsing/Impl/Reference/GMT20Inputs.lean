-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20FiniteModelInteraction
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic

/-!
# External inputs (b), (c) on the GMT20 §4 reference model

(closed Props on DEFINED objects; conventions C1–C4 of the base model). 

The closure of this file is Mathlib plus the base model
`Reference/GMT20FiniteModel{Parameters,Wick,Interaction}.lean` (and the neutral Grassmann
primitives it imports). The bridges to the project's Ward objects are in
`RG/SharpTwoEdgeWardReferenceBridge.lean`, so that this closure stays Mathlib-only.

## Statement (b): `GMT20SeparatedPointInput`, GMT20 (4.16)–(4.20), arXiv:1904.07526

* Source: GMT20 (4.16)–(4.20): for small `λ∞`, the cutoff-removed, infinite-volume
 correlations satisfy (4.17) `S^{(1,1)}_{R,ω,ω}(x,0) = 1/(4π²Z²(1-τ²)φ̄_ω(x)²) + R₁(x)` and
 (4.19) `S^{(2,2)}_{R,ω,-ω}(x,0) = B̄/(4π²Z²|φ̄_ω(x)|^{2ν}) + R₂(x)`, with (4.18)
 `τ = -λ∞/(4πΔ)`, (4.20) `ν = (1-τ)/(1+τ)`, `|R₁(x)| ≤ C|x|^{-3}`, `|R₂(x)| ≤ C|x|^{-2-θ}`;
 `θ = 1/2` is fixed in GMT20 . "B̄ is an analytic function of λ∞, Z, ᾱ_ω, β̄_ω,
 which is equal to 1 at λ∞ = 0." The existence of the limits is asserted at GMT20 §4
 "from the construction … [6, Sect. 3 and 4]" (BFM09, arXiv:0811.3218).
* Lean: `∀ P, ∃ ε > 0 (ε ≤ 4πΔ), ∃ B analytic at 0 with B 0 = 1, ∀ λ, |λ| < ε → ∃ C,
 ∀ ω x, |x| ≥ 1 → (the iterated limit lim_L lim_N of the same-chirality density correlation
 exists and is within C|x|^{-3} of (4.17)) ∧ (the iterated limit of the opposite mass
 correlation exists and is within C|x|^{-5/2} of (4.19))`.
* Quantifier order: `P` first, then the threshold `ε` and the analytic `B` (depending on `P`
 only), then `λ`, then `C` (depending on `P, λ`: the source's `C_g`), then `ω, x`.
* Disclosures:
 1. Domain: `|x| ≥ 1` only, not every `x ≠ 0` (the upstream composite-insertion
 qualification, (b); the consumers need `x ∈ ℤ² ∖ {0}`).
 2. `ε ≤ 4πΔ` makes `|τ| < 1`; harmless under `∃ ε`.
 3. Iterated limit: first `N → ∞` at fixed `L`, then `L → ∞` along the reals, with eventual
 `PartitionNonzero` (first in `N`, for all large `L`; convention C3 ).
 4. Conventions C1–C4 of the base model: periodized potential (C1); `partitionFunction` is
 (4.9) at `φ = 0`, Grassmann sources `φ` not implemented (C2); `expectation` uses
 `x / 0 = 0`, hence the explicit `PartitionNonzero` (C3); the density correlation is the
 connected formula of (4.15) (C4), not `∂²log` of `partitionFunction`.
 5. Only two channels of (4.16) are stated: the same-chirality density (4.17) and the opposite
 mass (4.19). `G^{(2)}`, `G^{(2,1)}` and the other `S^{(j,j)}` are not.
 6. Only analyticity of `B` in `λ` at `0` is kept (the source's analyticity in
 `Z, ᾱ, β̄` is not used by the consumers).
* Sanity check at `λ = 0` (HEURISTIC, by hand): with `φ̄_{-ω} = conj φ̄_ω` and the oddness of
 the free propagator, the free mass correlation is `+1/(4π²Z²|φ̄_ω(x)|²)`, consistent with
 `B(0) = 1` and with the sign of (4.17).

## Statement (c): `GMT20DensityWardInput`, the nonzero-momentum density Ward system

* Source: GMTH17 (5.11) (arXiv:1612.01274), cited
 by the manuscript; BM10 (39) (arXiv:0907.2837), not checked locally. Form:
 `D_ω Ŝ_{ω,ω}(p) - τ v̂(p) D_{-ω}(p) Ŝ_{-ω,ω}(p) + (Z^{(1)})²/(8πZ²) D_{-ω}(p) = 0` and
 `D_{-ω}(p) Ŝ_{-ω,ω}(p) - τ v̂(p) D_ω(p) Ŝ_{ω,ω}(p) = 0`, "in the limit of removed cut-offs",
 for small `λ∞` and `p ≠ 0`; GMTH17 works in the square chart (`Δ = 2` there, consistent
 with (4.18)).
* Lean: `∀ P, ∃ ε > 0 (ε ≤ 4πΔ), ∀ λ, |λ| < ε → ∃ c, ∀ ω L₀ m, L₀ > 0 → m ≠ 0 → ∃ Sd Sm`
 (the two iterated commensurate limits of the finite Fourier readouts) satisfying the two
 linear equations at `p = M(2π/L₀)m`.
* Disclosures:
 1. **The constant `c` is EXISTENTIAL where the source fixes it.** The source's value is
 `c = (Z^{(1)})²/(8πZ²)`. `Z^{(1)}` is the cutoff-removed density renormalization, an
 OUTPUT of the multiscale construction; the base model defines no such object (renormalization constants are
 outputs, not fields), so the source's `c` cannot be written
 on the defined objects without first constructing `Z^{(1)}`. `c` depends on `P` and `λ`
 (it is chosen after `λ`), and is uniform in `ω, L₀, m`. The manuscript uses only that
 the mixed solution `-c τv̂/(1 - τ²v̂²)` is a Schwartz function of `p`.
 2. Readout: `Ŝ` is the finite Fourier coefficient `∫_Λ e^{-ip·x} S_{L,N}(x,0) dx` (GMTH17's
 convention `S(x,y) = ∫ dp/(2π)² e^{ip(x-y)} Ŝ(p)`), first `N → ∞`, then `L = jL₀`,
 `j → ∞`, on which `p` is a periodic momentum. GMTH17 defines `Ŝ` as the transform of the
 limit; the two can differ only by contact terms at `p = 0`, which is excluded.
 3. Potential: `v̂(p) = e^{-|M⁻¹p|²/4}`, the transform of the normalized Gaussian
 `π⁻¹e^{-|y|²}` in adapted coordinates (manuscript §5.7.2 [`sec:height-covariance`]; the base model's
 `gaussianPotential`).
 4. Conventions C1–C4 of the base model apply, as for (b).
-/

@[expose] public section



namespace TiltedIsing.Impl.Reference
namespace GMT20Parameters

open Filter Topology

/-- `φ̄_ω(x) = ω(β̄_ω x₁ - ᾱ_ω x₂)` (GMT20, line after (4.17)). -/
noncomputable def phiBar (P : GMT20Parameters) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  ((w : ℤ) : ℂ) * (P.betaBar w * x.1 - P.alphaBar w * x.2)

/-- GMT20 (4.18): `τ = -λ∞/(4πΔ)`. -/
noncomputable def tau (P : GMT20Parameters) (lam : ℝ) : ℝ :=
  -lam / (4 * Real.pi * P.discriminant)

/-- GMT20 (4.20): `ν = (1 - τ)/(1 + τ)`. -/
noncomputable def nu (P : GMT20Parameters) (lam : ℝ) : ℝ :=
  (1 - P.tau lam) / (1 + P.tau lam)

/-- The iterated limit `lim_{L→∞} lim_{N→∞}` of GMT20 (4.16), with eventual membership in the
nonzero-partition domain (first in `N`, for all large `L`; convention C3). -/
def IteratedCutoffLimit (P : GMT20Parameters) (lam : ℝ) (F : ℝ → ℤ → ℂ) (S : ℂ) : Prop :=
  ∃ U : ℝ → ℂ, (∀ᶠ L in atTop, (∀ᶠ N in atTop, P.PartitionNonzero L N lam) ∧
      Tendsto (fun N => F L N) atTop (𝓝 (U L))) ∧ Tendsto U atTop (𝓝 S)

/-- **Input (b): GMT20 (4.16)–(4.20)** (separated-point density and mass correlations at
small coupling), on the defined finite reference model. -/
def GMT20SeparatedPointInput : Prop :=
  ∀ P : GMT20Parameters, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 * Real.pi * P.discriminant ∧
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 1 ∧
    ∀ lam : ℝ, |lam| < ε → ∃ C : ℝ, ∀ (w : ℤˣ) (x : ℝ × ℝ), 1 ≤ planeNorm x →
      (∃ S : ℂ, P.IteratedCutoffLimit lam
          (fun L N => P.densityCorrelation L N lam 0 w w x 0) S ∧
        ‖S - 1 / (4 * (Real.pi : ℂ) ^ 2 * (P.Z : ℂ) ^ 2 * (1 - (P.tau lam : ℂ) ^ 2) *
            P.phiBar w x ^ 2)‖ ≤ C * planeNorm x ^ (-3 : ℝ)) ∧
      (∃ S : ℂ, P.IteratedCutoffLimit lam
          (fun L N => P.densityCorrelation L N lam 1 w (-w) x 0) S ∧
        ‖S - B lam / (4 * (Real.pi : ℂ) ^ 2 * (P.Z : ℂ) ^ 2 *
            ((‖P.phiBar w x‖ ^ (2 * P.nu lam) : ℝ) : ℂ))‖ ≤
          C * planeNorm x ^ (-(5 / 2) : ℝ))

/-- The finite Fourier readout `∫_Λ e^{-ip·x} S^{(1,1;L,N)}_{ω,ω'}(x,0) dx` (GMTH17 (5.7)
convention `S(x,y) = ∫ dp/(2π)² e^{ip(x-y)} Ŝ(p)`). -/
noncomputable def densityFourierReadout (P : GMT20Parameters) (L : ℝ) (N : ℤ) (lam : ℝ)
    (w w' : ℤˣ) (p : ℝ × ℝ) : ℂ :=
  P.torusIntegral L
    (fun x => Complex.exp (-Complex.I * (dot p x : ℂ)) * P.densityCorrelation L N lam 0 w w' x 0)

/-- The iterated limit along the commensurate volumes `L = j L₀` (on which `p = M(2π/L₀)m` is a
periodic momentum), first in `N`, with eventual nonzero partition value. -/
def IteratedCommensurateLimit (P : GMT20Parameters) (lam L₀ : ℝ) (F : ℕ → ℤ → ℂ) (S : ℂ) :
    Prop :=
  ∃ U : ℕ → ℂ, (∀ᶠ j : ℕ in atTop, (∀ᶠ N in atTop, P.PartitionNonzero ((j : ℝ) * L₀) N lam) ∧
      Tendsto (fun N => F j N) atTop (𝓝 (U j))) ∧ Tendsto U atTop (𝓝 S)

/-- **Input (c): the nonzero-momentum density Ward system** (GMTH17 (5.11), BM10 (39)),
in GMT20's chart: `D_ω Ŝ_{ω,ω} - τ v̂ D_{-ω} Ŝ_{-ω,ω} = -c D_{-ω}`,
`D_{-ω} Ŝ_{-ω,ω} - τ v̂ D_ω Ŝ_{ω,ω} = 0` at every nonzero momentum `p = M(2π/L₀)m`. -/
def GMT20DensityWardInput : Prop :=
  ∀ P : GMT20Parameters, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 * Real.pi * P.discriminant ∧
    ∀ lam : ℝ, |lam| < ε → ∃ c : ℂ, ∀ (w : ℤˣ) (L₀ : ℝ) (m : ℤ × ℤ), 0 < L₀ → m ≠ 0 →
      ∃ Sd Sm : ℂ,
        P.IteratedCommensurateLimit lam L₀ (fun j N => P.densityFourierReadout ((j : ℝ) * L₀) N
          lam w w (P.chart ((2 * Real.pi / L₀) • ((m.1 : ℝ), (m.2 : ℝ))))) Sd ∧
        P.IteratedCommensurateLimit lam L₀ (fun j N => P.densityFourierReadout ((j : ℝ) * L₀) N
          lam (-w) w (P.chart ((2 * Real.pi / L₀) • ((m.1 : ℝ), (m.2 : ℝ))))) Sm ∧
        P.dispersion w (P.chart ((2 * Real.pi / L₀) • ((m.1 : ℝ), (m.2 : ℝ)))) * Sd -
            (P.tau lam : ℂ) * ((Real.exp (-((2 * Real.pi / L₀) ^ 2 *
              ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) / 4) : ℝ) : ℂ) *
            P.dispersion (-w) (P.chart ((2 * Real.pi / L₀) • ((m.1 : ℝ), (m.2 : ℝ)))) * Sm =
          -c * P.dispersion (-w) (P.chart ((2 * Real.pi / L₀) • ((m.1 : ℝ), (m.2 : ℝ)))) ∧
        P.dispersion (-w) (P.chart ((2 * Real.pi / L₀) • ((m.1 : ℝ), (m.2 : ℝ)))) * Sm -
            (P.tau lam : ℂ) * ((Real.exp (-((2 * Real.pi / L₀) ^ 2 *
              ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) / 4) : ℝ) : ℂ) *
            P.dispersion w (P.chart ((2 * Real.pi / L₀) • ((m.1 : ℝ), (m.2 : ℝ)))) * Sd = 0

end GMT20Parameters
end TiltedIsing.Impl.Reference
