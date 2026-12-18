-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Annular tests for the signed coefficient

R2 uses the equal-chirality correlation in the GMT20 separated-point input on the physical
plane. The UV term and each shell increment are tested before removing
the two cutoffs, in UV-then-volume order.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- One point field in the high-mode carrier of the native restart.
The Fourier phase is in the physical position units of the GMT20 separated-point input. -/
noncomputable def packet7C3PointField (G : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (p : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    Alg (irDim (gmt20NativeUVRadius N) L) :=
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes b L,
    if packet7C3UVProfile.cutoff P L N n = 0 then 0
    else P.modePhase L p n x • phiMode b L p n w

/-- The normalized logarithm's two independent diagonal insertions after
integration down to the retained cutoff at depth `k`. The two insertions
keep their order, with no factorial on their mixed derivative. -/
noncomputable def packet7C3BandDensity (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (k : ℕ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G / (2 : ℝ)^k
  let W := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let ρ (y : ℝ × ℝ) := substitute
    (packet7C3PointField G L N true w y * packet7C3PointField G L N false w y)
  let f (A : Alg (irDim b L)) := scalarPart (partialWick
    (gmt20NativeUVCovariance P packet7C3UVProfile c L N) A)
  f (W * ρ x * ρ 0) / f W - (f (W * ρ x) / f W) * (f (W * ρ 0) / f W)

/-- A smooth compact test in the region covered by the separated point input.
Compactness and the lower radial bound place it in a compact annulus. -/
def Packet7C3AnnularTest (ψ : (ℝ × ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    tsupport ψ ⊆ {x | 1 ≤ GMT20Parameters.planeNorm x}

/-- The leading signed same-chirality kernel in the GMT20 separated-point input. -/
noncomputable def packet7C3LeadingDensity (G : AdaptedInfraredCutoffData)
    (g : ℝ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  let P := packet7C3Parameters G
  1 / (4 * (Real.pi : ℂ)^2 * (P.Z : ℂ)^2 * (1 - (P.tau g : ℂ)^2) * P.phiBar w x^2)

/-- The separated-point error estimate applies to every representative of
the exact iterated limit. The small coupling radius is chartwise. -/
theorem packet7C3LeadingDensity_of_separatedPointInput
    (h9 : GMT20SeparatedPointInput) (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 * Real.pi * P.discriminant ∧
      ∀ g, |g| < ε → ∃ C : ℝ, ∀ (w : ℤˣ) (x : ℝ × ℝ),
        1 ≤ GMT20Parameters.planeNorm x → ∀ S : ℂ,
          P.IteratedCutoffLimit g (fun L N => P.densityCorrelation L N g 0 w w x 0) S →
          ‖S - packet7C3LeadingDensity G g w x‖ ≤ C * GMT20Parameters.planeNorm x ^ (-3 : ℝ) := by
  intro P
  obtain ⟨ε, hε, hbound, _, _, _, hinput⟩ := h9 P
  refine ⟨ε, hε, hbound, fun g hg => ?_⟩
  obtain ⟨C, hC⟩ := hinput g hg
  refine ⟨C, fun w x hx S hS => ?_⟩
  obtain ⟨T, hT, herror⟩ := (hC w x hx).1
  obtain ⟨U, hU, hUS⟩ := hS
  obtain ⟨V, hV, hVT⟩ := hT
  have hUV : U =ᶠ[atTop] V := by
    filter_upwards [hU, hV] with L hU hV
    exact tendsto_nhds_unique hU.2 hV.2
  have hST : S = T := tendsto_nhds_unique hUS (hVT.congr' hUV.symm)
  rw [hST]
  exact herror

/-- A nonzero nonnegative test in a phase sector of width strictly less
than π/2. After rotation by a unit phase, the signed kernel on the support
lies in a cone with half-angle strictly smaller than π/4. -/
def Packet7C3SectorTest (A : (ℝ × ℝ) → ℂ) (φ : (ℝ × ℝ) → ℝ) : Prop :=
  Packet7C3AnnularTest φ ∧ (∀ x, 0 ≤ φ x) ∧ φ ≠ 0 ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      ∀ x ∈ tsupport φ, 0 < (z * A x).re ∧ |(z * A x).im| ≤ t * (z * A x).re

/-- The mass-preserving dyadic dilate of the sector test. -/
noncomputable def packet7C3DyadicTest (φ : (ℝ × ℝ) → ℝ) (j : ℕ) (x : ℝ × ℝ) : ℝ :=
  ((4 : ℝ)^j)⁻¹ * φ (((2 : ℝ)^j)⁻¹ • x)

/-- R2, tested form. For each chart the pointwise input is used on an overlap
interval that may depend on the chart. On that interval, every annular test has
the signed UV-plus-shell readout. One sector test per chirality has the
independent native dyadic factorization with nonzero signed coefficient. -/
def Packet7C3NativeSignedDyadicCoefficient {ι : Type*}
    (G : ι → AdaptedInfraredCutoffData) (r : ℝ) (rho : ι → ℤˣ → ℝ → ℝ) : Prop :=
  ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∀ i,
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r' ∧ ∀ w : ℤˣ,
      ∃ φ : (ℝ × ℝ) → ℝ, ∃ Cfree : ℝ, 0 < Cfree ∧ ∀ g, |g| < ε →
        let P := packet7C3Parameters (G i)
        let F := fun L N x => P.densityCorrelation L N g 0 w w x 0
        let K := fun L N k => packet7C3BandDensity (G i) g L N k w
        ∃ S₉ : (ℝ × ℝ) → ℂ,
          (∀ x, 1 ≤ GMT20Parameters.planeNorm x → P.IteratedCutoffLimit g
            (fun L N => F L N x) (S₉ x)) ∧
          (∀ ψ : (ℝ × ℝ) → ℝ, Packet7C3AnnularTest ψ →
            let pair := fun f : (ℝ × ℝ) → ℂ => ∫ x, f x * (ψ x : ℂ)
            ∃ C : ℂ, ∃ W : ℕ → ℂ,
              Integrable (fun x => S₉ x * (ψ x : ℂ)) ∧
              P.IteratedCutoffLimit g (fun L N => pair (F L N)) (pair S₉) ∧
              P.IteratedCutoffLimit g (fun L N => pair (K L N 0)) C ∧
              (∀ k, P.IteratedCutoffLimit g
                (fun L N => pair (fun x => K L N (k+1) x - K L N k x)) (W k)) ∧
              HasSum W (pair S₉ - C)) ∧
          Packet7C3SectorTest (packet7C3LeadingDensity (G i) g w) φ ∧
          ∃ (B : ℂ) (e : ℕ → ℂ),
            B ≠ 0 ∧ ‖B - ∫ x, packet7C3LeadingDensity (G i) 0 w x * (φ x : ℂ)‖ ≤
              Cfree * |g| ∧ Tendsto e atTop (𝓝 0) ∧
            ∀ᶠ j : ℕ in atTop,
              (4 : ℂ)^j * (∫ x, S₉ x * (packet7C3DyadicTest φ j x : ℂ)) =
                (rho i w g : ℂ)^(2*j) * (B + e j)

end TiltedIsing.Impl.Reference
