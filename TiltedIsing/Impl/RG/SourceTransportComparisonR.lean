-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SourceTransportComparison
public import TiltedIsing.Impl.RG.PlaneShellCard
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

/-! # Reflected native finite-cutoff comparison 

The reflected sibling of `Packet9FiniteCutoffSignedDensity`. The physical lattice derivative
continues to sample `packet9LatticeProfiles a k`. Its native reference cutoff instead receives
the same height-to-native pullback as the corrected statement: `Jᵣ = H(packet9TransportedSource c a k)`.
Here `H f = f ∘ R`, `R(x₀,x₁) = (x₀,-x₁)`, and `k = R p` (§5.5.3 [`sec:fixed-sector-limit`]).
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference

/-- Pull a height-coordinate transported profile back to native mode coordinates. -/
noncomputable def packet9TransportedSourceR (c : Fin 3 → Bool → ℂ) (a : EdgeSourceProfiles)
    (k : ℕ+) (ω : Bool) : 𝓢(ReferenceSamplingPlane, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ packet8ModeMomentum.toContinuousLinearEquiv
    (packet9TransportedSource c a k ω)

/-- Reflection composes the Fourier transform with the same isometric reflection. -/
theorem packet9TransportedSourceR_fourier_eq (c : Fin 3 → Bool → ℂ) (a : EdgeSourceProfiles)
    (k : ℕ+) (ω : Bool) :
    (𝓕 (⇑(packet9TransportedSourceR c a k ω) : ReferenceSamplingPlane → ℂ)) =
      (𝓕 (⇑(packet9TransportedSource c a k ω) : ReferenceSamplingPlane → ℂ)) ∘
        packet8ModeMomentum := by
  funext p
  rw [packet9TransportedSourceR, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact Real.fourier_comp_linearIsometry packet8ModeMomentum
    (⇑(packet9TransportedSource c a k ω)) p

/-- The reflected transported source still has compact Fourier support. -/
theorem packet9TransportedSourceR_fourier_hasCompactSupport {m : ℕ} {ε R : ℝ}
    {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (c : Fin 3 → Bool → ℂ) (k : ℕ+)
    (i : Fin m) (ω : Bool) :
    HasCompactSupport
      (𝓕 (⇑(packet9TransportedSourceR c (a i) k ω) : ReferenceSamplingPlane → ℂ)) := by
  rw [packet9TransportedSourceR_fourier_eq]
  exact (packet9_transportedSource_fourier_hasCompactSupport ha c k i ω).comp_homeomorph
    packet8ModeMomentum.toHomeomorph

/-! ### The finite-cutoff signed-density comparison -/

/-- Reflected sibling of `Packet9FiniteCutoffSignedDensity` (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). The annular
profile hypotheses, quantifiers, and sampled physical lattice derivative are unchanged. Only the
native reference cutoff uses the pullback `Hf = f ∘ R`, with `k = R p` (§5.5.3 [`sec:fixed-sector-limit`]). -/
def Packet9FiniteCutoffSignedDensityR
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hT : ∀ i, (T i).det ≠ 0)
    (c : Fin 3 → Bool → ℂ) (g : ℂ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      ∀ ha : Packet10UniformAnnularEdgeProfiles ε R S a, ∀ k : ℕ+, k₀ ≤ k →
        ∀ᶠ i : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ F : Finset CoefficientRgEdge in atTop,
          ‖iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0
              (fun j e => smoothSource_latticeProfile ((k : ℕ) : ℝ)
                (packet9ComplexProfile (a j) k) e.val) -
            referenceLatticeHigherAnnularCutoff P χ (T i) (hT i)
              (fun j ω => packet9TransportedSourceR c (a j) k ω)
              (fun j ω => packet9TransportedSourceR_fourier_hasCompactSupport ha c k j ω)
              N g‖ ≤ C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))

end TiltedIsing.Impl.RG.Weak51
end
