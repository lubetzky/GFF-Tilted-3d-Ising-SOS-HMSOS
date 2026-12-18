-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PlaneShellCard
import Mathlib.Tactic

/-! # Reflected height-to-native chart

Corrected sibling of `Packet9TestedScalarBoundsAt` and
`Packet9TestedScalarBoundsCard`. The lattice samples remain `packet9LatticeProfiles a k`.
In both plane scalars, the transported source is pulled back by
`SchwartzMap.compCLMOfContinuousLinearEquiv ℂ packet8ModeMomentum.toContinuousLinearEquiv`.
The native cell basis is `e₁, -e₂`, hence native momentum `k = R p` for height momentum `p`,
where `R(x₀,x₁) = (x₀,-x₁)` (§5.5.3 [`sec:fixed-sector-limit`]). The recursion, scale alignment
and chirality dictionary are unchanged.
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Grassmann
open TiltedIsing.Impl.Reference

/-- The two tested scalar bounds at fixed selected data, with the shared height-to-native pullback in both plane
scalars. The lattice profiles are unchanged from `Packet9TestedScalarBoundsAt` (§5.5.3 [`sec:fixed-sector-limit`], `k = R p`). -/
def Packet9TestedScalarBoundsAtR
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      ∀ _ha : Packet10UniformAnnularEdgeProfiles ε R S a, ∀ k : ℕ+, k₀ ≤ k →
        ∀ J : ℕ, 1 ≤ ((k : ℕ) : ℝ) * infraredScale D.shell J →
          ((k : ℕ) : ℝ) * infraredScale D.shell J < 2 →
        let A := packet9LatticeProfiles a k
        let Jp : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
          fun i ω => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            packet8ModeMomentum.toContinuousLinearEquiv (packet9TransportedSource c (a i) k ω)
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

/-- The selected-law wrapper for the corrected sibling, preserving the ties and
the single selection shared with the response record. -/
def Packet9TestedScalarBoundsCardR (F : Weak51.Family) (sel : Packet8NativeLawSelection F) :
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
        Packet9TestedScalarBoundsAtR B (sel.trajectory β hβ hb x y hx).native
          (R.coupling (sel.trajectory β hβ hb x y hx).quarticLimit)
          (packet9ChiralityTransport (sel.trajectory β hβ hb x y hx).native M.c)

end TiltedIsing.Impl.RG.Weak51
end
