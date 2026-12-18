-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRootsDiffMassNotKeptTwo
import Mathlib.Tactic

/-! # The chart mass of the difference of the kept and all-inputs rows

`uvPlaneRows_chartMass_le_of_notKept` combines the row-level reduction
(`uvPlaneRows_chartMass_finset_le`), the per-external-count datum bound
(`uvPlaneRootsDiffMass_le_of_notKept_two`, with pin `0` at the origin) and the geometric series
(`uvPlane_chartSeries_le`). For `V`-restricted children over the kept inputs `Zs` (`Ka`) and over all
inputs `A` (`Kb`), and a finite set `I` of primitive orders and anchored coordinates with
`q.1 + 1 ≤ K`, the chart mass of the difference of the readback rows is at most
`E` times an explicit constant, where `E = exp (-c √(s min (R, N-1)))` is the decay of the inputs
that are not kept. The hypotheses are exactly those of the datum theorem with `x₀ = 0`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- **The chart mass of the difference of the readback rows.** -/
theorem uvPlaneRows_chartMass_le_of_notKept
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree,
      ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (V : Finset Pt) (K : ℕ)
    (Zs : Finset TorusFirstTreesPlanarInput)
    (hord : ∀ j : UVPlaneFastRawAddress A O b, uvPlaneFastAddressOrder j ≤ K)
    (Ka Kb : ℕ → SourceRGRawKernel)
    (hKa : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Ka z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z ∧
          uvPlaneFastAddressInPatterns Zs j then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    (hKb : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Kb z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    (c₀ : Pt) (ρ₀ R N : ℝ)
    (hρ₀ : firstIntegrationLatticeLength ((0 : Pt) - c₀) ≤ ρ₀)
    (hnk : ∀ P ∈ A, P ∉ Zs → vacuumPlanarAllocatedAmplitude D β ξ weights P [] ≠ 0 →
      (∃ a ∈ P.support,
        ρ₀ + 6 * R ≤ firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - c₀)) ∨
        N ≤ (P.edges.card : ℝ))
    {T : RGTorusShape} (Gr : CoefficientRgSampledPhysicalGrid T)
    (D₀ : AdaptedInfraredCutoffData) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : 8 * (ρ * Real.sqrt s / t) < 1)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) (hI : ∀ q ∈ I, q.1 + 1 ≤ K) :
    ∑ q ∈ I, ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s q.2) *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) (q.1 + 1) q.2‖ₑ ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * min R (N - 1)))) *
        (ENNReal.ofReal ((s⁻¹) ^ 2) *
            (cap + (cap + (ENNReal.ofReal (t^2) *
                ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)))/2) /
              ((1 - 512*(ENNReal.ofReal t)⁻¹^2*(2*((Fintype.card JetLeg : ℝ≥0∞) *
                    ENNReal.ofReal (Ci/s)))*
                  (cap + (ENNReal.ofReal (t^2) *
                    ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)))/2)) *
                (1 - 1024*(ENNReal.ofReal t)⁻¹^2*ENNReal.ofReal (Cg*s)))) *
            (ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)) ^ 2 *
              (1 - ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)))⁻¹) +
          ENNReal.ofReal (uvPlaneChartCoef ρ s 0) *
            (ENNReal.ofReal (t^2) *
              ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ))) /
            ENNReal.ofReal (t ^ 2)) := by
  have hs : 0 < s := G.scale_pos
  refine (uvPlaneRows_chartMass_finset_le Gr D₀ g V K Ka Kb hκ hρ hs.le I hI).trans ?_
  refine le_trans (ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl
    (uvPlaneRootsDiffMass_le_of_notKept_two D β ξ weights fast emit site loc sites u A O hsite y g G
      hκ hc ht cap hCap V K Zs hord Ka Kb hKa hKb (e := n + 2) (by omega) (0 : Fin (n + 2)) 0 c₀
      ρ₀ R N hρ₀ hnk)) ?_
  exact uvPlane_chartSeries_le hρ hs ht hr _ cap _ _

end TiltedIsing.Impl.RG.Packet3
