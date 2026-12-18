-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRootsDiffMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffMassNotKeptSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumRootSeriesTwo
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRootCarryMassNotKept
import Mathlib.Tactic

/-! # The roots of the ordered field summand at two or more external legs, with the carry

`uvPlaneRootsDiffMass_le_of_notKept_two`: for `e ≥ 2` external legs, the order-summed weighted pinned
mass of the difference of the tagged roots (`uvPlaneRootsDiffMass`) between the children over `A`
and those over the subset `Zs` of kept inputs is at most the mass of the carry roots plus
`2^(3e-2) e! T^e (E (cap + Q/2)) / ((1 - 512 T^2 (2C)(cap + Q/2))(1 - 1024 T^2 G))`, where `T = 1/t` and
`E = exp(-c sqrt(s min(R, N-1)))` is the decay of the inputs outside `Zs`. This combines
`uvPlaneRootsDiffMass_le`, `uvPlaneDatum_diffMass_sum_le_of_notKept` (at `e = d.external`) and
`uvPlaneDatum_rootSeries_le_two`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- **The roots at two or more external legs.** -/
theorem uvPlaneRootsDiffMass_le_of_notKept_two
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
    {e : ℕ} (he : 2 ≤ e) (pin : Fin e) (x₀ c₀ : Pt) (ρ R N : ℝ)
    (hρ : firstIntegrationLatticeLength (x₀ - c₀) ≤ ρ)
    (hnk : ∀ P ∈ A, P ∉ Zs → vacuumPlanarAllocatedAmplitude D β ξ weights P [] ≠ 0 →
      (∃ a ∈ P.support,
        ρ + 6 * R ≤ firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - c₀)) ∨
        N ≤ (P.edges.card : ℝ)) :
    uvPlaneRootsDiffMass g V K Ka Kb κ s pin x₀ ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * min R (N - 1)))) *
        (((e.factorial : ℝ≥0∞) * cap + (if e = 2 then ENNReal.ofReal (t^2) *
          ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)) else 0)) /
          ENNReal.ofReal (t^e)) +
      (2^(3*e-2) * (e.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹^e *
        (ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * min R (N - 1)))) *
          (cap + (ENNReal.ofReal (t^2) *
            ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)))/2))) /
      ((1 - 512*(ENNReal.ofReal t)⁻¹^2*(2*((Fintype.card JetLeg : ℝ≥0∞) *
            ENNReal.ofReal (Ci/s)))*
          (cap + (ENNReal.ofReal (t^2) *
            ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)))/2)) *
        (1 - 1024*(ENNReal.ofReal t)⁻¹^2*ENNReal.ofReal (Cg*s))) := by
  have hCg : 0 ≤ Cg * s := (mul_pos G.gram_pos G.scale_pos).le
  refine (uvPlaneRootsDiffMass_le g V K Ka Kb κ s pin x₀).trans (add_le_add
    (uvPlaneRootCarryMass_le_of_notKept D β ξ weights fast emit site loc sites u A O hsite y G.scale_pos hc ht cap
      hCap V K Zs hord Ka Kb hKa hKb he pin x₀ c₀ ρ R N hρ hnk) ?_)
  refine uvPlaneDatum_rootSeries_le_two e he ht
    (ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * min R (N - 1))))) cap
    (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)))
    (ENNReal.ofReal (Cg*s)) ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))
    (fun R k d => uvPlaneRootDatumMass g d.val V K Ka Kb κ s pin x₀) ?_
  rintro r k ⟨d, hd, hk⟩
  subst hd
  refine le_trans (uvPlaneDatum_diffMass_sum_le_of_notKept D β ξ weights fast emit site loc sites u
    A O hsite y g G hκ hc ht cap hCap d V K Zs hord Ka Kb hKa hKb pin x₀ c₀ ρ R N hρ hnk) ?_
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun σ _ =>
    Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun l _ => le_of_eq ?_))
  unfold uvPlaneDatumTerm
  rw [ENNReal.ofReal_pow hCg]

end TiltedIsing.Impl.RG.Packet3
