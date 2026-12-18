-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsExplicitRate

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonTerminal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedEstimateR

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

local instance comparisonUVFieldOrderExplicitRate : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Prepare the UV Taylor estimate before the receiving frame. At the
comparison point the terminal floor supplies the ultraviolet scale guard,
and the rows can use the common decay rate of the stopped prefix. -/
theorem s8Stopped_comparisonUVRows_at_explicitRate
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {lo pressure : ℝ} (hlo : 0 < lo) (hpressure : 0 < pressure)
    (hFree : ∀ i : W.weights, pressure ≤ freeDimerPressure i.val) :
    let uv := physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports_uniformE_explicitRate
      F W S.ε hL hP S.support.property hlo hpressure hFree
    ∀ (hs : S.s.val ≤ uv.choose) (hb : S.b ≤ 1)
      (hOuter : VacuumPlanarMemberOuterCap S.P.C S.markDegree.val pressure),
    S.A.val ≤ min (min (min S.P.C.externalExponent S.P.C.rowExponent) 1 / 2)
      (pressure / 48) / 2 →
    ∃ K cUV : ℝ, 0 < K ∧ 0 < cUV ∧ ∃ β₀ : ℝ,
    ∀ (E : Finset CoefficientRgEdge) {ρ : ℝ}, 0 < ρ →
    ∃ r : ℝ, 0 < r ∧ (E.card : ℝ) * K * r ≤ 1 / 2 ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ _ : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), N ≤ p.T.scale →
    ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates) (rUV : ℝ), rUV ≠ 0 →
    let T := p.toNativeTrajectory hm critical
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let u := PhysicalT2BulkHistory.state A T.compensated
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      O (S.P.cut p.i) rUV p.G.sites E
    let aug X := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) 0)
    ∀ (selected : Fin 2 → Fin p.G.modes) (response : CoefficientRgFiniteSourceFunctional E) {c : ℝ},
    PhysicalT3TerminalGeometry p.G A u selected p.frame.J lo (2 * lo) →
    response.ultraviolet = T.uvSource → c ≤ cUV →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < ρ →
      AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2) →
    Nonempty (HmsosSampledScalarTaylorRows E r K
      (Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * A.shell.dStar.val)))
      (fun X => Complex.log (aug X / aug 0) - response.ultraviolet X)) := by
  intro uv hs hb hOuter ha
  obtain ⟨K, cUV, hK, hcUV, β₀, hRows⟩ :=
    uv.choose_spec.2 (P := S.P) hs hb hOuter S.A ha
  refine ⟨K, cUV, hK, hcUV, β₀, fun E ρ hρ => ?_⟩
  obtain ⟨r, hr, hPack, hRows⟩ := hRows E hρ
  refine ⟨r, hr, hPack, fun β hβ₀ hβ => ?_⟩
  obtain ⟨N, hRows⟩ := hRows β hβ₀ hβ
  refine ⟨N, ?_⟩
  intro Nseed p hN hm critical rUV hrUV T O A u UV aug selected response c hGeo hResponse hc hAnalytic
  have hFloor := (p.shellFloors_of_terminalGeometry selected u hGeo).2
  rw [hResponse]
  obtain ⟨rows⟩ := hRows p.ξ.property p.i (coefficientRgMovingScale S.Cd S.cd β) p.sites p.y hm critical
    hAnalytic p.T p.hT hN hFloor p.G p.unit p.frame p.hf p.member_eq rUV hrUV
  exact hmsosSampledScalarTaylorRows_factor_mono rows hK.le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Real.sqrt_nonneg _)))

end TiltedIsing.Impl.RG.Packet3

end
