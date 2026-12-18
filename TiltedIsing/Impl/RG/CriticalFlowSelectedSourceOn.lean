-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowSelectedSource
public import TiltedIsing.Impl.RG.CoefficientRgSectorScopedCylinderOn
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalEqualDensityOn
import TiltedIsing.Impl.RG.CriticalFlowCofinalTori

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Set Topology Transfer Weak51

/-- Select the chart law and native germ at each slope in the weak theorem. -/
theorem physicalPacketFive_selectedLaw_of_scopedLawOn_and_t3
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hlocal : CoefficientRgCanonicalLawAtRateScopedOn F.D F.K F.range (1 / 2)) (H : ℝ) (hH : F.D.shapeConstant ≤ H) :
    ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K)
      (U : Set (ℝ × ℝ)) (NP : ℕ)
      (data : CoefficientRgCanonicalPressureTailData (F.D.slice β) hb
        (coefficientRgSlopeMemSlice F.range hx β) U NP),
      IsCompact U → (∀ v (hv : v ∈ U), data.weights v hv ∈ W.weights) →
      ∀ (d b : ℝ), 0 < b → PhysicalPacketFiveSectorSourceInputs data H b →
      (∀ v (hv : v ∈ U), ∃ T : Packet8NativeTrajectoryAt hb hx (data.weights v hv) d,
        T.IsMatched ∧ Nonempty (PhysicalPacketFiveNativeSourceComparisonAt T H)) →
      ∃ (v : ℝ × ℝ) (hv : v ∈ U) (T : Packet8NativeTrajectoryAt hb hx (data.weights v hv) d),
        let ν := data.law v hv
        (∀ i, lozengeOrientationDensity ν i = coefficientRgDensity x y i) ∧
        HmsosMixingLozengeLaw ν ∧
        CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
          (coefficientRgSlopeMemSlice F.range hx β) ν ∧
        Packet8NativeSelectedMemberAt ν T ∧
        (∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E)) ∧
        ∀ e : Fin 4 → CoefficientRgEdge,
          (coefficientRgEdgeCumulant ν 4 e : ℂ) =
            24 * coefficientRgSourceTupleReadout (fun E => T.sourceLimit (E := E)) e := by
  obtain ⟨κ, hκ, rE, CE, hrE, _, βcmp, _, hcmp⟩ :=
    coefficientRgCanonicalCylinderComparison_of_scopedLawOn hlocal W
  obtain ⟨βeq, _, heq⟩ := coefficientRgCanonicalEqualDensity_of_localLimitOn hlocal W
  filter_upwards [eventually_ge_atTop βcmp, eventually_ge_atTop βeq,
    coefficientRgSelectedSectorSequence_nonempty_of_containsDiagonalTori hF.2.2.2] with β hβcmp hβeq hcof
  intro hb x y hx U NP data hU hW d b hbMass hsector hproduce
  obtain ⟨hxpos, hypos⟩ := hF.1.2 (x, y) hx
  obtain ⟨Q⟩ := hcof hx hxpos hypos
  let T (k : ℕ+) := coefficientRgSelectedDiagonalTorus (F.D.slice β)
    (Q.period k) (Q.firstWinding k) (Q.secondWinding k) (Q.member k)
  have hT (k : ℕ+) : T k ∈ (F.D.slice β).tori :=
    coefficientRgSelectedDiagonalTorus_mem _ _ _ _ (Q.member k)
  have hs : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop := by
    simpa only [T, coefficientRgSelectedDiagonalTorus_scale] using Q.cofinal
  have hcofinal : ∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.D.slice β).tori) ∧
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop := ⟨T, hT, hs⟩
  obtain ⟨Ncan, hcmp⟩ := hcmp β hβcmp hb
  have hpoint (v : ℝ × ℝ) (hv : v ∈ U) : HmsosMixingLozengeLaw (data.law v hv) ∧
      CoefficientRgCanonicalCylinderComparisonAt hb (coefficientRgSlopeMemSlice F.range hx β)
        (data.weights v hv) (data.law v hv) rE CE Ncan κ := by
    obtain ⟨ν, hmix, _, hcomparison⟩ := hcmp hcofinal (x, y) hx (data.weights v hv) (hW v hv)
    rw [hcomparison.unique _ (data.canonical_limit v hv)]
    exact ⟨hmix, hcomparison⟩
  have hshape (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori) : rgTorusShapeNorm T ≤ H :=
    ((F.D.slice β).bounded_shape T hT).trans ((F.D.shapeConstant_bound β hb).trans hH)
  exact physicalPacketFive_selectedLaw_of_t3_and_nativeSource hb hx hxpos hypos
    (hcof hx hxpos hypos) hκ hbMass hrE (fun v => (hpoint v.val v.property).2) hU
    (fun v w hv hw => heq β hβeq hb hcofinal (x, y) hx U data v w hv hw (hW v hv) (hW w hw))
    (fun v hv => (hpoint v hv).1) d H hshape hsector hproduce

end TiltedIsing.Impl.RG.Packet3
