-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLawAtRateScoped
public import TiltedIsing.Impl.RG.CriticalFlowSelectedSource
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorSourceComparison
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorComparison

/-! # From the canonical law on cofinal slices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Topology Transfer Weak51

/-- One admissible slope supplies a cofinal sequence at every sufficiently
cold slice. The resulting threshold applies at all active parameters. -/
theorem original_of_scopedLaw_of_nonempty
    {F : Family} {κ : ℝ} (hF : Admissible F) (hK : F.K.Nonempty)
    (hlocal : CoefficientRgCanonicalLawAtRateScoped F.D κ) :
    CoefficientRgCanonicalLawAtRate F.D κ := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hK
  obtain ⟨hx, hy⟩ := hF.1.2 (x, y) hxy
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (coefficientRgSelectedSectorSequence_nonempty_of_containsDiagonalTori hF.2.2.2)
  intro W
  obtain ⟨Cr, s₀, hCr, hs₀, rE, CE, hrE, hCE, β₀, hβ₀, hW⟩ := hlocal W
  refine ⟨Cr, s₀, hCr, hs₀, rE, CE, hrE, hCE, max β₀ B,
    hβ₀.trans_le (le_max_left ..), fun β hle hβ => ?_⟩
  obtain ⟨Q⟩ := hB β ((le_max_right ..).trans hle) hxy hx hy
  obtain ⟨Ncan, hW⟩ := hW β ((le_max_left ..).trans hle) hβ
  refine ⟨Ncan, hW ⟨fun k => coefficientRgSelectedDiagonalTorus (F.D.slice β)
    (Q.period k) (Q.firstWinding k) (Q.secondWinding k) (Q.member k),
    fun k => coefficientRgSelectedDiagonalTorus_mem _ _ _ _ (Q.member k), ?_⟩⟩
  have hscale : (fun k => ((coefficientRgSelectedDiagonalTorus (F.D.slice β)
      (Q.period k) (Q.firstWinding k) (Q.secondWinding k) (Q.member k)).scale : ℕ)) =
      fun k => (Q.period k : ℕ) := by
    funext k
    exact congrArg PNat.val (coefficientRgSelectedDiagonalTorus_scale (F.D.slice β)
      (Q.period k) (Q.firstWinding k) (Q.secondWinding k) (Q.member k))
  rw [hscale]
  exact Q.cofinal

/-- Select the same canonical law and native source germ as the original
using the canonical theorem on cofinal slices. -/
theorem selectionViaOriginal_of_scopedLaw
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hlocal : CoefficientRgCanonicalLawAtRateScoped F.D (1 / 2)) (H : ℝ) (hH : F.D.shapeConstant ≤ H) :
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
  by_cases hK : F.K.Nonempty
  · exact physicalPacketFive_selectedLaw_of_canonicalLocalLimit_and_t3 F hF W
      (original_of_scopedLaw_of_nonempty hF hK hlocal) H hH
  · exact Eventually.of_forall fun _ _ x y hx => (hK ⟨(x, y), hx⟩).elim

end TiltedIsing.Impl.RG.Packet3
