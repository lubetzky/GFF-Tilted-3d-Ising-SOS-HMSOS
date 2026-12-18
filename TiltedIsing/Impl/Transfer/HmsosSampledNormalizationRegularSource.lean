-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFastRows
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRegularUniform
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantUniformStop
import Mathlib.Tactic

/-! # Regular source comparison on the selected first-step family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical Topology

/-- The common fast multiplier and the recorded weighted row norm give the
column bound on the actual covariance of the selected first-step family
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosSampledNormalizationFirstStep.fastColumnBounds
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) :
    ∃ Cfast : ℝ, 0 < Cfast ∧
      ∀ v : W, LastModeMovingFastBounds (S.exactZero v).toFast S.constants.rowExponent
        (3 * Real.exp S.constants.rowExponent * S.constants.rowMass) Cfast := by
  have hs (v : W) : (S.exactZero v).s₀.val = S.s.val := congrArg Subtype.val (S.s_eq v)
  obtain ⟨Cfast, _, _, hCfast, _, _, hfast, _⟩ :=
    witnessMovingFastAndWeightedMass_uniform W hW (fun v => (S.exactZero v).toFast)
      S.s.val 3 1 S.s.property (by norm_num) one_pos (fun v => (hs v).ge) S.chart_eq
      (fun v n k => by
        have hn : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three v.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  let a := S.constants.rowExponent
  have ha : 0 < a := S.constants.rowExponent_pos
  refine ⟨Cfast, hCfast, fun v => ⟨ha, by positivity [S.constants.rowMass_pos], hCfast.le, ?_, ?_⟩⟩
  · intro z w n t support j
    obtain ⟨hsum, hrow⟩ := S.fastRows v z
    obtain ⟨hcol, hcost⟩ := firstStepFamilyBlackKernel_weightedL1_le support w _ j a ha.le hsum
    exact ⟨hcol, hcost.trans (mul_le_mul_of_nonneg_left hrow (by positivity))⟩
  · intro z k _
    exact hfast v z k

set_option backward.isDefEq.respectTransparency false in
/-- Compare the literal regular ultraviolet rows at any member of the
selected first-step family. The planar row uses the same covariance member
as the torus row and the same field indexing as the selected first step.
A common pressure floor fixes the analytic constants, and the aggregate
charge uses only the physical source support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularDisc_atFirstStep_of_planarSummable
    [LinearOrder FieldOccurrence] (F : RGAdmissible (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (pressure : ℝ) (hp : 0 < pressure)
    (hpressure : ∀ v : W, pressure ≤ freeDimerPressure v.val.toLiquidHoneycombWeights) :
    let a := min F.cstar (18 * F.shapeConstant)⁻¹
    ∃ (L : ℕ+) (packing : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching)
      (c κ η r : ℝ) (N : Finset CoefficientRgEdge → ℕ),
      0 < c ∧ 0 < κ ∧ 0 < η ∧ 0 < r ∧
      ∀ᶠ β in atTop,
      ∀ (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        (v : W) (T : RGTorusShape) (hT : T ∈ F.tori)
        (y : Fin 3 → ℂ), IsUnitTwist y →
      ∀ (z : DressedSourceParameter (S.exactZero v).s₀.val (S.exactZero v).bStar)
        (E : Finset CoefficientRgEdge), N E ≤ (T.scale : ℕ) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r →
        let w := v.val.toLiquidHoneycombWeights
        let setup := (S.exactZero v).physicalSetup z
        let regular := hmsosSampledUVRegularTorusSet T E a
        let torus (A : CoefficientRgFiniteSource E) (i : HmsosSampledUVTorusTuple T E) :=
          (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
            hmsosSampledUVTupleSource i.2 0) * hmsosSampledUVTupleCoefficient F β ξ T hT w y setup i ∅
        let plane (A : CoefficientRgFiniteSource E)
            (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
          hmsosMovingFirstStepSourceSummand Q (S.family v) L (packing w) S.sites z E A ∅ i
        (∀ A, ‖A‖ ≤ ρ → Summable (fun i => ‖plane A i‖)) →
        ∀ A, ‖A‖ ≤ ρ →
          Summable (fun i : regular => ‖torus A i.val‖) ∧
          Summable (fun i => ‖plane A i‖) ∧
          ‖(∑' i : regular, torus A i.val) -
            ∑' i : {j : hmsosSampledUVEmbeddedPlanarSet T E // j.val ∈ hmsosSampledUVSmallPlanarSet T E a},
              plane A i.val.val‖ ≤ κ * (((E.card : ℝ) / η + 2) * E.card) *
                Real.exp (-c * Real.sqrt (T.scale : ℝ)) := by
  intro a
  obtain ⟨Cfast, _, hfast⟩ := S.fastColumnBounds hW
  let C := S.constants
  let Ccol := 3 * Real.exp C.rowExponent * C.rowMass
  obtain ⟨L, packing, c, κ, η, r, N, hc, hκ, hη, hr, hregular⟩ :=
    hmsosSampledUVRegularDisc_le_of_externalInputs_and_planarSummable F hexistence hparity pressure hp C
      C.rowExponent Ccol Cfast C.rowExponent_pos (by dsimp only [Ccol]; positivity [C.rowMass_pos])
  refine ⟨L, packing, c, κ, η, r, N, hc, hκ, hη, hr, ?_⟩
  filter_upwards [hregular] with β hregular
  intro hβ ξ hξ Q v T hT y hy z E hN ρ hρ hρr
  have hw := (S.cut_eq v).1
  have hmu : (sourceFastSetup (S.exactZero v).toFast z).mu =
      kasteleynSymbol (S.cut v).cutoff.weights := by
    rw [hw]
    funext q
    change (S.exactZero v).source.chart.D.μ (physicalPlaneToComplex q) = _
    simpa only [S.chart_eq v, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane v.val.toLiquidHoneycombWeights q
  simpa only [hw, a, lastMode_sourceFastSetup_toExactZero] using hregular hβ ξ hξ Q T hT (S.cut v) (hw.symm ▸ hpressure v)
    y hy.1 hy.2.1 hy.2.2 (S.exactZero v).toFast (hfast v) z hmu (S.family v)
    ((S.weights_eq v).trans hw.symm) (S.covariance_eq v z) S.sites E hN ρ hρ hρr

end TiltedIsing.Impl.Transfer

end
