-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedReadout
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import all TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates
import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationLastMode
import TiltedIsing.Impl.Transfer.WitnessGoodTwist
import TiltedIsing.Impl.RG.HmsosRgShapeCollection
import Mathlib.Tactic

/-! # HMSOS canonical normalization on the framed sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Filter Grassmann Lozenge RG
open scoped Classical Topology

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledCanonicalPartition_of_twistBounds
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (hrec : RgFourCharacterReconstruction T w) {lo hi : ℝ}
    (hlower : ∃ y, ∃ hy : IsUnitTwist y,
      lo ≤ ‖rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0)‖)
    (hupper : ∀ y, ∀ hy : IsUnitTwist y,
      ‖rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0)‖ ≤ hi) :
    let Z := ∑' P : RGTorusPerfectEdgeMatching T,
      interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P
    lo ≤ Z ∧ Z ≤ 4 * hi := by
  dsimp only
  obtain ⟨y, hy, hgood⟩ := hlower
  refine ⟨hgood.trans (rgBerezin_zero_norm_le_canonicalPartition D β hβ ξ hξ T hT w y hy), ?_⟩
  let completion (P : RGTorusPerfectEdgeMatching T) :=
    rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) P.1
  have htwist (y : Fin 3 → ℂ) (hy : IsUnitTwist y) :
      ‖witnessTwistedMatchingSum w completion y‖ ≤ hi := by
    rw [← rgBerezin_zero_eq_witnessTwistedMatchingSum D β hβ ξ hξ T hT w y hy.1]
    exact hupper y hy
  rw [tsum_fintype]
  simp only [interactingWitnessCanonicalWeight_eq, mul_comm (rgTorusPatternCompletion _ _)]
  calc
    _ ≤ |∑ P, liquidEdgeWeightProduct w P * completion P| := le_abs_self _
    _ ≤ 4 * hi := witnessCanonicalMatchingSum_abs_le_of_twists w completion hrec hi htwist

private theorem hmsosSampledTwistBounds_of_lastMode
    {P I : ℂ} {L M U g A s : ℝ} (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hP : L * M ≤ ‖P‖ ∧ ‖P‖ ≤ U * M)
    (hI : ‖I‖ ≤ (A + s) ^ 2 + s) :
    ‖P * I‖ ≤ (U * ((A + s) ^ 2 + s)) * M ∧
      (g ^ 2 / 8 ≤ ‖I‖ → (L * (g ^ 2 / 8)) * M ≤ ‖P * I‖) := by
  rw [norm_mul]
  constructor
  · calc
      _ ≤ (U * M) * ((A + s) ^ 2 + s) := mul_le_mul hP.2 hI (norm_nonneg _) (mul_nonneg hU hM)
      _ = _ := by ring
  · intro hI
    rw [mul_right_comm]
    exact mul_le_mul hP.1 hI (by positivity) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- The framed readouts give the two-sided empty-source estimate at each
realized member's dispersion and vacuum-plus-quadratic scalar. The
size cutoff serves both the framed partition identity and the canonical
estimate, uniformly in the parameter, weight and realized member
(Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosSampledStoppedNormalizationFor_of_framedReadouts
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hparity : HoneycombTorusParitySignInput)
    {lo : ℝ} (hlo : 0 < lo) {C : JetFlowConstants} {Cr Cu : ℝ}
    (hFrame : HmsosSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) W F.exactZero lo
      (fun _ hβ _ hξ w M =>
        LastModeRealizedSampledMemberAt hβ hξ (F.family w) MP F.s.val F.sites M)
      C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ᶠ β : ℝ in atTop,
        let D := (FH K hK).slice β
        ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
          ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W)
            (M : LastModeSampledNormalizationMember (F.exactZero w)),
            LastModeRealizedSampledMemberAt hβ hξ (F.family w) MP F.s.val F.sites M →
              HmsosSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C
                (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu ∧
              ∀ T (hT : T ∈ D.tori), N₀ ≤ (T.scale : ℕ) →
                let Dk := rgDressedFourierDispersion ((F.exactZero w).physicalSetup M.param)
                let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
                  C.ρ C.cΓ M.ultravioletScalar
                let bulk := hmsosCanonicalSourceNormalization T Dk Δ
                let Z := ∑' P : RGTorusPerfectEdgeMatching T,
                  interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
                    w.val.toLiquidHoneycombWeights P
                c₀ * bulk ≤ Z ∧ Z ≤ C₀ * bulk := by
  let D := (FH K hK).slice 0
  let δ := coefficientRgMovingScale MP.Cd MP.cd
  have hscale (w : W) : F.s.val ≤ (F.exactZero w).s₀.val :=
    (congrArg Subtype.val (F.s_eq w)).ge
  obtain ⟨_, _, c, A, B, _, _, hc, hA, hB, hgeom⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor W hW F.exactZero F.s.val
      F.s.property hscale F.chart_eq
  obtain ⟨Cdet, hCdet, Nd, hdet⟩ := sampledDeletedDeterminant_comparison_of_scaleFloor
    W hW F.exactZero F.s.val D.shapeConstant F.s.property D.shapeConstant_pos hscale F.chart_eq
  obtain ⟨g, Kbare, hg, hKbare, Nq, hbare⟩ :=
    lastMode_sampledBare_bounds_of_uniformDispersion D.shapeConstant lo Real.pi c A B
      D.shapeConstant_pos hlo hc hA.le hB.le
  let small := min (g / 2) (g ^ 2 / 8)
  have hsmall : 0 < small := lt_min (by positivity) (by positivity)
  let prefactorBound := Cdet * Real.exp 1
  have hPrefactorBound : 0 < prefactorBound := by dsimp only [prefactorBound]; positivity
  have hTend (a : ℝ) : Tendsto (fun β => a * δ β) atTop (𝓝 0) := by
    simpa only [δ, coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos).const_mul a
  refine ⟨prefactorBound⁻¹ * (g ^ 2 / 8),
    4 * (prefactorBound * ((Kbare + small) ^ 2 + small)), by positivity, by positivity, ?_⟩
  filter_upwards [hFrame,
    (hTend Cr).eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (hTend Cu).eventually_le_const hsmall] with β hread hr hu
  dsimp only
  intro hβ
  obtain ⟨Nframe, hNframe⟩ := hread hβ
  refine ⟨max Nframe (max Nd Nq), ?_⟩
  intro ξ hξ w M hM
  have hreadAt : HmsosSampledStoppedReadoutWithFrameAt (D := (FH K hK).slice β)
      hβ hξ w.val M Nframe lo C (δ β) Cr Cu := hNframe ξ hξ w M hM
  obtain ⟨hZ, hz, hstop⟩ := hreadAt
  refine ⟨⟨hZ, hz, fun T hT hN => hstop T hT ((le_max_left _ _).trans hN)⟩, ?_⟩
  intro T hT hN
  let Dk := rgDressedFourierDispersion ((F.exactZero w).physicalSetup M.param)
  let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
  let bulk := hmsosCanonicalSourceNormalization T Dk Δ
  have hbulk : bulk = rgDeletedDeterminantNormalization T Dk Δ :=
    hmsosCanonicalSourceNormalization_eq_sampled T Dk rfl
  have hbulk_nonneg : 0 ≤ bulk := by
    rw [hbulk]
    exact (rgDeletedDeterminantNormalization_pos T Dk Δ).le
  let pp := rgFourierProjection (M.chart.shell.p 0)
  let pm := rgFourierProjection (M.chart.shell.p 1)
  let wLiquid := w.val.toLiquidHoneycombWeights
  have hShape := D.bounded_shape T hT
  have hNd : Nd ≤ (T.scale : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNq : Nq ≤ (T.scale : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hDisp (ν : Fin 2) (q : ℝ × ℝ) :=
    (hgeom w M.param M.chart M.coordinate_eq M.symbol_eq M.centers_eq).2.2 ν q
  have hRad : M.chart.shell.dStar.val ≤ Real.pi := by
    linarith only [M.chart.shell.chart_radius, M.chart.shell.dStar.property]
  have hTwist (y : Fin 3 → ℂ) (hy : IsUnitTwist y) :
      let Ztw := rgBerezin ((FH K hK).slice β) β hβ ξ hξ T hT wLiquid y hy.1 (fun _ => 0)
      ‖Ztw‖ ≤ (prefactorBound * ((Kbare + small) ^ 2 + small)) * bulk ∧
      ((∀ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y),
        Real.pi / (2 * D.shapeConstant * T.scale) ≤ dist k pp ∧
        Real.pi / (2 * D.shapeConstant * T.scale) ≤ dist k pm) →
        (prefactorBound⁻¹ * (g ^ 2 / 8)) * bulk ≤ ‖Ztw‖) := by
    obtain ⟨S, _, hloS, _, _, _, hq, data, hpp, hpm, hkp, hkm,
      up, um, v, hCorr, hAct, _⟩ :=
      hstop T hT ((le_max_left _ _).trans hN) y hy
    have hp : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        pp (S.mode 0) := by
      rw [← (show data.plusZero = pp from hpp), ← hkp]
      exact data.plusMode_nearest
    have hm : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        pm (S.mode 1) := by
      rw [← (show data.minusZero = pm from hpm), ← hkm]
      exact data.minusMode_nearest
    have hDet := hdet w M.param T hShape hNd y (S.mode 0) (S.mode 1)
      (by simpa only [pp, M.centers_eq.1] using hp) (by simpa only [pm, M.centers_eq.2] using hm)
    rw [← hkp, ← hkm] at hDet
    have hPrefactor := norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
      hDet.1 hDet.2 data.prefactor_formula
    have hExp : Real.exp (Cr * δ β) ≤ Real.exp 1 := Real.exp_le_exp.mpr hr
    have hP : prefactorBound⁻¹ * bulk ≤ ‖data.prefactor‖ ∧
        ‖data.prefactor‖ ≤ prefactorBound * bulk := by
      rw [hbulk]
      constructor
      · apply le_trans (mul_le_mul_of_nonneg_right ?_ (rgDeletedDeterminantNormalization_pos T Dk Δ).le)
          hPrefactor.1
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hExp hCdet.le)
      · exact hPrefactor.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExp hCdet.le) (rgDeletedDeterminantNormalization_pos T Dk Δ).le)
    have hBare := hbare M.chart M.history hRad
      (fun ν q => ⟨(hDisp ν q).1, (hDisp ν q).2.1, (hDisp ν q).2.2.2.1⟩)
      hZ hz S hShape hNq hloS
    have h₀ := hBare 0 hp (hq 0).2
    have h₁ := hBare 1 hm (hq 1).2
    have hv := hCorr.trans hu
    dsimp only
    rw [data.partition_formula, hAct]
    have hBerezin := witnessLastMode_berezin_upper_of_quadratic _ _ up um v Kbare small
      hKbare hsmall.le h₀.1 h₁.1 hv
    obtain ⟨hUpper, hLower⟩ := hmsosSampledTwistBounds_of_lastMode (g := g)
      hbulk_nonneg hPrefactorBound.le hP hBerezin
    refine ⟨hUpper, fun hsep => hLower (witnessLastMode_berezin_lower_of_quadratic _ _ up um v g hg
      (h₀.2 (hsep _ hp.1).1) (h₁.2 (hsep _ hm.1).2) ?_ ?_)⟩
    · linarith only [hv, min_le_left (g / 2) (g ^ 2 / 8), norm_nonneg v]
    · linarith only [hv, min_le_right (g / 2) (g ^ 2 / 8), norm_nonneg up, norm_nonneg um]
  obtain ⟨y, hy, hsep⟩ := exists_unitTwist_separates_rgKasteleynGrid T D.shapeConstant_pos hShape pp pm
  let p := hmsosRgShapePeriods T hT
  have hrec := rgFourCharacterReconstruction_of_diagonal hparity p.1 p.2.1 p.2.2
    (hmsosRgShapePeriods_lattice T hT) wLiquid
  obtain ⟨hLower, hUpper⟩ := hmsosSampledCanonicalPartition_of_twistBounds
    (D := (FH K hK).slice β) hβ hξ hT wLiquid hrec
    ⟨y, hy, (hTwist y hy).2 hsep⟩ (fun y hy => (hTwist y hy).1)
  exact ⟨hLower, hUpper.trans_eq (mul_assoc _ _ _).symm⟩

/-- Apply the uniform framed normalization to the realized member family
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosSampledStoppedNormalization_of_framedReadouts
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hparity : HoneycombTorusParitySignInput)
    {lo : ℝ} (hlo : 0 < lo) {C : JetFlowConstants} {Cr Cu : ℝ}
    (hMember : HmsosRealizedSampledMemberFamily K hK F MP)
    (hFrame : HmsosSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) W F.exactZero lo
      (fun _ hβ _ hξ w M =>
        LastModeRealizedSampledMemberAt hβ hξ (F.family w) MP F.s.val F.sites M)
      C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ᶠ β : ℝ in atTop,
        let D := (FH K hK).slice β
        ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
          ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W),
            ∃ M : LastModeSampledNormalizationMember (F.exactZero w),
              LastModeRealizedSampledMemberAt hβ hξ (F.family w) MP F.s.val F.sites M ∧
              HmsosSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C
                (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu ∧
              ∀ T (hT : T ∈ D.tori), N₀ ≤ (T.scale : ℕ) →
                let Dk := rgDressedFourierDispersion ((F.exactZero w).physicalSetup M.param)
                let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
                  C.ρ C.cΓ M.ultravioletScalar
                let bulk := hmsosCanonicalSourceNormalization T Dk Δ
                let Z := ∑' P : RGTorusPerfectEdgeMatching T,
                  interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
                    w.val.toLiquidHoneycombWeights P
                c₀ * bulk ≤ Z ∧ Z ≤ C₀ * bulk := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hNorm⟩ :=
    hmsosSampledStoppedNormalizationFor_of_framedReadouts K hK hW F MP hparity hlo hFrame
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  filter_upwards [hNorm, hMember] with β hNorm hMember
  dsimp only
  intro hβ
  obtain ⟨N₀, hAt⟩ := hNorm hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ w
  obtain ⟨M, hM⟩ := hMember hβ ξ hξ w
  exact ⟨M, hM, hAt ξ hξ w M hM⟩

end TiltedIsing.Impl.Transfer
