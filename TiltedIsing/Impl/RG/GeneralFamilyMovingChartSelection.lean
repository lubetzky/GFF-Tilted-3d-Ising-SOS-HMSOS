-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartEndpoint
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartHalfScale
public import TiltedIsing.Impl.RG.GeneralFamilyCompactMovingSignedStep
import Mathlib.Tactic

/-! # Compact selection of the native charts for the signed first step

§5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]. The outer moving class and the native
endpoints are built with the same witnesses and the same canonical
coefficient split. The degree and spatial weights precede temperature.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers
open scoped ENNReal NNReal

local instance movingChartSelectionFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The compact moving first-step class supplies native charts at one
scale, one endpoint budget, and one primitive covariance budget for the
cutoff correction. The signed interaction and source expansion are taken
on the same coefficients, with the full moving dispersion in the covariance
denominator. -/
theorem generalFamilyMovingNativeCharts_onWeights_of_externalInputs
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    let c : {x : ℝ // 0 < x} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ support e : ℝ, 0 < support ∧ 0 < e ∧
    ∀ (s : {x : ℝ // 0 < x}), s.val ≤ e → ∀ b : ℝ, 0 < b → b ≤ e →
      ∃ (C : FirstStepFamilyConstants)
        (K : W.weights → FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (fast : W.weights → DressedDispersionSourceExactZeroFamily)
        (hs : ∀ i, (fast i).s₀ = s) (hb : ∀ i, (fast i).bStar = b)
        (O : W.weights → DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
        (a : {x : ℝ // 0 < x}) (r : ℝ≥0) (B q κg c₁ cΓ : ℝ),
        C.scale = support * s.val ∧ 0 < r ∧ r ≤ 1 ∧ 0 < B ∧ 0 < q ∧
        0 < κg ∧ 0 < c₁ ∧ 0 < cΓ ∧
        (∀ a b : ℕ, ∃ Cdec cdec : ℝ, 0 < Cdec ∧ 0 < cdec ∧
          ∀ i z ν x,
            let sN := (movingNativeScale s).val
            ‖shellMultiPartial (shellInverseFourierInterpolation
              (movingNativeCorrectionSymbol (O i z) ν)) (a,b) x‖ ≤
                Cdec * sN^(1+(a+b)) * Real.exp (-cdec * Real.sqrt (sN * momentumNorm x))) ∧
        (∀ (i : W.weights) (z : DressedSourceParameter s.val b),
          let z' : DressedSourceParameter (fast i).s₀.val (fast i).bStar :=
            ⟨z.val, by simpa only [hs i, hb i] using z.property⟩
          let P := sourceFastSetup (fast i).toFast z'
          let A := movingNativeChart (O i z)
          (O i z).shell.dStar = s ∧ A.shell.dStar = movingNativeScale s ∧
          A.shell.p = movingFirstStepFermiPoints (fast i).toFast z' ∧
          A.shell.D = physicalDressedDispersion P ∧
          (K i).weights = i.val ∧
          (∀ x, (K i).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (fast i).toFast z' x) ∧
          (∀ k, (K i).externalMultiplier z k =
            firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
          (∀ j p, nativeAdaptedInfraredCutoff A j p ≠ 0 → physicalDispersionAdaptedCutoff P p = 1) ∧
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing A (movingNativeCorrectionSymbol (O i z)))
            κg (movingNativeScale s).val c₁ cΓ)) ∧
        ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ θ : F.K,
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β)
            β hβ θ.val (coefficientRgSlopeMemSlice F.range θ.property β))
          let sN := movingNativeScale s
          let κ : {x : ℝ // 0 < x} := ⟨a.val / 8, div_pos a.property (by norm_num)⟩
          let η := a.val / 2
          let budget := (16 * (1 + 4 / η^2 + 24 / η^4) * (sN.val^2)⁻¹) *
            (B * Real.exp (-q * Real.rpow β (2/5)))
          ∀ (i : W.weights) (z : DressedSourceParameter s.val b)
            (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
            (∀ (ρ : ℝ≥0), ρ ≤ r →
              firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites z) a c ρ ≤
                ENNReal.ofReal (B * (Real.exp (-q * Real.rpow β (2/5)) + (ρ : ℝ)))) ∧
            (∀ J : Finset FirstSourceEdge, MovingFirstStepSignedSourceExpansion Q (K i) L T sites z r J) ∧
            ∃ hp : ∀ u v, u ≠ v →
                2 * sN.val < momentumTorusDistance ((O i z).shell.p u) ((O i z).shell.p v),
            ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (K i) L T 1 sites z) a c ≠ ⊤,
              let V := movingFirstStepPhysicalInteraction Q L T (K i) z sites a c sN
                (O i z).shell.p hp hK
              V.fermiPoint = (O i z).shell.p ∧
              2 * κ.val * Real.sqrt sN.val + η ≤ a.val ∧
              InitialEndpointMomentBudget V ε sN κ budget ∧
              ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ε.val⁻¹ → CoefficientRgMovingEndpointBoundsAt V ε sN κ ρ budget := by
  intro c
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  have hd : 4 / ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  obtain ⟨support, hsupport, hclass⟩ :=
    generalFamilyCompactMovingSignedStep_onWeights_of_externalInputs F W c hc hexistence hparity
  obtain ⟨e, he, hclass⟩ := hclass 1 one_pos
  obtain ⟨I, _, S, Ag, Bg, _, _, hI, _, hS, hAg, hBg, _, _, hphysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  refine ⟨support, min (min e 1) S, hsupport, lt_min (lt_min he one_pos) hS, ?_⟩
  intro s hs b hb hb'
  have hse := hs.trans (min_le_left (min e 1) S)
  have hbe := hb'.trans (min_le_left (min e 1) S)
  have hs₁ := hse.trans (min_le_right e 1)
  have hsS := hs.trans (min_le_right (min e 1) S)
  obtain ⟨C, K, a, r, B, q, _, hscale, hr, hr₁, hB, hq, hfast, hstep⟩ :=
    hclass s (hse.trans (min_le_left e 1)) b hb (hbe.trans (min_le_left e 1))
  choose Wt hsmall hbsmall hzero hbzero houter hsupportScale hw hcov hext hgaussian using hfast
  let fast (i : W.weights) : DressedDispersionSourceExactZeroFamily :=
    ⟨kasteleynDressedDispersionSourceWith i.val (Wt i), s, b, hb, hzero i, hbzero i⟩
  obtain ⟨O, hO⟩ := movingNativeCharts_of_commonScale fast s (fun _ => rfl) houter
  let J := W.weights × DressedSourceParameter s.val b
  let D (j : J) := O j.1 j.2
  have hchart (j : J) : S2PhysicalChart (fast j.1).toFast j.2 (D j) := by
    obtain ⟨ht, _, hp, hD, hl, ha', hχ, _, _⟩ := hO j.1 j.2
    exact ⟨ht, hp, congrFun hD, hl, ha', hχ⟩
  have hbound (j : J) : firstStepFamilyMovingSupportConstant (fast j.1).source ≤ support := by
    have h := (hsupportScale j.1).symm.trans hscale
    exact (mul_right_cancel₀ s.property.ne' h).le
  have hgeom (j : J) :=
    hphysical j.1.val (fast j.1).toFast rfl (hbound j) hsS j.2 (D j) (hchart j)
  have hsEq (j : J) : infraredScale (D j).shell 0 = s.val := by
    simpa only [infraredScale, pow_zero, div_one] using congrArg Subtype.val (hO j.1 j.2).1
  obtain ⟨κg,c₁,cΓ,hκg,hc₁,hcΓ,hg⟩ := movingNativeCorrection_treeShellControl_of_rescaledJets
    D I s.val Ag Bg hI s.property hAg hBg (fun j => (hgeom j).1)
    (fun j => (hsEq j).le) (fun j => (hgeom j).2.2.2)
  refine ⟨C, K, fast, fun _ => rfl, fun _ => rfl, O, a, r, B, q, κg, 16*c₁, 32*cΓ,
    hscale, hr, hr₁, hB, hq, hκg, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro a' b'
    let rad := 2 * max I 1
    have hrad : 0 < rad := by dsimp [rad]; positivity
    have hrad' (j : J) : adaptedRescaledSupportRadius (D j) ≤ rad :=
      mul_le_mul_of_nonneg_left (max_le_max (hgeom j).1 le_rfl) (by norm_num)
    obtain ⟨Cdec,cdec,hCdec,hcdec,hdec⟩ := movingNativeCorrection_pointwise_of_rescaledJets
      D rad Ag Bg hrad hAg hBg hrad' (fun j => (hgeom j).2.2.2) a' b'
    refine ⟨Cdec * (2 : ℝ)^(1+(a'+b')), cdec, by positivity, hcdec, ?_⟩
    intro i z ν x sN
    have h := hdec (i,z) ν x
    dsimp only at h
    rw [hsEq (i,z)] at h
    have hsN : s.val = 2 * sN := by change s.val = 2 * (s.val / 2); ring
    apply h.trans
    rw [hsN, mul_pow, ← mul_assoc]
    have hN : 0 < sN := (movingNativeScale s).property
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hcdec.le)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (momentumNorm_nonneg x))
  · intro i z
    obtain ⟨ht, htN, hp, hD, _, _, _, _, hplateau⟩ := hO i z
    obtain ⟨hg⟩ := hg (i,z)
    have hhalf := movingNativeCorrection_treeShellControl_halfScale hg
    rw [hsEq (i,z)] at hhalf
    exact ⟨ht, htN, hp, hD, hw i, hcov i z, hext i z, hplateau, hhalf⟩
  · filter_upwards [hstep] with β hβ
    intro hmem θ Q sN κ η budget i z L T sites
    obtain ⟨hnorm, hexp⟩ := (hβ hmem θ).1 i z L T sites
    have ht := (hO i z).1
    have htN := (hO i z).2.1
    have hnorm₀ : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites z)
        a c 0 ≤ ENNReal.ofReal (B * Real.exp (-q * Real.rpow β (2/5))) := by
      have h₀ := hnorm 0 hr.le
      rw [NNReal.coe_zero, add_zero] at h₀
      exact h₀
    have h := movingNativeEndpoint_of_markedNorm Q L T sites (K i) z (O i z)
      (ht.symm ▸ hs₁) a c ε hd _ hnorm₀
    refine ⟨hnorm, hexp, ?_⟩
    have hp : (movingNativeChart (O i z)).shell.p = (O i z).shell.p := rfl
    simpa only [htN, hp, sN, κ, η, budget] using h

end TiltedIsing.Impl.RG.Weak51

