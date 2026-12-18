-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMatchedCausalNormalization
public import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationLastMode
public import TiltedIsing.Impl.Transfer.WitnessLastModeWaveFunction
public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantCompactGeometry
import TiltedIsing.Impl.Dimers.TorusPressureZeroControl
import TiltedIsing.Impl.RG.DressedDispersionSourceShellData
import Mathlib.Tactic

/-! # Canonical normalization from the uniform zero-source displays -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Filter Lozenge
open scoped Topology Classical ContDiff

private theorem canonicalNormalization_quadraticTaylor
    (F : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter F.s₀.1 F.bStar) {C : ℝ} (hC : 0 ≤ C)
    (hessian : ∀ k, ‖iteratedFDeriv ℝ 2 (physicalDressedDispersion (F.physicalSetup z)) k‖ ≤ C)
    (plus : Bool) (q : ℝ × ℝ) :
    let P := F.physicalSetup z
    let p := if plus then physicalDispersionPlusCenter P else physicalDispersionMinusCenter P
    let L := if plus then physicalDispersionLinearPlus P q else physicalDispersionLinearMinus P q
    ‖physicalDressedDispersion P (p + q) - L‖ ≤ C * ‖q‖ ^ 2 := by
  intro P p L
  let f := physicalDressedDispersion P
  obtain ⟨_, _, _, _, hSmooth, _⟩ := F.toSmall.physicalDressedDispersion_uniformGevreyTwo
  have hplus : HasFDerivAt f (physicalDispersionLinearPlusCLM P) (physicalDispersionPlusCenter P) :=
    F.toSmall.plus_hasFDerivAt z
  have hcenter : physicalDispersionMinusCenter P = -physicalDispersionPlusCenter P := by
    simp [physicalDispersionPlusCenter, physicalDispersionMinusCenter, physicalDispersionPoint]
  have hminus : HasFDerivAt f (physicalDispersionLinearMinusCLM P) (physicalDispersionMinusCenter P) := by
    rw [hcenter]
    exact hasFDerivAt_reflectedConjugate f _ _ hplus
      (dressedDispersionSourceFamily_dressedConjugation F.toSmall.toSourceFamily z)
  have hzero : f p = 0 := by
    rw [show f p = rgDressedFourierDispersion P (rgFourierProjection p) from
      (rgDressedFourierDispersion_projection P p).symm]
    apply (rgDressedFourierDispersion_zero_iff F z _).2
    cases plus
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h := infrared_quadratic_taylor_bound (hSmooth z) C hC hessian p q
  change ‖f (p + q) - f p - fderiv ℝ f p q‖ ≤ _ at h
  rw [hzero, sub_zero] at h
  have hL : fderiv ℝ f p q = L := by
    cases plus
    · change fderiv ℝ f (physicalDispersionMinusCenter P) q = physicalDispersionLinearMinus P q
      rw [hminus.fderiv, physicalDispersionLinearMinusCLM_apply]
    · change fderiv ℝ f (physicalDispersionPlusCenter P) q = physicalDispersionLinearPlus P q
      rw [hplus.fderiv, physicalDispersionLinearPlusCLM_apply]
  simpa only [hL] using h

set_option backward.isDefEq.respectTransparency false in
/-- The two-sided canonical normalization follows from the zero-source
displays at the same bulk scalar, with constants uniform over the exact-zero
families indexed by the compact weights. The matched histories supply small
normalization ratios before the torus and twist are chosen. The radius of the good
twist comes from the bounded shape. The four-character identity applies
to the same carrier as the displays (the proof of Theorem 5.39 [`thm:canonical-local-limit`]).

The conclusion is the pinned display `eq:canonical-normalization-bound`.
The proof uses the zero-source displays at empty source and the
four-character identity as dependent results. -/
theorem canonicalNormalizationBoundPinned_of_zeroSourceAt_and_matchedFamilies
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (Δ : RgBulkScalarFamily Ξ) (hK : IsCompact K)
    (F : K → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ w, s ≤ (F w).s₀.1)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (hPhys : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange)
      ξ (hξ : ξ ∈ D.parameterRange) w (hw : w ∈ K),
      ∃ z : DressedSourceParameter (F ⟨w, hw⟩).s₀.1 (F ⟨w, hw⟩).bStar,
        (matched β hβ ξ hξ w hw).physical = (F ⟨w, hw⟩).physicalSetup z)
    (MP : CoefficientRgMatchedFlowParameters)
    (hmatched : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
      ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        let M := matched β hβ ξ hξ w hw
        M.bulk.FlowIsCausal ∧ M.bulk.UniformBounds MP.C MP.rDecay)
    (hdecay : Tendsto dBeta atTop (𝓝 0))
    (hrec : ∀ T ∈ D.tori, ∀ w ∈ K, RgFourCharacterReconstruction T w.toLiquidHoneycombWeights)
    (C : ℝ) (hC : 0 < C)
    (hformula : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
      ∃ N₀ : ℕ, ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
      ∀ T (hT : T ∈ D.tori), N₀ ≤ (T.scale : ℕ) →
      ∀ y (hy : IsUnitTwist y),
        LastModeZeroSourceAt (matched β hβ ξ hξ w hw) T y (Δ β ξ w.toLiquidHoneycombWeights)
          (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) C) :
    CanonicalNormalizationBoundPinned D K Dsp Δ := by
  let H := D.shapeConstant
  let E := Real.sqrt ((Real.pi / 4) / C⁻¹) + 1
  let I := Σ w : K, DressedSourceParameter (F w).s₀.1 (F w).bStar
  let P (i : I) := (F i.1).physicalSetup i.2
  obtain ⟨c, hc, hlower⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloor
    K hK id F s hs hscale hchart
  obtain ⟨J₀, hJ₀, hjet⟩ := rgDressedFourierDispersion_jets_of_kasteleynScaleFloor
    id F s hs hscale hchart
  have hsep (i : I) : 2 * s ≤ dist (rgFourierProjection (physicalDispersionPlusCenter (P i)))
      (rgFourierProjection (physicalDispersionMinusCenter (P i))) :=
    rgDressedFourierDispersion_separation_of_scaleFloor (F i.1) s (hscale i.1) i.2
  have hsmooth (i : I) : ContDiff ℝ 3 (physicalDressedDispersion (P i)) := by
    obtain ⟨_, _, _, _, h, _⟩ := (F i.1).toSmall.physicalDressedDispersion_uniformGevreyTwo
    exact (h i.2).of_le (by simp)
  have hzero (i : I) := rgDressedFourierDispersion_zero_iff (F i.1) i.2
  have hupper (i : I) := rgDressedFourierDispersion_globalUpper_of_fderivBound (P i)
    hJ₀.le ((hsmooth i).differentiable (by norm_num))
    (fun k => by simpa [P] using hjet i.1 i.2 k 1 (by norm_num))
    ((hzero i _).2 (Or.inl rfl)) ((hzero i _).2 (Or.inr rfl))
  have hnearLower (i : I) (k p : FourierTorus)
      (hp : p = rgFourierProjection (physicalDispersionPlusCenter (P i)) ∨
        p = rgFourierProjection (physicalDispersionMinusCenter (P i)))
      (hk : dist k p < s) :
      c * dist k p ≤ ‖rgDressedFourierDispersion (P i) k‖ := by
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter (P i))
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter (P i))
    have hl := hlower i.1 i.2 k
    change c * min (dist k p₁) (dist k p₂) ≤ _ at hl
    have hseparation : 2 * s ≤ dist p₁ p₂ := hsep i
    have htri := dist_triangle p₁ k p₂
    rw [dist_comm p₁ k] at htri
    rcases hp with rfl | rfl
    · change dist k p₁ < s at hk
      rw [min_eq_left (show dist k p₁ ≤ dist k p₂ by linarith)] at hl
      exact hl
    · change dist k p₂ < s at hk
      rw [min_eq_right (show dist k p₂ ≤ dist k p₁ by linarith)] at hl
      exact hl
  obtain ⟨g, A, hg, hA, Nq, hquad⟩ :=
    witnessLastMode_dressedQuadraticBounds_of_waveFunction_and_comparison
      P H E (1 / 2) s c J₀ J₀ D.shapeConstant_pos (by norm_num) hs hc hJ₀.le hJ₀.le
      hnearLower hupper (fun i b q _ =>
        canonicalNormalization_quadraticTaylor (F i.1) i.2 hJ₀.le
          (fun k => hjet i.1 i.2 k 2 (by norm_num)) b q)
  obtain ⟨Cd, hCd, Nd, hdet⟩ := rgDressedDeletedDeterminant_comparison_of_commonBounds
    P H D.shapeConstant_pos (show 0 < 2 * s by positivity) hc hJ₀.le hJ₀ hsep
    (fun i q => hlower i.1 i.2 q) hupper
    (fun i => rgDressedFourierDispersion_continuous (F i.1) i.2) hsmooth
    (fun i k j hj => hjet i.1 i.2 k j hj)
  let small := min (g / 2) (g ^ 2 / 8)
  have hsmall : 0 < small := lt_min (by positivity) (by positivity)
  have hε : 0 < min 1 small := lt_min zero_lt_one hsmall
  have hlim : Tendsto (fun β => C * dBeta β) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul C
  apply canonicalNormalizationBoundPinned_of_lastMode_and_deletedDeterminant D K Dsp Δ
    1 Cd A small g hCd hA hsmall.le hg (min_le_left _ _) (min_le_right _ _)
  have hcausal := lastMode_causalNormalization_of_uniformMatchedBounds MP hmatched
  filter_upwards [hformula, hPhys, hlim.eventually_lt_const hε,
    lastMode_smallRatios_of_causalNormalization hcausal hdecay (show (0 : ℝ) < 1 / 4 by norm_num)]
    with β hβ hPhysβ hδ hrat hβmem
  obtain ⟨N₀, hN₀⟩ := hβ hβmem
  refine ⟨max N₀ (max Nd Nq), ?_⟩
  intro ξ hξ T hT hN w hw
  let M := matched β hβmem ξ hξ w hw
  obtain ⟨z, hP⟩ := hPhysβ hβmem ξ hξ w hw
  let i : I := ⟨⟨w, hw⟩, z⟩
  change M.physical = P i at hP
  let pp := rgFourierProjection M.bulk.pPlus
  let pm := rgFourierProjection M.bulk.pMinus
  let θ y := rgKasteleynModeShift T y
  refine ⟨hrec T hT w hw, pp, pm, ?_⟩
  intro y hy
  obtain ⟨hz, kp, km, J, qp, qm, up, um, v, prefactor, X, hp, hm, hne,
    hlo, hhi, hpq, hmq, hdp, hdm, hX, _, _, hu, _, hPnorm, hZX, _, _⟩ :=
      hN₀ ξ hξ w hw T hT ((le_max_left _ _).trans hN) y hy
  change IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (θ y) pp kp at hp
  change IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (θ y) pm km at hm
  change rgFourierProjection (M.bulk.pPlus + qp) = kp at hpq
  change rgFourierProjection (M.bulk.pMinus + qm) = km at hmq
  change ‖qp‖ = dist kp pp at hdp
  change ‖qm‖ = dist km pm at hdm
  have hplus : M.bulk.pPlus = physicalDispersionPlusCenter (P i) :=
    M.plus_eq.trans (congrArg physicalDispersionPlusCenter hP)
  have hminus : M.bulk.pMinus = physicalDispersionMinusCenter (P i) :=
    M.minus_eq.trans (congrArg physicalDispersionMinusCenter hP)
  have hNd : Nd ≤ (T.scale : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNq : Nq ≤ (T.scale : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hshape := D.bounded_shape T hT
  have hd := hdet i (rgKasteleynModeTorus T) ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape)
    hNd (θ y) kp km (by
      change IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (θ y) _ kp
      simpa only [pp, hplus] using hp) (by
      change IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (θ y) _ km
      simpa only [pm, hminus] using hm)
  dsimp only at hd
  have hvol : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  rw [hvol] at hd
  have hr (j : ℕ) : ‖M.torusHistory.z (j + 1)‖ ≤ 1 / 4 := by
    change ‖(M.bulk.referenceNormalization (j + 1) : ℂ) /
      (M.bulk.referenceNormalization j : ℂ) - 1‖ ≤ _
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hrat hβmem ξ hξ w hw j
  have hN₁ : (1 : ℝ) ≤ T.scale := by exact_mod_cast T.scale.pos
  have hZ := witnessLastMode_waveFunction_bound_of_ratio M.torusHistory J T.scale
    M.infrared.shell.dStar.val C⁻¹ hN₁ (inv_pos.mpr hC) hlo (fun j _ => hr j)
  have hZ' : ‖(M.torusHistory.Z J)⁻¹ - 1‖ ≤ E * (T.scale : ℝ) ^ (1 / 2 : ℝ) := by
    refine hZ.trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ 1)
      (Real.rpow_nonneg (by positivity) _))
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith [M.infrared.shell.chart_radius]) (inv_pos.mpr hC).le)
  have hq₁ := hquad i T hshape hNq (θ y) kp true
    (by simpa only [pp, hplus, ite_true] using hp) qp
    (by simpa only [hplus, ite_true] using hpq) (by simpa only [pp, hplus, ite_true] using hdp) _ hZ'
  have hq₂ := hquad i T hshape hNq (θ y) km false
    (by simpa only [pm, hminus, Bool.false_eq_true, ite_false] using hm) qm
    (by simpa only [hminus, Bool.false_eq_true, ite_false] using hmq)
    (by simpa only [pm, hminus, Bool.false_eq_true, ite_false] using hdm) _ hZ'
  let ap := lastModeBareCoefficient M.physical T.scale 0 qp (M.torusHistory.Z J)
  let am := lastModeBareCoefficient M.physical T.scale 1 qm (M.torusHistory.Z J)
  obtain ⟨phase, remainder, hphase, herr, hEq⟩ := hPnorm
  let data : WitnessLastModeZeroSource T y (Dsp β ξ w.toLiquidHoneycombWeights)
    (Δ β ξ w.toLiquidHoneycombWeights) _ 1 :=
      ⟨pp, pm, hz, kp, km, hp, hm, hne, prefactor, X, ⟨ap + up, am + um, v, hX⟩,
        ⟨phase, remainder, hphase, herr.trans (hδ.le.trans (min_le_left _ _)), hEq⟩, hZX⟩
  refine ⟨data, rfl, rfl, ?_, ap, am, up, um, v, hX, ?_, ?_,
    hu.trans (hδ.le.trans (min_le_right _ _)), ?_, ?_⟩
  · let scale := (T.scale : ℝ) ^ 2 *
      Real.exp (rgTorusVolume T * dispersionPressure (Dsp β ξ w.toLiquidHoneycombWeights))
    let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (θ y)
      (Dsp β ξ w.toLiquidHoneycombWeights) kp km
    change Cd⁻¹ * scale ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cd * scale
    dsimp only [scale, Dt]
    rw [show Dsp β ξ w.toLiquidHoneycombWeights = rgDressedFourierDispersion (P i)
      from M.symbol_eq.trans (congrArg rgDressedFourierDispersion hP)]
    exact hd
  · simpa only [ap, lastModeBareCoefficient, hP, ite_true] using hq₁.1
  · simpa only [am, lastModeBareCoefficient, hP, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, Bool.false_eq_true] using hq₂.1
  · intro h
    simpa only [ap, lastModeBareCoefficient, hP, ite_true] using hq₁.2 (by
      simpa only [data, pp, hplus, ite_true] using h)
  · intro h
    simpa only [am, lastModeBareCoefficient, hP, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, Bool.false_eq_true] using hq₂.2 (by
        simpa only [data, pm, hminus, ite_false, Bool.false_eq_true] using h)

/-- The bulk scalar in the canonical normalization can be chosen directly
from the zero-source formula. Its original bound and the zero-source
readouts at that same scalar are retained (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem canonicalNormalizationBoundPinned_of_formula_and_matchedFamilies
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (hK : IsCompact K)
    (F : K → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ w, s ≤ (F w).s₀.1)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (hPhys : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange)
      ξ (hξ : ξ ∈ D.parameterRange) w (hw : w ∈ K),
      ∃ z : DressedSourceParameter (F ⟨w, hw⟩).s₀.1 (F ⟨w, hw⟩).bStar,
        (matched β hβ ξ hξ w hw).physical = (F ⟨w, hw⟩).physicalSetup z)
    (MP : CoefficientRgMatchedFlowParameters)
    (hmatched : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
      ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        let M := matched β hβ ξ hξ w hw
        M.bulk.FlowIsCausal ∧ M.bulk.UniformBounds MP.C MP.rDecay)
    (hdecay : Tendsto dBeta atTop (𝓝 0))
    (hrec : ∀ T ∈ D.tori, ∀ w ∈ K, RgFourCharacterReconstruction T w.toLiquidHoneycombWeights)
    (hformula : LastModeZeroSourceFormula matched) :
    ∃ Δ : RgBulkScalarFamily Ξ, CanonicalNormalizationBoundPinned D K Dsp Δ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        (∀ ξ ∈ D.parameterRange, ∀ w ∈ K, ‖Δ β ξ w.toLiquidHoneycombWeights‖ ≤ C * dBeta β) ∧
        ∀ _A : Finset FirstSourceEdge, ∃ N : ℕ,
          ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
          ∀ T (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          ∀ y (hy : IsUnitTwist y),
            LastModeZeroSourceAt (matched β hβ ξ hξ w hw) T y (Δ β ξ w.toLiquidHoneycombWeights)
              (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) C := by
  obtain ⟨C, hC, hform⟩ := hformula
  let valid (β : ℝ) (f : Ξ → NormalizedLiquidWeight → ℂ) : Prop :=
    ∀ hβ : β ∈ D.betaRange,
      (∀ ξ ∈ D.parameterRange, ∀ w ∈ K, ‖f ξ w‖ ≤ C * dBeta β) ∧
      ∀ _A : Finset FirstSourceEdge, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        ∀ T (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
        ∀ y (hy : IsUnitTwist y),
          LastModeZeroSourceAt (matched β hβ ξ hξ w hw) T y (f ξ w)
            (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) C
  have hex : ∀ᶠ β : ℝ in atTop, ∃ f, valid β f := by
    filter_upwards [hform] with β hβ
    by_cases h : β ∈ D.betaRange
    · obtain ⟨f, hf⟩ := hβ h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ _ => 0, fun h' => (h h').elim⟩
  let f β := if h : ∃ v, valid β v then h.choose else fun _ _ => 0
  let Δ : RgBulkScalarFamily Ξ := fun β ξ w => f β ξ (pressureWeightCoordinates w)
  have hcoord (β : ℝ) (ξ : Ξ) (w : NormalizedLiquidWeight) :
      Δ β ξ w.toLiquidHoneycombWeights = f β ξ w := by
    have hw : pressureWeightCoordinates w.toLiquidHoneycombWeights = w := Subtype.ext rfl
    exact congrArg (f β ξ) hw
  have hall : ∀ᶠ β : ℝ in atTop, valid β (f β) := hex.mono fun β h => by
    rw [show f β = h.choose from dif_pos h]
    exact h.choose_spec
  have hread := hall.mono (fun β h hβ => (h hβ).2 ∅)
  have hcanon := canonicalNormalizationBoundPinned_of_zeroSourceAt_and_matchedFamilies
    D Δ hK F s hs hscale hchart hPhys MP hmatched hdecay hrec C hC (by
      filter_upwards [hread] with β hβ hmem
      obtain ⟨N, hN⟩ := hβ hmem
      refine ⟨N, fun ξ hξ w hw T hT hNT y hy => ?_⟩
      rw [hcoord]
      exact hN ξ hξ w hw T hT hNT y hy)
  refine ⟨Δ, hcanon, C, hC, ?_⟩
  filter_upwards [hall] with β h hβ
  obtain ⟨hΔ, hread⟩ := h hβ
  refine ⟨fun ξ hξ w hw => ?_, fun A => ?_⟩
  · rw [hcoord]
    exact hΔ ξ hξ w hw
  · obtain ⟨N, hN⟩ := hread A
    refine ⟨N, fun ξ hξ w hw T hT hNT y hy => ?_⟩
    rw [hcoord]
    exact hN ξ hξ w hw T hT hNT y hy

end TiltedIsing.Impl.Transfer
