-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletReadout
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceFrameGeometry
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantUniformStop
import TiltedIsing.Impl.Transfer.WitnessMovingCutoffRange

/-! # The signed ultraviolet rows in the framed source logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- At each activity order, the framed ultraviolet logarithm in the
physical spatial chart maps to the Fourier readout of the same first
integration. Use the signed input identity on each Gaussian moment, then
apply the ordinary logarithm. The profile plateau is the one recorded by
the framed stop (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sampledSourceUVOrder_eq_spatial_of_plateau
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} {hT : T ∈ F.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0)
    {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (r : ℕ)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k = 1) :
    let P := sourceFastSetup S.family S.member
    let slow := witnessMovingRetainedEmbedding T y P
    let V := lastModeSampledSourceSpatialInput F β ξ hT cut y c out
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E A)
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let J := witnessSpatialOutputToEmbedding y (c / Real.sqrt cut.cutoff.d.val)
      (c * Real.sqrt cut.cutoff.d.val) slow out
    hmsosSampledSourceUVOrder F β ξ T hT cut.cutoff.weights y P
        (torusFirstStepProjectSources T E A) r =
      ExteriorAlgebra.map J
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
          (externalCovarianceFunctional C) V) r) := by
  intro P slow V C J
  let Aₜ := torusFirstStepProjectSources T E A
  let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let U := torusFirstStepRGInsertion F β ξ T hT cut.cutoff.weights y Aₜ
  have hsupp (e : RGTorusEdgeOrbit T) (he : e ∉ marks) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right fun hx => he (Finset.mem_image.mpr ⟨x.val, x.property, hx⟩)
  have hp := witnessMovingRetained_externalPlateau_of_periodicPlateau T cut y P hplateau
  have hV := lastModeSampledSourceSpatialInput_map_of_plateau F β ξ hT cut y c hc out slow hp marks Aₜ hsupp
  change ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y (c / Real.sqrt cut.cutoff.d.val)
    (c * Real.sqrt cut.cutoff.d.val) slow out) V =
    ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow) U at hV
  unfold hmsosSampledSourceUVOrder
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  congr 1
  ext j
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
  have hj := witnessMovingIntegration_eq_map_of_spatial S.family S.member y
    (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) out
    (U ^ j) (V ^ j) (by rw [map_pow, map_pow, hV])
  exact congrArg (((j.factorial : ℂ)⁻¹) • ·) hj

set_option backward.isDefEq.respectTransparency false in
/-- The scalar of the framed connected increment is the signed torus
tuple sum on the exact spatial stop. The exterior change of variables
preserves the empty coefficient, so the identity applies at singular
twists as well (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sampledSourceUVScalar_eq_torusRows_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} {hT : T ∈ F.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0)
    {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k = 1) :
    let P := sourceFastSetup S.family S.member
    let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let Aₜ := torusFirstStepProjectSources T E A
    let V a := lastModeSampledSourceSpatialInput F β ξ hT cut y c out marks a
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let term a := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (externalCovarianceFunctional C) (V a))
    let row (i : HmsosSampledUVTorusTuple T E) :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT cut.cutoff.weights y P i ∅
    Summable (term Aₜ) → Summable (term 0) → Summable (fun i => ‖row i‖) →
    grassmannScalarPart n ((∑' r, term Aₜ r) - (∑' r, term 0 r)) = ∑' i, row i := by
  intro P marks Aₜ V C term row hA hzero hrow
  have hsupport (e : RGTorusEdgeOrbit T) (he : e ∉ marks) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right fun hx => he (Finset.mem_image.mpr ⟨x.val, x.property, hx⟩)
  have hz : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  let scalar := (grassmannScalarPart n).toContinuousLinearMap
  rw [← hA.tsum_sub hzero, show grassmannScalarPart n _ = scalar _ from rfl,
    scalar.map_tsum (hA.sub hzero)]
  let f r := scalar (term Aₜ r - term 0 r)
  change (∑' r, f r) = _
  have hf : Summable f := (hA.sub hzero).mapL scalar
  have hf₀ : f 0 = 0 := by simp [f, term, firstSourceOrdinaryLogCoefficient]
  have hsum := hf.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, hf₀, zero_add] at hsum
  rw [← hsum, hrow.of_norm.tsum_sigma]
  simp only [tsum_fintype]
  refine tsum_congr fun r => ?_
  have hA' := S.sampledSourceUVOrder_eq_spatial_of_plateau (β := β) (ξ := ξ) (hT := hT)
    cut c hc out E A (r + 1) hplateau
  have h₀ := S.sampledSourceUVOrder_eq_spatial_of_plateau (β := β) (ξ := ξ) (hT := hT)
    cut c hc out E 0 (r + 1) hplateau
  dsimp only at hA' h₀
  simp only [hz] at h₀
  have hχ (i) := (witnessMovingCutoff_mem_Icc S.family S.member (hmsosStoppedMomentum T y i)).2
  have h (a) := hmsosSampledSourceUVOrder_eq_siteReadout F β ξ T hT cut.cutoff.weights y P hχ a (r + 1)
  have hscA := congrArg (grassmannScalarPart _) ((h Aₜ).symm.trans hA')
  have hsc₀ := congrArg (grassmannScalarPart _) ((h 0).symm.trans h₀)
  simp only [grassmannScalarPart_exteriorMap] at hscA hsc₀
  change grassmannScalarPart n (term Aₜ (r + 1) - term 0 (r + 1)) = _
  rw [map_sub, ← hscA, ← hsc₀, ← map_sub]
  exact hmsosCanonicalSampledUVIncrement_coordinate_eq_markedRows F β ξ T hT cut.cutoff.weights y P
    marks Aₜ hsupport r ∅

/-- Apply the ultraviolet tuple comparison to the scalar in the physical
partition prefix. The frame's recorded family and parameter select the
same covariance as the planar readout. The planar `HasSum` is the
physical bulk kernel tie (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledFramedUVScalar_le_of_tupleDisc
    [LinearOrder FieldOccurrence]
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (v : W)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) {y : Fin 3 → ℂ} (stop : LastModeMovingCoordinates T y)
    (z : DressedSourceParameter (S.exactZero v).s₀.val (S.exactZero v).bStar)
    (hsame : (⟨stop.family, stop.member⟩ : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar) = ⟨(S.exactZero v).toFast, z⟩)
    (c : ℝ) (hc : c ≠ 0)
    {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (bound rate : ℝ) :
    let w := v.val.toLiquidHoneycombWeights
    let P := (S.exactZero v).physicalSetup z
    let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let Aₜ := torusFirstStepProjectSources T E A
    let V a := lastModeSampledSourceSpatialInput F β ξ hT (S.cut v) y c out marks a
    let C := witnessMovingPhysicalSiteCovariance T stop.family stop.member y
    let term a := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (externalCovarianceFunctional C) (V a))
    let torus (i : HmsosSampledUVTorusTuple T E) :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅
    let plane := hmsosMovingFirstStepSourceSummand Q (S.family v) L packing S.sites z E A ∅
    (∀ U, Summable (fun r => ‖(monomialBasis n).coord U (term Aₜ r)‖)) →
    (∀ U, Summable (fun r => ‖(monomialBasis n).coord U (term 0 r)‖)) →
    Summable (fun i => ‖torus i‖) →
    HasSum plane (coefficientRgFirstStepUltravioletSource kernel E A) →
    ‖(∑' i, torus i) - ∑' i, plane i‖ ≤ bound * Real.exp (-rate * Real.sqrt (T.scale : ℝ)) →
    ‖grassmannScalarPart n ((∑' r, term Aₜ r) - (∑' r, term 0 r)) -
      coefficientRgFirstStepUltravioletSource kernel E A‖ ≤
        bound * Real.exp (-rate * Real.sqrt (T.scale : ℝ)) := by
  intro w P marks Aₜ V C term torus plane hA hzero htorus hbulk hbound
  have hsetup : sourceFastSetup stop.family stop.member = P :=
    (congrArg (fun q : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup q.1 q.2) hsame).trans
      (lastMode_sourceFastSetup_toExactZero (S.exactZero v) z)
  have hfamily := congrArg Sigma.fst hsame
  have htorus' : ∀ i : HmsosSampledUVTorusTuple T E,
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT (S.cut v).cutoff.weights y
          (sourceFastSetup stop.family stop.member) i ∅ = torus i := by
    intro i
    rw [hsetup, (S.cut_eq v).1]
  have heq := stop.sampledSourceUVScalar_eq_torusRows_of_summable (β := β) (ξ := ξ)
    (hT := hT) (S.cut v) c hc out E A (S.sourcePlateau v stop hfamily)
    (firstSourceExternal_norm_summable_of_coordinates (term Aₜ) hA).of_norm
    (firstSourceExternal_norm_summable_of_coordinates (term 0) hzero).of_norm
    (htorus.congr fun i => congrArg norm (htorus' i).symm)
  have hscalar : grassmannScalarPart n ((∑' r, term Aₜ r) - (∑' r, term 0 r)) =
      ∑' i, torus i := heq.trans (tsum_congr htorus')
  simpa only [hscalar, ← hbulk.tsum_eq] using hbound

end TiltedIsing.Impl.Transfer
