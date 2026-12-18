-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactFirstStep
public import TiltedIsing.Impl.RG.GeneralFamilyCompactMovingSignedStep
public import TiltedIsing.Impl.RG.GeneralFamilyCompactTorusTaylor
public import TiltedIsing.Impl.RG.GeneralFamilyIndexedMovingWitness
public import TiltedIsing.Impl.RG.GeneralFamilyNativeEndpointNorm
public import TiltedIsing.Impl.RG.GeneralFamilyNativeCorrectionShellControl
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartSelection
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartHalfScale
import Mathlib.Tactic

/-! # The common bulk, moving and finite torus first integration -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter Lozenge Dimers Grassmann Transfer Topology
open scoped ENNReal NNReal Topology

local instance generalFamilyMovingChartJointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private def commonNormalizedWeight (w : LiquidHoneycombWeights) : NormalizedLiquidWeight :=
  ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩

private theorem commonNormalizedWeight_compact (W : CoefficientRgCompactLiquidWeightSet) :
    IsCompact (commonNormalizedWeight '' W.weights) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [Set.image_image]
  let coords (z : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
  have hc : Continuous coords :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  convert W.coordinates_compact.image hc using 1
  rw [Set.image_image]
  rfl

private theorem firstStepAt_smallerRadius
    {F : Family} {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {p : ℝ × ℝ} {hp : p ∈ (F.D.slice β).parameterRange}
    {Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p hp}
    {L : ℕ+} {T : Dimers.PlaneHoneycombMatching} {D : FirstIntegrationCutoff}
    {c a : {x : ℝ // 0 < x}} {R R' δ C B : ℝ} {ε : ConditionalRGDegreeParameter}
    {s κ : {x : ℝ // 0 < x}} {twist : Fin 3 → ℂ}
    (h : GeneralFamilyFirstStepAt Q L T D firstParametersProfile c a R δ C B ε s κ twist)
    (hR : R' ≤ R) :
    GeneralFamilyFirstStepAt Q L T D firstParametersProfile c a R' δ C B ε s κ twist := by
  obtain ⟨hzero,hscalar,htranslation,hmatching,hsources,hendpoint,hmoments⟩ := h
  exact ⟨hzero,hscalar,htranslation,hmatching,fun ρ hρ => hsources ρ (hρ.trans hR),
    hendpoint,fun ρ hρ => hmoments ρ (hρ.trans hR)⟩

private theorem commonTorusFirstStepAt_of_taylor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (cut : TorusFirstStepCutoff)
    (hprofile : cut.profile = firstParametersProfile) (c : {x : ℝ // 0 < x})
    (a aTorus ηTorus R : ℝ) (ha : 0 < a) (haTorus : 0 < aTorus) (hat : a ≤ aTorus)
    (hηTorus : 0 < ηTorus) (N : ℕ) (C δ M δOrig : ℝ≥0∞)
    (hC : C ≠ ⊤) (hδ : δ ≠ ⊤) (hCM : M ≤ C) (hδT : δOrig ≤ δ)
    (hsep : ∀ (_T : RGTorusShape) (_y : Fin 3 → ℂ), 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hTorus' : ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ R →
      ∀ (J : Finset (RGTorusEdgeOrbit T)) (n : ℕ)
        (out : Fin (2*n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
      let base := torusFirstTreesInputBaseScalar (F := J) D β ξ hT cut.cutoff.weights y
      (∀ root, torusFirstTreesActualMarkedTaylorMass cut y c.val aTorus ρ out base root ≤
        M * (δOrig + ENNReal.ofReal ρ) ∧
        torusFirstTreesActualMarkedTaylorMass cut y c.val aTorus ρ out base root ≠ ⊤) ∧
      (torusFirstTreesActualConstantTaylorMass cut y c.val ρ out base ≤
        M * (δOrig * Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) + ENNReal.ofReal ρ * J.card)) ∧
      ∀ root, torusFirstTreesFullFootprintRootedMass cut y c.val (2*aTorus) ηTorus ρ out base root ≤
        M * (δOrig + ENNReal.ofReal ρ)) :
    (∀ z : HexCoord, TorusFirstStepBulkLimitAt D β ξ cut c.val a R z) ∧
    ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
    ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ R →
    ∀ (J : Finset (RGTorusEdgeOrbit T)) (n : ℕ)
      (out : Fin (2*n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
      TorusFirstStepFiniteConclusion D β hβ ξ hξ hT cut y hy c.val aTorus ρ C δ (F := J) out ∧
      ∀ root,
        let base (p : TorusFirstTreesInput T J) :=
          torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
            torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
        torusFirstTreesFullFootprintRootedMass cut y c.val (2*aTorus) ηTorus ρ out base root ≤
          C * (δ + ENNReal.ofReal ρ) := by
  constructor
  · intro z
    let B := C * (δ + ENNReal.ofReal R)
    have hB : B ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨hδ, ENNReal.ofReal_ne_top⟩)
    have hreserve : TorusFirstTreesReservedAt D β ξ cut c.val aTorus ηTorus R B := by
      refine ⟨N,?_⟩
      intro T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax n out base root
      have hraw := (hTorus' T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax Finset.univ n out).2.2 root
      have hcharge : _ ≤ B :=
        mul_le_mul' hCM (add_le_add hδT (ENNReal.ofReal_le_ofReal hρmax))
      refine le_trans ?_ hcharge
      simpa only [base,torusFirstTreesFullFootprintRootedMass,
        torusFirstTrees_patchInputSign_actualCoordinate_norm] using hraw
    obtain ⟨hfixed,hanchored,hagree⟩ :=
      torusFirstStep_bulkLimitAt_of_reserved D β hβ ξ hξ cut hprofile c.val aTorus ηTorus R
        haTorus hηTorus B hB hreserve
    exact ⟨hfixed,fun a' hp hl => hanchored a' hp (hl.trans_le hat),hagree⟩
  · intro T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax J n out
    have hraw := hTorus' T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax J n out
    refine ⟨torusFirstStep_finiteConclusion_of_nodeEstimates D β hβ ξ hξ hT cut y hy₀ hy₁ hy₂
      c.val aTorus ρ c.property haTorus.le hρ (hsep T y) C δ hC hδ J out
      ⟨fun root => ⟨(hraw.1 root).1.trans (mul_le_mul' hCM (add_le_add hδT le_rfl)),
        (hraw.1 root).2⟩,
        hraw.2.1.trans (mul_le_mul' hCM (add_le_add (mul_le_mul' hδT le_rfl) le_rfl))⟩,?_⟩
    intro root base
    have hh := (hraw.2.2 root).trans (mul_le_mul' hCM (add_le_add hδT le_rfl))
    simpa only [base,torusFirstTreesFullFootprintRootedMass,
      torusFirstTrees_patchInputSign_actualCoordinate_norm] using hh

private theorem jointMovingPoint_bound (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    ‖dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1-F.source.chart.p 0‖ ≤
      (dressedSourcePointEstimate F.source).pointBound * F.s₀.1 := by
  let G := dressedSourcePointEstimate F.source
  let α := dressedSourceFastScale F.source
  have hspec := dressedSourceFastScale_spec F.source
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hαpos : 0 < α := hspec.1
  have hαone : α ≤ 1 := hspec.2.2.2.2
  have hsα : F.s₀.1 ≤ α := F.s₀_small
  have hbα : F.bStar ≤ α := F.bStar_small
  have hs1 : F.s₀.1 ≤ 1 := hsα.trans hαone
  have hb1 : F.bStar ≤ 1 := hbα.trans hαone
  have hprodα : F.bStar * F.s₀.1 ^ 2 ≤ α := by
    have hsquare : F.s₀.1 ^ 2 ≤ α ^ 2 :=
      (sq_le_sq₀ F.s₀.property.le hαpos.le).2 hsα
    have hαsquare : α ^ 2 ≤ 1 := by
      simpa using (sq_le_sq₀ hαpos.le (by norm_num : (0:ℝ) ≤ 1)).2 hαone
    have hcube : α ^ 3 ≤ α := by
      have := mul_le_mul_of_nonneg_left hαsquare hαpos.le
      nlinarith
    calc
      _ ≤ α * α ^ 2 := mul_le_mul hbα hsquare (sq_nonneg _) hαpos.le
      _ = α ^ 3 := by ring
      _ ≤ α := hcube
  have hpointPremise : F.bStar * F.s₀.1 ^ 2 < G.scaleBound := by
    have hle : α ≤ G.scaleBound/2 := hspec.2.1.trans hsmall.2.2.2.1
    linarith [G.scaleBound_pos]
  have hpoint := G.point_spec F.s₀.1 F.s₀.property hs1 F.bStar F.bStar_pos
    hpointPremise y.1 y.2
  have hy1 : physicalChartParameterNorm y.1 ≤ 1 :=
    y.2.trans (mul_le_one₀ hb1 F.s₀.property.le hs1)
  exact hpoint.trans (mul_le_of_le_one_right (mul_nonneg G.pointBound_pos.le F.s₀.property.le) hy1)

/-- A nonzero moving cutoff lies inside the ball about the static root. -/
private theorem movingPoint_add_mem_staticBall (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (ν : Fin 2) (q : ℝ × ℝ)
    (hq : physicalDispersionAdaptedCutoff (sourceFastSetup F y) q ≠ 0) :
    ‖movingFirstStepFermiPoints F y ν + q - Complex.equivRealProd (F.source.chart.p ν)‖ ≤
      firstStepFamilyMovingSupportConstant F.source * F.s₀.val := by
  let C := dressedSourceChartControl F.source
  let P := sourceFastSetup F y
  let pY := dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1
  have hscale : dressedSourceFastScale F.source ≤ C.scaleBound := by
    calc
      _ ≤ dressedDispersionSourceSmallScale F.source :=
        (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source :=
        (dressedDispersionSourceSmallScale_spec F.source).2.1
      _ ≤ dressedSourceChartEpsilon F.source :=
        (dressedSourceContinuityEpsilon_spec F.source).2.1
      _ = C.scaleBound := rfl
  have hqbound (q : ℝ × ℝ) (hq : physicalDispersionAdaptedCutoff P q ≠ 0) :
      ‖q‖ ≤ C.matrixBound*F.s₀.1 := by
    apply (momentumProductNorm_le q).trans
    apply C.plusSupport F.s₀.1 F.s₀.property (F.s₀_small.trans hscale)
      F.bStar F.bStar_pos (F.bStar_small.trans hscale) y.1 y.2 q
    simpa [P, sourceFastSetup, dressedDispersionSourceFamilySetup_cutoff_eq,
      DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter] using hq
  have hcenter (i : Fin 2) :
      ‖Complex.equivRealProd (physicalDispersionPoint P i)-
        Complex.equivRealProd (F.source.chart.p i)‖ ≤
        (dressedSourcePointEstimate F.source).pointBound*F.s₀.1 := by
    have hmove := jointMovingPoint_bound F y
    have hnorm (z : ℂ) : ‖Complex.equivRealProd z‖ ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact max_le (by simpa [Complex.equivRealProd, Real.norm_eq_abs] using Complex.abs_re_le_norm z)
        (by simpa [Complex.equivRealProd, Real.norm_eq_abs] using Complex.abs_im_le_norm z)
    have hpoint : physicalDispersionPlusPoint P = pY := rfl
    fin_cases i
    · simpa [physicalDispersionPoint, hpoint, pY] using
        (hnorm (pY-F.source.chart.p 0)).trans hmove
    · change ‖Complex.equivRealProd (physicalDispersionPoint P 1)-
        Complex.equivRealProd (F.source.chart.p 1)‖ ≤ _
      rw [F.source.chart.minus_eq_neg_plus]
      have heq : Complex.equivRealProd (physicalDispersionPoint P 1)-
          Complex.equivRealProd (-F.source.chart.p 0) =
          -Complex.equivRealProd (pY-F.source.chart.p 0) := by
        ext <;> simp [physicalDispersionPoint, hpoint, Complex.equivRealProd] <;> ring
      rw [heq, norm_neg]
      exact (hnorm (pY-F.source.chart.p 0)).trans hmove
  have hl := hqbound q hq
  have hc := hcenter ν
  have hsum := (norm_add_le (Complex.equivRealProd (physicalDispersionPoint P ν) -
    Complex.equivRealProd (F.source.chart.p ν)) q).trans (add_le_add hc hl)
  change ‖Complex.equivRealProd (physicalDispersionPoint P ν) + q -
      Complex.equivRealProd (F.source.chart.p ν)‖ ≤ _
  rw [show Complex.equivRealProd (physicalDispersionPoint P ν) + q -
        Complex.equivRealProd (F.source.chart.p ν) =
        (Complex.equivRealProd (physicalDispersionPoint P ν) -
        Complex.equivRealProd (F.source.chart.p ν)) + q by abel]
  exact hsum.trans_eq (by unfold firstStepFamilyMovingSupportConstant; dsimp [C]; ring)

/-- The exterior cutoff is one in the ball about either static root. -/
private theorem firstParametersCutoff_eq_one_of_staticBall (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w/4) (k : ℝ × ℝ) (ν : Fin 2)
    (h : ‖k - Complex.equivRealProd ((kasteleynFamilyChart w).p ν)‖ ≤ d) :
    (firstParametersCutoff w d hd hangle).chi k = 1 := by
  let cut := firstParametersCutoff w d hd hangle
  have hb (p : ℝ × ℝ) (hr : ‖k-p‖ ≤ d) : firstParametersBump d p k = 1 := by
    apply infraredExternalCutoffProfile_one
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    calc
      _ ≤ d⁻¹ * d := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hd.le)
      _ = 1 := inv_mul_cancel₀ hd.ne'
  have hupper := (cut.chi_range k).2
  change firstParametersBump d (liquidRootPlus w) k + firstParametersBump d (liquidRootMinus w) k ≤ 1 at hupper
  change firstParametersBump d (liquidRootPlus w) k + firstParametersBump d (liquidRootMinus w) k = 1
  apply le_antisymm hupper
  fin_cases ν
  · have hr : ‖k-liquidRootPlus w‖ ≤ d := by simpa [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd] using h
    rw [hb _ hr]
    linarith [firstParametersBump_nonneg d (liquidRootMinus w) k]
  · have hr : ‖k-liquidRootMinus w‖ ≤ d := by simpa [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd] using h
    rw [hb _ hr]
    linarith [firstParametersBump_nonneg d (liquidRootPlus w) k]

/-- The common first integration and the uniform moving native charts
on the same compact weights, canonical split, and exterior cutoff.
Every active native shell lies on the static exterior plateau.
Theorem 5.13 [`thm:bulk-first-step`]; §5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]. -/
theorem generalFamilyCommonFirstStepWithMovingNativeCharts_of_externalInputs
    (F : Family) (hF : Admissible F) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ W : CoefficientRgCompactLiquidWeightSet, ∃ r > 0,
      (∀ θ : F.K,
        (∀ w : LiquidHoneycombWeights, ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
            (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hF.1.2 _ θ.property)))‖ ≤ r →
          w ∈ W.weights) ∧
        Metric.closedBall (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
          (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hF.1.2 _ θ.property)))) r ⊆
          coefficientRgLogLiquidCoordinates '' W.weights) ∧
    ∃ (d : ℝ) (hd : 0 < d) (s₀ : {x : ℝ // 0 < x}) (b : ℝ) (a : {x : ℝ // 0 < x}) (R C q : ℝ),
      0 < R ∧ R ≤ 1 ∧ 1 ≤ C ∧ 0 < q ∧
    ∃ (hb : 0 < b) (hangle : ∀ w ∈ W.weights, d ≤ liquidRootAngle₁ w / 4)
      (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching)
      (Cmov : FirstStepFamilyConstants)
      (K : ∀ _ : W.weights, FirstStepFamilyData (DressedSourceParameter s₀.val b) Cmov)
      (aBulk aMov : {x : ℝ // 0 < x}) (aTorus ηTorus CBulk qBulk : ℝ)
      (sBulk κ : {x : ℝ // 0 < x}) (ηBulk : ℝ)
      (Wt : ∀ i : W.weights, DressedSourceWitness (kasteleynDressedDispersionSourceData i.val))
      (hs : ∀ i : W.weights, s₀.val ≤ dressedSourceFastScale
        (kasteleynDressedDispersionSourceWith i.val (Wt i)))
      (hbs : ∀ i : W.weights, b ≤ dressedSourceFastScale
        (kasteleynDressedDispersionSourceWith i.val (Wt i)))
      (aQ AQ rate κMax ρMax : ℝ) (native : W.weights → AdaptedInfraredCutoffData),
      Cmov.scale = d ∧ a.val ≤ aBulk.val ∧ a.val ≤ aMov.val ∧ a.val ≤ aTorus ∧
      0 < ηTorus ∧ 1 ≤ CBulk ∧ CBulk ≤ C ∧ q ≤ qBulk ∧ 0 < ηBulk ∧
      2*κ.val*Real.sqrt sBulk.val + ηBulk ≤ aBulk.val ∧
      let cut := fun i : W.weights => generalFamilyPressureCutoff c.val d c.property hd i.val
      (∀ i : W.weights, (cut i).profile = firstParametersProfile ∧
        (cut i).cutoff = firstParametersCutoff i.val d hd (hangle i.val i.property)) ∧
      (∀ i : W.weights,
        6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
        4*d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi) ∧
      let fast (i : W.weights) := kasteleynMovingFastFamilyOf i.val (Wt i) s₀ b hb (hs i) (hbs i)

      (∃ (O : W.weights → DressedSourceParameter s₀.val b → AdaptedInfraredCutoffData)
         (B q κg c₁ cΓ : ℝ), 0 < B ∧ 0 < q ∧ 0 < κg ∧ 0 < c₁ ∧ 0 < cΓ ∧
        (∀ a b : ℕ, ∃ Cdec cdec : ℝ, 0 < Cdec ∧ 0 < cdec ∧
          ∀ i z ν x,
            let sN := (movingNativeScale s₀).val
            ‖shellMultiPartial (shellInverseFourierInterpolation
              (movingNativeCorrectionSymbol (O i z) ν)) (a,b) x‖ ≤
                Cdec * sN^(1+(a+b)) * Real.exp (-cdec * Real.sqrt (sN * momentumNorm x))) ∧
        (∀ (i : W.weights) (z : DressedSourceParameter s₀.val b),
          let A := movingNativeChart (O i z)
          let P := sourceFastSetup (fast i) z
          (O i z).shell.dStar = s₀ ∧ A.shell.dStar = movingNativeScale s₀ ∧
          A.shell.p = movingFirstStepFermiPoints (fast i) z ∧ A.shell.D = physicalDressedDispersion P ∧
          (∀ p, adaptedInfraredCutoff (O i z) 0 p = physicalDispersionAdaptedCutoff P p) ∧
          (∀ j p, nativeAdaptedInfraredCutoff A j p ≠ 0 → physicalDispersionAdaptedCutoff P p = 1) ∧
          (∀ j ν p, nativeAdaptedInfraredCutoff A j p ≠ 0 → (cut i).cutoff.chi (A.shell.p ν+p) = 1) ∧
          Nonempty (JetKernelTreeShellControl (sourceRGShellPairing A (movingNativeCorrectionSymbol (O i z)))
            κg (movingNativeScale s₀).val c₁ cΓ)) ∧
        ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ θ : F.K,
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β)
            β hβ θ.val (coefficientRgSlopeMemSlice F.range θ.property β))
          let sN := movingNativeScale s₀
          let κ : {x : ℝ // 0 < x} := ⟨aMov.val / 8, div_pos aMov.property (by norm_num)⟩
          let η := aMov.val / 2
          let budget := (16 * (1 + 4 / η^2 + 24 / η^4) * (sN.val^2)⁻¹) *
            (B * Real.exp (-q * Real.rpow β (2/5)))
          ∀ (i : W.weights) (z : DressedSourceParameter s₀.val b)
            (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
            (∀ (ρ : ℝ≥0), (ρ : ℝ) ≤ R →
              firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites z) aMov c ρ ≤
                ENNReal.ofReal (B * (Real.exp (-q * Real.rpow β (2/5)) + (ρ : ℝ)))) ∧
            (∀ J : Finset FirstSourceEdge, MovingFirstStepSignedSourceExpansion Q (K i) L T sites z R J) ∧
            ∃ hp : ∀ u v, u ≠ v →
                2 * sN.val < momentumTorusDistance ((O i z).shell.p u) ((O i z).shell.p v),
            ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (K i) L T 1 sites z) aMov c ≠ ⊤,
              let V := movingFirstStepPhysicalInteraction Q L T (K i) z sites aMov c sN
                (O i z).shell.p hp hK
              V.fermiPoint = (O i z).shell.p ∧
              2 * κ.val * Real.sqrt sN.val + η ≤ aMov.val ∧
              InitialEndpointMomentBudget V ε sN κ budget ∧
              ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ε.val⁻¹ → CoefficientRgMovingEndpointBoundsAt V ε sN κ ρ budget) ∧
      (∀ i : W.weights,
        let A := native i
        A.shell.dStar.val ≤ min 1 d ∧
        A.shell.D = kasteleynSymbol i.val ∧
        A.shell.p 0 = liquidRootPlus i.val ∧ A.shell.p 1 = liquidRootMinus i.val ∧
        2*A.shell.dStar.val*‖A.A.symm.toContinuousLinearMap‖ ≤ d ∧
        ∀ j k q, nativeAdaptedInfraredShell A j q ≠ 0 → (cut i).cutoff.chi (A.shell.p k + q) = 1) ∧
      (∀ i : W.weights, let A := native i
        ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing A (nativeFirstStepCorrectionSymbol d A)) κ A.shell.dStar.val c₁ cΓ)) ∧
      0 < aQ ∧ 0 < AQ ∧ 0 < rate ∧ 0 < κMax ∧ 1 ≤ ρMax ∧
      (∀ m : CoefficientRgMarkedEnvelopeFamily F.D, F.marks = some m →
        ∀ (t κ' ρ' : ℝ), 0 ≤ t → t ≤ d → κ' ≤ κMax → ρ' ≤ ρMax →
          κ' * Real.sqrt t ≤ aQ/2 ∧ 2*(ρ' * Real.sqrt t) ≤ c.val/2) ∧
      (∀ i : W.weights,
          d = firstStepFamilyMovingSupportConstant (fast i).source * s₀.val ∧
          (K i).weights = i.val ∧
          (∀ z x, (K i).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (fast i) z x) ∧
          (∀ z k, (K i).externalMultiplier z k =
            firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2*d) k) ∧
          ∀ z, MovingPhysicalGaussianReorganization (fast i) z) ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∃ (hβ : β ∈ D.betaRange) (N : ℕ),
        ∀ θ : F.K,
          let hθ := coefficientRgSlopeMemSlice F.range θ.property β
          let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ θ.val hθ)
          ∀ i : W.weights,
          let δ := C * Real.exp (-q * Real.rpow β (2/5))
          let δBulk := CBulk * Real.exp (-qBulk * Real.rpow β (2/5))
          (∀ (twist : Fin 3 → ℂ), (∀ j, ‖twist j‖ = 1) →
            GeneralFamilyFirstStepAt Q L (packing i) (cut i).cutoff firstParametersProfile c aBulk
              R δBulk CBulk (initialEndpoint_initialBudget sBulk.val ηBulk CBulk qBulk β)
              ε sBulk κ twist ∧
            let A := native i
            let η := aBulk.val/2
            let k : {x : ℝ // 0 < x} := ⟨aBulk.val/8, div_pos aBulk.property (by norm_num)⟩
            let Bnative := initialEndpoint_initialBudget A.shell.dStar.val η CBulk qBulk β
            ∀ sites : ℕ ≃ HexCoord,
              let S := initialEndpoint_bulkSignedKernel Q L (packing i) (cut i).cutoff twist
                firstParametersProfile.toFun (cut i).cutoff.d.val sites
              ∃ V : RenormalizedQuasiparticleInteraction,
                V.kernel = initialEndpoint_fermiKernel S (initialEndpoint_fermiPoints (cut i).cutoff.weights) ∧
                conditionalRGInfraredEndpointNorm ε A.shell.dStar k V.kernel ≤ ENNReal.ofReal Bnative ∧
                InitialEndpointMomentBudget V ε A.shell.dStar k Bnative ∧
                InitialEndpointLocalization V ∧ InitialEndpointScaleGain V ε A.shell.dStar k Bnative) ∧
          (∀ (z : DressedSourceParameter s₀.val b) (sites : ℕ ≃ HexCoord),
            (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
              firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L (packing i) sites z)
                aMov c ρ ≤ ENNReal.ofReal (C*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)))) ∧
            ∀ J : Finset FirstSourceEdge,
              MovingFirstStepSignedSourceExpansion Q (K i) L (packing i) sites z R J) ∧
          (∀ z : HexCoord, TorusFirstStepBulkLimitAt D β θ.val (cut i) c.val a.val R z) ∧
          (∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
            ∀ m : CoefficientRgMarkedEnvelopeFamily F.D, F.marks = some m →
            GeneralFamilyMovingWitnessAt F m β hβ θ.val hθ T hT i.val (cut i)
              (fast i) aQ c.val AQ rate) ∧
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
          ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ R →
          ∀ (J : Finset (RGTorusEdgeOrbit T)) (n : ℕ)
            (out : Fin (2*n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
            TorusFirstStepFiniteConclusion D β hβ θ.val hθ hT (cut i) y hy c.val aTorus ρ
              (ENNReal.ofReal C) (ENNReal.ofReal δ) (F := J) out ∧
            ∀ root,
              let base (p : TorusFirstTreesInput T J) :=
                torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
                  torusFirstTreesInputBaseScalar D β θ.val hT (cut i).cutoff.weights y p
              torusFirstTreesFullFootprintRootedMass (cut i) y c.val (2*aTorus) ηTorus ρ
                out base root ≤ ENNReal.ofReal C * (ENNReal.ofReal δ + ENNReal.ofReal ρ) := by
  intro c
  have hc : 1 ≤ c.val := by
    change 1 ≤ 16 / ε.val
    apply (le_div_iff₀ ε.property.1).2
    linarith [ε.property.2]
  obtain ⟨W,r,hr,hW⟩ := coefficientRgCompactLiquidWeightSet_and_chart_near_slopes F.K hF.1
  let K₀ := commonNormalizedWeight '' W.weights
  have hK₀ : IsCompact K₀ := commonNormalizedWeight_compact W
  have hm (i : W.weights) : commonNormalizedWeight i.val ∈ K₀ := ⟨i.val,i.property,rfl⟩
  have hn (i : W.weights) : (commonNormalizedWeight i.val).toLiquidHoneycombWeights = i.val := by
    rcases i with ⟨w, hw⟩
    cases w
    rfl
  obtain ⟨cap, hcap, hpressure⟩ :=
    generalFamilyPressureCutoff_eq_static_of_smallRadius K₀ hK₀ c.val c.property
  obtain ⟨support, hsupport, hmoving⟩ :=
    generalFamilyCompactMovingSignedStep_onWeights_of_externalInputs F W c hc hexistence hparity
  obtain ⟨markCap,hmarkCap,hprepare⟩ :=
    generalFamilyIndexedMovingWitness_of_externalInputs F K₀ hK₀ hexistence hparity c.val c.property
  obtain ⟨small, hsmall, hmoving⟩ :=
    hmoving (min cap (min markCap (1/2))) (lt_min hcap (lt_min hmarkCap (by norm_num)))
  obtain ⟨I, _, S, Ag, Bg, _, _, hI, _, hS, hAg, hBg, _, _, hphysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  obtain ⟨d,hd,hdCap,hangle,L,packing,aBulk,RBulk,CBulk,qBulk,sBulk,κ,ηBulk,
    hRBulk,hRBulk₁,hCBulk,hqBulk,_,_,hηBulk,hκ,hgeometry,_,_,hstatic⟩ :=
    generalFamilyCompactFirstStep_onWeights_of_externalInputs F hF ε W
      (mul_pos hsupport (lt_min hsmall (lt_min one_pos hS))) hexistence hparity hbulk
  -- The pressure cap is part of the static radius choice.
  have hdNew : d ≤ support * min small (min 1 S) := hdCap.trans (min_le_left _ _)
  have hdSmall : d ≤ support * small := hdNew.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hsupport.le)
  let s₀ : {x : ℝ // 0 < x} := ⟨d/support, div_pos hd hsupport⟩
  have hs₀ : s₀.val ≤ small := by
    apply (div_le_iff₀ hsupport).2
    simpa only [mul_comm] using hdSmall
  obtain ⟨Cmov,K,aMov,RMov,BMov,qMov,hmoveCap,hmoveScale,hRMov,_,hBMov,hqMov,hfast,hmoving⟩ :=
    hmoving s₀ hs₀ small hsmall le_rfl
  have heqScale : Cmov.scale = d := hmoveScale.trans (by
    change support * (d/support) = d
    rw [mul_comm, div_mul_cancel₀ _ hsupport.ne'])
  have hdPressure : d ≤ cap := heqScale ▸ hmoveCap.trans (min_le_left _ _)
  have hdMark : d ≤ markCap := heqScale ▸ hmoveCap.trans
    ((min_le_right _ _).trans (min_le_left _ _))
  choose Wt hs hbs hfast using hfast
  let fast (i : W.weights) := kasteleynMovingFastFamilyOf i.val (Wt i) s₀ small hsmall (hs i) (hbs i)
  let back (w : K₀) : W.weights := ⟨w.val.toLiquidHoneycombWeights, by
    obtain ⟨v,hv,heq⟩ := w.property
    rw [← heq]
    cases v
    exact hv⟩
  have hback (i : W.weights) : back ⟨commonNormalizedWeight i.val, hm i⟩ = i :=
    Subtype.ext (hn i)
  let ff (w : K₀) := fast (back w)
  have hffchart (w : K₀) : (ff w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights :=
    rfl
  have hffscale (w : K₀) : (ff w).s₀ = s₀ := rfl
  have hffsupport (w : K₀) :
      firstStepFamilyMovingSupportConstant (ff w).source * s₀.val ≤ d :=
    (heqScale.symm.trans (hfast (back w)).2.2.2.1).ge
  have hMark :
      ∃ aQ AQ rate κMax ρMax : ℝ, 0 < aQ ∧ 0 < AQ ∧ 0 < rate ∧ 0 < κMax ∧ 1 ≤ ρMax ∧
      (∀ m : CoefficientRgMarkedEnvelopeFamily F.D, F.marks = some m →
        ∀ (t κ' ρ' : ℝ), 0 ≤ t → t ≤ d → κ' ≤ κMax → ρ' ≤ ρMax →
          κ' * Real.sqrt t ≤ aQ/2 ∧ 2*(ρ' * Real.sqrt t) ≤ c.val/2) ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (w : K₀)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ m : CoefficientRgMarkedEnvelopeFamily F.D, F.marks = some m →
        GeneralFamilyMovingWitnessAt F m β hβ ξ hξ T hT w.val.toLiquidHoneycombWeights
          (generalFamilyPressureCutoff c.val d c.property hd w.val.toLiquidHoneycombWeights)
          (ff w) aQ c.val AQ rate := by
    cases hmOpt : F.marks with
    | none =>
      refine ⟨1,1,1,1,1,one_pos,one_pos,one_pos,one_pos,le_rfl,?_,?_⟩
      · intro m h
        cases h
      · exact Eventually.of_forall (fun β hβ => ⟨0, fun ξ hξ w T hT hN m h => by cases h⟩)
    | some m =>
      obtain ⟨aQ,AQ,rate,κMax,ρMax,haQ,hAQ,hrate,hκMax,hρMax,hguard,hwit⟩ :=
        hprepare d hd hdMark s₀ ff hffchart hffscale hffsupport m
      refine ⟨aQ,AQ,rate,κMax,ρMax,haQ,hAQ,hrate,hκMax,hρMax,fun _ _ => hguard,?_⟩
      filter_upwards [hwit] with β hβ
      intro D hmem
      obtain ⟨N,hN⟩ := hβ hmem
      refine ⟨N,?_⟩
      intro ξ hξ w T hT hsize m' hm'
      have heq : m = m' := Option.some.inj hm'
      subst m'
      exact hN ξ hξ w T hT hsize
  obtain ⟨aQ,AQ,rate,κMax,ρMax,haQ,hAQ,hrate,hκMax,hρMax,hguards,hWitness⟩ := hMark
  let cut (i : W.weights) := generalFamilyPressureCutoff c.val d c.property hd i.val
  have hcut (i : W.weights) : (cut i).cutoff = firstParametersCutoff i.val d hd (hangle i.val i.property) := by
    let w : K₀ := ⟨commonNormalizedWeight i.val, hm i⟩
    have h := hpressure w d hd hdPressure (by simpa only [w, hn i] using hangle i.val i.property)
    simpa only [w, hn i] using h
  have hNativeChart (i : W.weights) :=
    nativeFirstStepChart_exists_withScaleCap (cut i).cutoff (min 1 d) (lt_min one_pos hd)
  choose native hNative using hNativeChart
  have hNativeAt (i : W.weights) :
      (native i).shell.dStar.val ≤ min 1 d ∧
      (native i).shell.D = kasteleynSymbol i.val ∧
      (native i).shell.p 0 = liquidRootPlus i.val ∧ (native i).shell.p 1 = liquidRootMinus i.val ∧
      2*(native i).shell.dStar.val*‖(native i).A.symm.toContinuousLinearMap‖ ≤ d ∧
      ∀ j k q, nativeAdaptedInfraredShell (native i) j q ≠ 0 →
        (cut i).cutoff.chi ((native i).shell.p k + q) = 1 := by
    obtain ⟨hs,hD,hp₀,hp₁,hmargin,hinside⟩ := hNative i
    have hradius : (cut i).cutoff.d.val = d := congrArg (fun D => D.d.val) (hcut i)
    refine ⟨hs,hD,hp₀,hp₁,hmargin.trans_eq hradius,?_⟩
    intro j k q hq
    by_cases hz : nativeAdaptedInfraredCutoff (native i) j q = 0
    · apply hinside (j+1) k q
      intro hn
      exact hq (by simp only [nativeAdaptedInfraredShell,hz,hn,sub_self])
    · exact hinside j k q hz
  obtain ⟨aTorus,ηTorus,RTorus,CTorus,qTorus,M,haTorus,hηTorus,hRTorus,hCTorus,hqTorus,
    _,hM,hTorus⟩ := generalFamilyCompactTorusTaylor_of_externalInputs
    F.D K₀ hK₀ hparity hexistence c.val d c.property hd
  let a : {x : ℝ // 0 < x} :=
    ⟨min aBulk.val (min aMov.val aTorus), lt_min aBulk.property (lt_min aMov.property haTorus)⟩
  let R := min RBulk (min RMov.val RTorus)
  have hRMov' : (0 : ℝ) < RMov.val := by exact_mod_cast hRMov
  have hR : 0 < R := lt_min hRBulk (lt_min hRMov' hRTorus)
  have hRb : R ≤ RBulk := min_le_left _ _
  have hRm : R ≤ RMov.val := (min_le_right _ _).trans (min_le_left _ _)
  have hRt : R ≤ RTorus := (min_le_right _ _).trans (min_le_right _ _)
  let C := max CBulk (max BMov (max CTorus M.toReal))
  have hCb : CBulk ≤ C := le_max_left _ _
  have hCm : BMov ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCt : CTorus ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCM : M ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hM]
    exact ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let q := min qBulk (min qMov qTorus)
  have hq : 0 < q := lt_min hqBulk (lt_min hqMov hqTorus)
  have hat : a.val ≤ aTorus := (min_le_right _ _).trans (min_le_right _ _)
  have hNativeControl (i : W.weights) :=
    nativeFirstStepCorrection_treeShellControl i.val d hd (hgeometry i).2 (hgeometry i).1
      (native i) (hNativeAt i).2.1 (hNativeAt i).2.2.1 (hNativeAt i).2.2.2.1
      (hNativeAt i).2.2.2.2.1

  have hsm : s₀.val ≤ min small (min 1 S) := (div_le_iff₀ hsupport).2 (by simpa only [mul_comm] using hdNew)
  have hs₁ := hsm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsS := hsm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdDegree : 4 / ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  let X (i : W.weights) : DressedDispersionSourceExactZeroFamily :=
    ⟨(fast i).source, s₀, small, hsmall, (hfast i).1, (hfast i).2.1⟩
  obtain ⟨O, hO⟩ := movingNativeCharts_of_commonScale X s₀ (fun _ => rfl) (fun i => (hfast i).2.2.1)
  let J := W.weights × DressedSourceParameter s₀.val small
  let D (j : J) := O j.1 j.2
  have hchart (j : J) : S2PhysicalChart (X j.1).toFast j.2 (D j) := by
    obtain ⟨ht, _, hp, hD, hl, ha', hχ, _, _⟩ := hO j.1 j.2
    exact ⟨ht, hp, congrFun hD, hl, ha', hχ⟩
  have hbound (j : J) : firstStepFamilyMovingSupportConstant (X j.1).source ≤ support := by
    have h := ((hfast j.1).2.2.2.1).symm.trans hmoveScale
    exact (mul_right_cancel₀ s₀.property.ne' h).le
  have hgeom (j : J) :=
    hphysical j.1.val (X j.1).toFast rfl (hbound j) hsS j.2 (D j) (hchart j)
  have hsEq (j : J) : infraredScale (D j).shell 0 = s₀.val := by
    simpa only [infraredScale, pow_zero, div_one] using congrArg Subtype.val (hO j.1 j.2).1
  obtain ⟨κg,c₁,cΓ,hκg,hc₁,hcΓ,hg⟩ := movingNativeCorrection_treeShellControl_of_rescaledJets
    D I s₀.val Ag Bg hI s₀.property hAg hBg (fun j => (hgeom j).1)
    (fun j => (hsEq j).le) (fun j => (hgeom j).2.2.2)
  refine ⟨W,r,hr,hW,d,hd,s₀,small,a,R,C,q,hR,hRb.trans hRBulk₁,hCBulk.trans hCb,hq,hsmall,
    hangle,L,packing,Cmov,K,aBulk,aMov,aTorus,ηTorus,CBulk,qBulk,sBulk,κ,ηBulk,
    Wt,hs,hbs,aQ,AQ,rate,κMax,ρMax,native,heqScale,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),hat,hηTorus,hCBulk,hCb,
    min_le_left _ _,hηBulk,hκ,fun i => ⟨rfl,hcut i⟩,hgeometry,?_,hNativeAt,hNativeControl,haQ,hAQ,hrate,hκMax,hρMax,hguards,?_,?_⟩
  · refine ⟨O,BMov,qMov,κg,16*c₁,32*cΓ,hBMov,hqMov,hκg,by positivity,by positivity,?_,?_,?_⟩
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
      have hsN : s₀.val = 2 * sN := by change s₀.val = 2 * (s₀.val / 2); ring
      apply h.trans
      rw [hsN, mul_pow, ← mul_assoc]
      have hN : 0 < sN := (movingNativeScale s₀).property
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hcdec.le)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (momentumNorm_nonneg x))

    · intro i z
      obtain ⟨ht, htN, hp, hD, _, _, _, hcutEq, hplateau⟩ := hO i z
      obtain ⟨hg⟩ := hg (i,z)
      have hhalf := movingNativeCorrection_treeShellControl_halfScale hg
      rw [hsEq (i,z)] at hhalf
      refine ⟨ht, htN, hp, hD, hcutEq, hplateau, ?_, hhalf⟩
      intro j ν p hn
      rw [hcut i]
      apply firstParametersCutoff_eq_one_of_staticBall i.val d hd (hangle i.val i.property) _ ν
      rw [hp, ← heqScale, (hfast i).2.2.2.1]
      exact movingPoint_add_mem_staticBall (X i).toFast z ν p ((hplateau j p hn).trans_ne one_ne_zero)
    · filter_upwards [hmoving] with β hstep
      intro hβ θ Q sN κ η budget i z L' T sites
      obtain ⟨hnorm,hexp⟩ := (hstep hβ θ).1 i z L' T sites
      have ht := (hO i z).1
      have htN := (hO i z).2.1
      have hz := hnorm 0 hRMov.le
      rw [NNReal.coe_zero, add_zero] at hz
      have hend := movingNativeEndpoint_of_markedNorm Q L' T sites (K i) z (O i z)
        (ht.symm ▸ hs₁) aMov c ε hdDegree _ hz
      refine ⟨fun ρ hr' => hnorm ρ (hr'.trans hRm), ?_, ?_⟩
      · intro J src hsrc U
        exact hexp J src (fun e => (hsrc e).trans_le hRm) U
      · have hp : (movingNativeChart (O i z)).shell.p = (O i z).shell.p := rfl
        simpa only [htN, hp, sN, κ, η, budget] using hend
  · intro i
    obtain ⟨_,_,_,hscale,hw,hkernel,hext,hgaussian⟩ := hfast i
    exact ⟨heqScale.symm.trans hscale,hw,hkernel,
      fun z k => heqScale ▸ hext z k,hgaussian⟩
  filter_upwards [hstatic,hmoving,hTorus,hWitness,eventually_ge_atTop (0:ℝ)] with
    β hstatic hmoving hTorus hWitness hβ₀
  obtain ⟨hβ,hstatic⟩ := hstatic
  obtain ⟨N,hTorus⟩ := hTorus hβ
  obtain ⟨Nw,hWitness⟩ := hWitness hβ
  refine ⟨hβ,max N Nw,?_⟩
  intro θ hθ Q i δ δBulk
  have hrate (u : ℝ) (hu : q ≤ u) :
      Real.exp (-u * Real.rpow β (2/5)) ≤ Real.exp (-q * Real.rpow β (2/5)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Real.rpow_nonneg hβ₀ _))
  have hδT : ENNReal.ofReal (CTorus*Real.exp (-qTorus * Real.rpow β (2/5))) ≤
      ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal
    (mul_le_mul hCt (hrate qTorus ((min_le_right _ _).trans (min_le_right _ _)))
      (Real.exp_nonneg _) (zero_le_one.trans (hCBulk.trans hCb)))
  have hTorus' (T : RGTorusShape) hT hN y hy₀ hy₁ hy₂ (ρ : ℝ) hρ (hρR : ρ ≤ R) :=
    hTorus θ.val hθ T hT hN (commonNormalizedWeight i.val) (hm i) y hy₀ hy₁ hy₂ ρ hρ
      (hρR.trans hRt)
  have htogether := commonTorusFirstStepAt_of_taylor (F.D.slice β) β hβ θ.val hθ
    (cut i) rfl c a.val aTorus ηTorus R a.property haTorus hat hηTorus N
    (ENNReal.ofReal C) (ENNReal.ofReal δ)
    M (ENNReal.ofReal (CTorus*Real.exp (-qTorus * Real.rpow β (2/5))))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hCM hδT
    (fun T y => (witnessFirstStepQuantitativeCutoffFamily_spec c.val d c.property hd
      β θ.val T i.val y).2.2.2)
    (fun T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax => by
      simpa only [hn i] using hTorus' T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax)
  refine ⟨?_,?_,htogether.1,?_,?_⟩
  · intro twist htwist
    let B := initialEndpoint_initialBudget sBulk.val ηBulk CBulk qBulk β
    have hbulkAt : GeneralFamilyFirstStepAt Q L (packing i) (cut i).cutoff firstParametersProfile
        c aBulk R δBulk CBulk B ε sBulk κ twist := by
      rw [hcut i]
      exact firstStepAt_smallerRadius (hstatic θ i twist htwist).1 hRb
    refine ⟨hbulkAt,?_⟩
    have hnscale := (hNativeAt i).1.trans (min_le_left _ _)
    exact nativeEndpointNorm_of_firstStep Q L (packing i) (cut i).cutoff c aBulk R
      CBulk qBulk B hR.le ε sBulk κ twist (native i) hnscale le_rfl hbulkAt
  · intro z sites
    obtain ⟨hmark,hseries⟩ := (hmoving hβ θ).1 i z L (packing i) sites
    refine ⟨?_,?_⟩
    · intro ρ hρ
      refine (hmark ρ (show ρ ≤ RMov from hρ.trans hRm)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul hCm
        (add_le_add (hrate qMov ((min_le_right _ _).trans (min_le_left _ _))) le_rfl)
        (by positivity) (zero_le_one.trans (hCBulk.trans hCb))
    · intro J source hsource S
      exact hseries J source (fun e => (hsource e).trans_le hRm) S
  · intro T hT hsize m hmOpt
    let v : K₀ := ⟨commonNormalizedWeight i.val, hm i⟩
    have h := hWitness θ.val hθ v T hT ((le_max_right _ _).trans hsize) m hmOpt
    have hff : ff v = fast i := congrArg fast (hback i)
    simpa only [v,hn i,hff] using h
  · intro T hT hsize
    exact htogether.2 T hT ((le_max_left _ _).trans hsize)

end TiltedIsing.Impl.RG.Weak51
