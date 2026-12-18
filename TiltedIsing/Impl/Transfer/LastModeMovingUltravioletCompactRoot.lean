-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarCollision
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusExceptionalUniform
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
import Mathlib.Tactic

/-! # Compact-weight signed vacuum comparison at a physical root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology

/-- The full signed torus ultraviolet density at a physical root differs
from the full planar density by a sum of one winding bound, one collision
bound and two large-input bounds. Constants and patch choices precede
temperature, shape and twist (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_rootDifference_uniform_of_cutoffInterval
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weightOf : ι → K)
    (family : ι → DressedDispersionSourceFastFamily)
    (cutOf : ι → TorusFirstStepCutoff) (lo hi c : ℝ) (hlo : 0 < lo) (hc : 0 ≤ c)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ lo ≤ (cutOf w).cutoff.d.val ∧
      (cutOf w).cutoff.d.val ≤ hi)
    (p Mext bExt : ℝ) (hp : 0 < p) (hMext : 0 < Mext) (hbExt : 0 < bExt)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ bExt * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        Mext * r ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * Mext) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    {I : ι → Type*} {C₁ : FirstStepFamilyConstants}
    (data : (w : ι) → FirstStepFamilyData (I w) C₁)
    (hweight : ∀ w, (data w).weights = (weightOf w).val.toLiquidHoneycombWeights) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (B b a : ℝ), 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N₀ : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ A.tori), N₀ ≤ T.scale →
      ∀ w : ι,
      let cut := cutOf w
      let D := data w
      let M := matching D.weights
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : I w), (∀ u, D.covariance.kernel member u =
        dressedSourceFastSpatialMatrixElement S.family S.member u) →
      ∀ (x : HexCoord) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let input (r : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern r)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern r) *
          torusFirstTreesInputBaseScalar A β ξ hT D.weights y r *
          torusFirstTreesInputSourceFactor (fun _ => 0) r)
    let torus (i : I) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
        (fun j => input (i.2 j))) / ((i.1 + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells i).card : ℂ)
    ‖(∑' i : {i : I // q x ∈ witnessFirstStepVacuumCells i}, torus i.val) -
      ∑' i, lastMode_movingPlanarVacuumRootTerm Q L M D member x i‖ ≤
      B * Real.exp (-b * Real.rpow β (2 / 5)) * Real.exp (-a * Real.sqrt (T.scale : ℝ)) := by
  obtain ⟨Bt, bt, ηt, hBt, hbt, hηt, htorus⟩ :=
    lastMode_movingVacuumExceptional_uniform_of_cutoffInterval A hexistence hparity
      K weightOf family cutOf lo hi c hlo hc hcut p Mext bExt hp hMext hbExt hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  let Ccol := 3 * Real.exp rowRadius * rowMass
  have hCcol : 0 < Ccol := by dsimp only [Ccol]; positivity
  have hcolumns (w : ι) : LastModeMovingFastBounds (family w) rowRadius Ccol Cfast := by
    refine ⟨hrowRadius, hCcol, hCfast.le, ?_, ?_⟩
    · intro z wt n t S j f
      obtain ⟨hsum, hbound⟩ := hrow w z
      obtain ⟨hcol, hcost⟩ := firstStepFamilyBlackKernel_weightedL1_le S wt _ j
        rowRadius hrowRadius.le hsum
      exact ⟨hcol, hcost.trans (mul_le_mul_of_nonneg_left hbound (by positivity))⟩
    · intro z k hk
      exact hfast w z k (by simpa only [physicalMomentumFundamentalSquare, momentumSquare] using hk)
  obtain ⟨L, matching, Br, br, ar, hBr, hbr, har, hregular⟩ :=
    lastMode_movingVacuum_regularDensity_uniform_of_fastBounds A hexistence hparity
      p hp C₁ rowRadius Ccol Cfast hrowRadius hCcol hCfast.le
  obtain ⟨Bc, bc, ac, hBc, hbc, hac, hcollision⟩ :=
    lastMode_movingPlanarVacuum_collidingMass_uniform_of_pressureFloor A hexistence hparity p hp C₁
  obtain ⟨Bp, bp, ηp, hBp, hbp, hηp, hplanar⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor A hexistence hparity p hp C₁
  let k := min A.cstar (18 * A.shapeConstant)⁻¹
  have hk : 0 < k := lt_min A.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) A.shapeConstant_pos))
  let ar' := ar / Real.sqrt (6 * A.shapeConstant)
  have har' : 0 < ar' := div_pos har (Real.sqrt_pos.mpr (by positivity [A.shapeConstant_pos]))
  let a := min (min ar' (2 * ηt * k)) (min (2 * ηp * k) ac)
  let b := min (min br bt) (min bp bc)
  refine ⟨L, matching, Br + Bt + Bp + Bc, b, a, by positivity, lt_min (lt_min hbr hbt) (lt_min hbp hbc),
    lt_min (lt_min har' (by positivity)) (lt_min (by positivity) hac), ?_⟩
  filter_upwards [hregular, hcollision, htorus, hplanar, eventually_ge_atTop (0 : ℝ)] with β
    hregular hcollision htorus hplanar hβ₀
  intro hβ
  obtain ⟨N₀, htorus⟩ := htorus hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ Q T hT hN w cut D M y hy₀ hy₁ hy₂ S hF hbare member hkernel x d out q I input torus
  have hcutD : cut.cutoff.weights = D.weights := (hcut w).1.trans (hweight w).symm
  have hpD : p ≤ freeDimerPressure D.weights := by
    simpa only [D, hweight] using hpress (weightOf w) (weightOf w).property
  have htransport (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (h : F = family w) :
      ∃ z' : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar,
        sourceFastSetup F z = sourceFastSetup (family w) z' ∧
        dressedSourceFastSpatialMatrixElement F z = dressedSourceFastSpatialMatrixElement (family w) z' ∧
        witnessMovingPhysicalSiteCovariance T F z y = witnessMovingPhysicalSiteCovariance T (family w) z' y := by
    subst F
    exact ⟨z, rfl, rfl, rfl⟩
  obtain ⟨z, hzSetup, hzFast, hzCov⟩ := htransport S.family S.member hF
  have hzBare := hzSetup ▸ hbare
  have hzKernel (u : HexCoord) := (hkernel u).trans (congrFun hzFast u)
  let N : ℝ := T.scale
  let U := Real.rpow β (2 / 5)
  let pr := Br * Real.exp (-br * U) * Real.exp (-ar * Real.sqrt (N / (6 * A.shapeConstant)))
  let et := Bt * Real.exp (-bt * U) * Real.exp (-(2 * ηt * k * N))
  let ep := Real.exp (-ηp * (2 * k * N)) * (Bp * Real.exp (-bp * U))
  let ec := Bc * Real.exp (-bc * U) * Real.exp (-ac * Real.sqrt N)
  have hnt : (1 : ℝ) ≤ N := by
    change (1 : ℝ) ≤ (T.scale.val : ℝ)
    exact_mod_cast (show 1 ≤ T.scale.val from T.scale.property)
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hnt)
  have hu : 0 ≤ U := Real.rpow_nonneg hβ₀ _
  have hreg := hregular hβ ξ hξ Q (family w) (hcolumns w) D hpD hT cut hcutD
    y hy₀ hy₁ hy₂ z hzBare member hzKernel x out c
  have hs := (hplanar hβ ξ hξ Q D hpD member x L M).1
  refine (lastMode_movingVacuum_rootDifference_le_of_regular_and_tails hT S cut c out Q L M D member x
    k pr et ep ec (by positivity) (by positivity) (by positivity)
    (by simpa only [torus, input, hcutD, hzCov] using hreg.1) hs
    (by simpa only [torus, input, hcutD, hzCov, pr, k, N] using hreg.2) ?_ ?_ ?_).trans ?_
  · let J := {i : {i : I // q x ∈ witnessFirstStepVacuumCells i} // torusFirstStepImageTorusLarge T k i.val}
    let mass (i : I) := if torusFirstStepImageTorusLarge T k i ∧ q x ∈ witnessFirstStepVacuumCells i then
      ENNReal.ofReal ‖torus i‖ else 0
    have he (i : J) : ENNReal.ofReal ‖torus i.val.val‖ = mass i.val.val :=
      (ite_eq_left ⟨i.property, i.val.property⟩).symm
    rw [tsum_congr he]
    refine (ENNReal.tsum_comp_le_tsum_of_injective
      (Subtype.val_injective.comp Subtype.val_injective : Function.Injective (fun i : J => i.val.val)) mass).trans ?_
    have h := (htorus ξ hξ T hT hN w y hy₀ hy₁ hy₂ S hF hbare k out).2 (q x)
    simpa only [mass, torus, input, hcutD, hweight, D, et] using h
  · let J := {i : WitnessFirstStepEmbeddedVacuumTuple T x //
        ¬ ∀ j, (rgPlanarPatternSize (i.val.2 j).1 : ℝ) < k * N}
    let IP := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let size (i : IP) := ∑ v, (2 * (rgPlanarPatternSize (i.2 v).1 : ℝ))
    let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
    let mass (i : IP) := if 2 * k * N ≤ size i then ENNReal.ofReal ‖term i‖ else 0
    have he (i : J) : ENNReal.ofReal ‖term i.val.val‖ = mass i.val.val := by
      have hi := i.property
      push Not at hi
      obtain ⟨j, hj⟩ := hi
      apply (ite_eq_left ?_).symm
      exact (by linarith only [hj] : 2 * k * N ≤ 2 * (rgPlanarPatternSize (i.val.val.2 j).1 : ℝ)).trans
        (Finset.single_le_sum (f := fun v => (2 : ℝ) * (rgPlanarPatternSize (i.val.val.2 v).1 : ℝ))
          (fun _ _ => by positivity) (Finset.mem_univ j))
    rw [tsum_congr he]
    refine (ENNReal.tsum_comp_le_tsum_of_injective
      (Subtype.val_injective.comp Subtype.val_injective : Function.Injective (fun i : J => i.val.val)) mass).trans ?_
    have h := (hplanar hβ ξ hξ Q D hpD member x L M).2.2 (2 * k * N)
    simpa only [mass, size, term, ep] using h
  · have h := hcollision hβ ξ hξ Q S.family D hpD L M T hT cut hcutD y hy₀ hy₁ hy₂
      S.member member hkernel x
    simpa only [ec] using h
  have htemp {r : ℝ} (hr : b ≤ r) : Real.exp (-r * U) ≤ Real.exp (-b * U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) hu)
  have hdec {r : ℝ} (hr : a ≤ r) : Real.exp (-r * Real.sqrt N) ≤ Real.exp (-a * Real.sqrt N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Real.sqrt_nonneg N))
  have hlin {r : ℝ} (hr₀ : 0 ≤ r) (hr : a ≤ r) :
      Real.exp (-(r * N)) ≤ Real.exp (-a * Real.sqrt N) := by
    rw [← neg_mul]
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr hr₀))).trans (hdec hr)
  have hregDec : Real.exp (-ar * Real.sqrt (N / (6 * A.shapeConstant))) ≤ Real.exp (-a * Real.sqrt N) := by
    rw [Real.sqrt_div (by positivity : 0 ≤ N),
      show -ar * (√N / √(6 * A.shapeConstant)) = -ar' * √N by dsimp only [ar']; ring]
    exact hdec ((min_le_left _ _).trans (min_le_left _ _))
  have hprod {B r t : ℝ} (hB : 0 ≤ B) (hr : b ≤ r)
      (ht : Real.exp t ≤ Real.exp (-a * Real.sqrt N)) :
      B * Real.exp (-r * U) * Real.exp t ≤ B * Real.exp (-b * U) * Real.exp (-a * Real.sqrt N) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (htemp hr) hB) ht (by positivity) (by positivity)
  calc
    _ ≤ Br * Real.exp (-b * U) * Real.exp (-a * Real.sqrt N) +
        Bt * Real.exp (-b * U) * Real.exp (-a * Real.sqrt N) +
        Bp * Real.exp (-b * U) * Real.exp (-a * Real.sqrt N) +
        Bc * Real.exp (-b * U) * Real.exp (-a * Real.sqrt N) := by
      apply add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · exact hprod hBr.le ((min_le_left _ _).trans (min_le_left _ _)) hregDec
      · exact hprod hBt.le ((min_le_left _ _).trans (min_le_right _ _))
          (hlin (by positivity) ((min_le_left _ _).trans (min_le_right _ _)))
      · rw [show ep = Bp * Real.exp (-bp * U) * Real.exp (-(2 * ηp * k * N)) by
          dsimp only [ep]; rw [show -ηp * (2 * k * N) = -(2 * ηp * k * N) by ring, mul_comm]]
        exact hprod hBp.le ((min_le_right _ _).trans (min_le_left _ _))
          (hlin (by positivity) ((min_le_right _ _).trans (min_le_left _ _)))
      · exact hprod hBc.le ((min_le_right _ _).trans (min_le_right _ _))
          (hdec ((min_le_right _ _).trans (min_le_right _ _)))
    _ = _ := by dsimp only [U, N]; ring

/-- The common-radius case of the comparison over a cutoff interval. -/
theorem lastMode_movingVacuum_rootDifference_uniform_of_compactCharts
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (radius c : ℝ) (hd : 0 < radius) (hc : 0 ≤ c)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = radius)
    (p Mext bExt : ℝ) (hp : 0 < p) (hMext : 0 < Mext) (hbExt : 0 < bExt)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ bExt * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        Mext * r ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * Mext) * Real.sqrt radius ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    {ι : K → Type*} {C₁ : FirstStepFamilyConstants}
    (data : (w : K) → FirstStepFamilyData (ι w) C₁)
    (hweight : ∀ w, (data w).weights = w.val.toLiquidHoneycombWeights) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (B b a : ℝ), 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N₀ : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ A.tori), N₀ ≤ T.scale →
      ∀ w : K,
      let cut := cutOf w
      let D := data w
      let M := matching D.weights
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι w), (∀ u, D.covariance.kernel member u =
        dressedSourceFastSpatialMatrixElement S.family S.member u) →
      ∀ (x : HexCoord) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let input (r : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern r)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern r) *
          torusFirstTreesInputBaseScalar A β ξ hT D.weights y r *
          torusFirstTreesInputSourceFactor (fun _ => 0) r)
    let torus (i : I) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
        (fun j => input (i.2 j))) / ((i.1 + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells i).card : ℂ)
    ‖(∑' i : {i : I // q x ∈ witnessFirstStepVacuumCells i}, torus i.val) -
      ∑' i, lastMode_movingPlanarVacuumRootTerm Q L M D member x i‖ ≤
      B * Real.exp (-b * Real.rpow β (2 / 5)) * Real.exp (-a * Real.sqrt (T.scale : ℝ)) := by
  exact lastMode_movingVacuum_rootDifference_uniform_of_cutoffInterval A hexistence hparity
    K id family cutOf radius radius c hd hc (fun w => ⟨(hcut w).1, (hcut w).2.1,
      (hcut w).2.2.ge, (hcut w).2.2.le⟩)
    p Mext bExt hp hMext hbExt hpress hexterior hmargin
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow data hweight

end TiltedIsing.Impl.Transfer
