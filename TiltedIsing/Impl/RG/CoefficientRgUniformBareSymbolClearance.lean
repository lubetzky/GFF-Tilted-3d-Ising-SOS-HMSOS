-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMoving
import Mathlib.Tactic

/-! # The bare symbol away from the two moving-class roots -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- At a fixed distance from the bare roots there is a positive lower
bound on the actual Kasteleyn symbol, uniform over a compact liquid weight
set (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; §5.5.2 [`sec:finite-volume-sources`]).
Only the compact coordinate image of the normalized weights is used. -/
theorem coefficientRgKasteleynSymbol_boundedBelow_uniform
    (W : CoefficientRgCompactLiquidWeightSet) {r : ℝ} (hr : 0 < r) :
    ∃ m > 0, ∀ w ∈ W.weights, ∀ k ∈ momentumSquare,
      r ≤ momentumNorm (k - liquidRootPlus w) →
      r ≤ momentumNorm (k - liquidRootMinus w) →
      m ≤ ‖kasteleynSymbol w k‖ := by
  let U := coefficientRgLiquidWeightCoordinates '' W.weights
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp W.coordinates_compact
  let p : U → ℝ × ℝ := fun u =>
    (kasteleynCoordinateAngle₁ u, -kasteleynCoordinateAngle₂ u)
  let q : U → ℝ × ℝ := fun u =>
    (-kasteleynCoordinateAngle₁ u, kasteleynCoordinateAngle₂ u)
  have hp : Continuous p :=
    (kasteleynCoordinateAngle₁_continuousOn W).domRestrict.prodMk
      (kasteleynCoordinateAngle₂_continuousOn W).domRestrict.neg
  have hq : Continuous q :=
    (kasteleynCoordinateAngle₁_continuousOn W).domRestrict.neg.prodMk
      (kasteleynCoordinateAngle₂_continuousOn W).domRestrict
  have hpw (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
      p ⟨coefficientRgLiquidWeightCoordinates w, ⟨w, hw, rfl⟩⟩ = liquidRootPlus w := by
    simp [p, liquidRootPlus, kasteleynCoordinateAngle₁_coordinates,
      kasteleynCoordinateAngle₂_coordinates]
  have hqw (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
      q ⟨coefficientRgLiquidWeightCoordinates w, ⟨w, hw, rfl⟩⟩ = liquidRootMinus w := by
    simp [q, liquidRootMinus, kasteleynCoordinateAngle₁_coordinates,
      kasteleynCoordinateAngle₂_coordinates]
  let A : Set (U × (ℝ × ℝ)) := (Set.univ ×ˢ momentumSquare) ∩
    {z | r ≤ momentumNorm (z.2 - p z.1)} ∩ {z | r ≤ momentumNorm (z.2 - q z.1)}
  have hsq : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hp' : Continuous (fun z : U × (ℝ × ℝ) => momentumNorm (z.2 - p z.1)) := by
    fun_prop [momentumNorm]
  have hq' : Continuous (fun z : U × (ℝ × ℝ) => momentumNorm (z.2 - q z.1)) := by
    fun_prop [momentumNorm]
  have hA : IsCompact A :=
    ((isCompact_univ.prod hsq).inter_right (isClosed_Ici.preimage hp')).inter_right
      (isClosed_Ici.preimage hq')
  let f : U × (ℝ × ℝ) → ℝ := fun z =>
    ‖((z.1.val 0 : ℝ) : ℂ) + (z.1.val 1 : ℂ) * Complex.exp (Complex.I * (z.2.1 : ℂ)) +
        (z.1.val 2 : ℂ) * Complex.exp (Complex.I * (z.2.2 : ℂ))‖
  have hf : Continuous f := by
    have hcoord (i : Fin 3) : Continuous (fun z : U × (ℝ × ℝ) => (z.1.val i : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst))
    have h₀ := hcoord 0
    have h₁ := hcoord 1
    have h₂ := hcoord 2
    dsimp only [f]
    fun_prop
  have hfw (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) (k : ℝ × ℝ) :
      f (⟨coefficientRgLiquidWeightCoordinates w, ⟨w, hw, rfl⟩⟩, k) =
        ‖kasteleynSymbol w k‖ := by
    simp [f, coefficientRgLiquidWeightCoordinates, kasteleynSymbol]
  have hpos : ∀ z ∈ A, 0 < f z := by
    rintro ⟨⟨v, hv⟩, k⟩ ⟨⟨⟨-, hk⟩, hplus⟩, hminus⟩
    obtain ⟨w, hw, rfl⟩ := hv
    change r ≤ momentumNorm (k - p ⟨coefficientRgLiquidWeightCoordinates w, _⟩) at hplus
    change r ≤ momentumNorm (k - q ⟨coefficientRgLiquidWeightCoordinates w, _⟩) at hminus
    rw [hpw w hw] at hplus
    rw [hqw w hw] at hminus
    rw [hfw w hw]
    apply norm_pos_iff.mpr
    intro hz
    rcases (kasteleynSymbol_zero_iff_liquidRoots w k hk).mp hz with hz | hz
    · have : r ≤ 0 := by simpa [hz, momentumNorm] using hplus
      exact hr.not_ge this
    · have : r ≤ 0 := by simpa [hz, momentumNorm] using hminus
      exact hr.not_ge this
  obtain ⟨m, hm, hbound⟩ := hA.exists_forall_le' hf.continuousOn hpos
  refine ⟨m, hm, fun w hw k hk hplus hminus => ?_⟩
  rw [← hfw w hw k]
  refine hbound _ ⟨⟨⟨Set.mem_univ _, hk⟩, ?_⟩, ?_⟩
  · change r ≤ momentumNorm (k - p ⟨coefficientRgLiquidWeightCoordinates w, _⟩)
    rwa [hpw w hw]
  · change r ≤ momentumNorm (k - q ⟨coefficientRgLiquidWeightCoordinates w, _⟩)
    rwa [hqw w hw]

/-- The geometry needed for a single cutoff plateau about both bare zeros.
The symbol and zeros are those of the same compact set of physical
weights (Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
structure CoefficientRgFastPlateauUniformInputs {ι : Type*}
    (W : CoefficientRgCompactLiquidWeightSet) (w : ι → LiquidHoneycombWeights)
    (F : ι → DressedDispersionSourceFastFamily) (r : ℝ) : Prop where
  radius_pos : 0 < r
  weight_mem : ∀ i, w i ∈ W.weights
  symbol : ∀ i y k, (sourceFastSetup (F i) y).mu k = kasteleynSymbol (w i) k
  plus : ∀ i, Complex.equivRealProd ((F i).source.chart.p 0) = liquidRootPlus (w i)
  minus : ∀ i, Complex.equivRealProd ((F i).source.chart.p 1) = liquidRootMinus (w i)
  radius : ∀ i, r ≤ min
    ((F i).s₀.val / (16 * (dressedSourceChartControl (F i).source).matrixBound))
    ((dressedSourceChartControl (F i).source).fixedChartRadius / 2)

/-- A common plateau radius and the compact bare-symbol lower bound
give one supremum budget for the unnormalized fast multiplier.
The bound is uniform in the moving and weight parameters. -/
theorem coefficientRgMovingFastCovariance_uniformBound_of_plateauInputs
    {ι : Type*} {W : CoefficientRgCompactLiquidWeightSet} {w : ι → LiquidHoneycombWeights}
    {F : ι → DressedDispersionSourceFastFamily} {r : ℝ}
    (h : CoefficientRgFastPlateauUniformInputs W w F r) :
    ∃ B > 0, ∀ i y k, k ∈ momentumSquare →
      ‖movingFastCovarianceSymbol (sourceFastSetup (F i) y) k‖ ≤ B := by
  obtain ⟨m, hm, hmin⟩ := coefficientRgKasteleynSymbol_boundedBelow_uniform W h.radius_pos
  refine ⟨1 / m, by positivity, ?_⟩
  intro i y k hk
  let P := sourceFastSetup (F i) y
  have hcut_imp (hc : physicalDispersionCutoff P k = 1) :
      movingFastCovarianceSymbol P k = 0 := by
    by_cases hz : P.mu k = 0
    · simp [movingFastCovarianceSymbol, hz]
    · rw [movingFastCovariance_sourceFormula P k hz, hc]
      simp
  have hzero (hc : physicalDispersionCutoff P k = 1) :
      ‖movingFastCovarianceSymbol P k‖ ≤ 1 / m := by
    rw [hcut_imp hc, norm_zero]
    positivity
  by_cases hp : momentumNorm (k - liquidRootPlus (w i)) < r
  · apply hzero
    have hv : momentumNorm (k - liquidRootPlus (w i)) <
        min ((F i).s₀.val / (16 * (dressedSourceChartControl (F i).source).matrixBound))
          ((dressedSourceChartControl (F i).source).fixedChartRadius / 2) :=
      hp.trans_le (h.radius i)
    have hχ := (F i).physicalCutoff_eq_one_near_barePlus y (k - liquidRootPlus (w i)) hv
    rw [h.plus i, show liquidRootPlus (w i) + (k - liquidRootPlus (w i)) = k by abel] at hχ
    exact hχ
  by_cases hq : momentumNorm (k - liquidRootMinus (w i)) < r
  · apply hzero
    have hv : momentumNorm (k - liquidRootMinus (w i)) <
        min ((F i).s₀.val / (16 * (dressedSourceChartControl (F i).source).matrixBound))
          ((dressedSourceChartControl (F i).source).fixedChartRadius / 2) :=
      hq.trans_le (h.radius i)
    have hχ := (F i).physicalCutoff_eq_one_near_bareMinus y (k - liquidRootMinus (w i)) hv
    rw [h.minus i, show liquidRootMinus (w i) + (k - liquidRootMinus (w i)) = k by abel] at hχ
    exact hχ
  have hμ : m ≤ ‖P.mu k‖ := by
    change m ≤ ‖(sourceFastSetup (F i) y).mu k‖
    rw [h.symbol]
    exact hmin _ (h.weight_mem i) k hk (le_of_not_gt hp) (le_of_not_gt hq)
  have hμpos := hm.trans_le hμ
  rw [movingFastCovariance_sourceFormula P k (norm_pos_iff.mp hμpos), norm_div]
  exact (div_le_div_of_nonneg_right (firstStepFamilyMoving_interiorBound (F i) y k)
    hμpos.le).trans (one_div_le_one_div_of_le hm hμ)

/-- The selected physical moving charts have one supremum bound at each
common positive cutoff scale. The scale threshold and chart witness
constants precede the weight (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgKasteleynMovingFastCovariance_uniformBound
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ B > 0, ∀ w ∈ W.weights,
        ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
        ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
        ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
          ∀ y k, k ∈ momentumSquare →
            ‖movingFastCovarianceSymbol
              (sourceFastSetup (kasteleynMovingFastFamilyOf w Wt s b hb hs hbsmall) y) k‖ ≤ B := by
  classical
  rcases W.weights.eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · exact ⟨1, one_pos, fun _ _ _ _ _ => ⟨1, one_pos, by simp [hempty]⟩⟩
  obtain ⟨d, δ, A, ρ, _, hδ, _, _, hW⟩ :=
    kasteleynDressedSourceWitness_uniform_with_fixedChartRadius W
  choose Wt hscale hmat hbranch hpoint hpointScale hsep hamp hgev hchart using
    fun (w : W.weights) => hW w w.property
  let i₀ : W.weights := ⟨w₀, hw₀⟩
  let S (w : W.weights) := kasteleynDressedDispersionSourceWith w (Wt w)
  let ε := dressedSourceFastScale (S i₀)
  have hε : 0 < ε := (dressedSourceFastScale_spec (S i₀)).1
  have hscaleEq (i : W.weights) : dressedSourceFastScale (S i) = ε :=
    (dressedSourceScales_congr (B₁ := S i) (B₂ := S i₀)
      ((hscale i).trans (hscale i₀).symm) ((hmat i).trans (hmat i₀).symm)
      ((hbranch i).trans (hbranch i₀).symm) ((hpoint i).trans (hpoint i₀).symm)
      ((hpointScale i).trans (hpointScale i₀).symm) ((hsep i).trans (hsep i₀).symm)
      ((hamp i).trans (hamp i₀).symm) ((hgev i).trans (hgev i₀).symm)).1
  refine ⟨ε, hε, fun s hs b hb hbε => ?_⟩
  have hs' (i : W.weights) : s.val ≤ dressedSourceFastScale (S i) := (hscaleEq i).symm ▸ hs
  have hb' (i : W.weights) : b ≤ dressedSourceFastScale (S i) := (hscaleEq i).symm ▸ hbε
  let Fast (i : W.weights) := kasteleynMovingFastFamilyOf i (Wt i) s b hb (hs' i) (hb' i)
  let r := min (s.val / (16 * (Wt i₀).chart.matrixBound)) (δ / 8)
  have hr : 0 < r := lt_min
    (div_pos s.property (mul_pos (by norm_num) (Wt i₀).chart.matrixBound_pos))
    (by positivity)
  have h : CoefficientRgFastPlateauUniformInputs W Subtype.val Fast r := by
    refine ⟨hr, Subtype.property, ?_, ?_, ?_, ?_⟩
    · intro i y k
      exact congrFun (kasteleynMovingFastFamilyOf_mu i (Wt i) s b hb (hs' i) (hb' i) y) k
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint i 0) = liquidRootPlus i
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint i 1) = liquidRootMinus i
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change r ≤ min (s.val / (16 * (Wt i).chart.matrixBound)) ((Wt i).chart.fixedChartRadius / 2)
      rw [hmat i, ← hmat i₀, hchart i]
      refine le_min (min_le_left _ _) ?_
      exact (min_le_right _ _).trans_eq (by ring)
  obtain ⟨B, hB, hbound⟩ := coefficientRgMovingFastCovariance_uniformBound_of_plateauInputs h
  refine ⟨B, hB, fun w hw => ?_⟩
  let i : W.weights := ⟨w, hw⟩
  exact ⟨Wt i, hs' i, hb' i, hbound i⟩

/-- The actual moving covariance classes can share one Gram mass at
fixed cutoff scales on a compact liquid weight set (the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). Each multiplier and cutoff is pinned to its
corresponding physical moving chart. -/
theorem coefficientRgKasteleynMoving_covariance_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ C : FirstStepFamilyGramConstants, ∀ w ∈ W.weights,
        ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
        ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
        ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
        ∃ D : FirstStepFamilyCovariance (DressedSourceParameter s.val b) C,
          let F := kasteleynMovingFastFamilyOf w Wt s b hb hs hbs
          D.symbol = kasteleynSymbol w ∧
          D.multiplier = (fun y => movingFastCovarianceSymbol (sourceFastSetup F y)) ∧
          D.cutoff = (fun y k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)) := by
  obtain ⟨ε, hε, hfast⟩ := coefficientRgKasteleynMovingFastCovariance_uniformBound W
  refine ⟨ε, hε, fun s hs b hb hbs => ?_⟩
  obtain ⟨B, hB, hbound⟩ := hfast s hs b hb hbs
  refine ⟨⟨B + 1, by positivity⟩, fun w hw => ?_⟩
  obtain ⟨Wt, hs', hbs', hnorm⟩ := hbound w hw
  let F := kasteleynMovingFastFamilyOf w Wt s b hb hs' hbs'
  obtain ⟨D, hsymbol, hmult, hcut⟩ := firstStepFamilyMoving_covariance_of_supBound F hB.le
    (fun y k hk => hnorm y k (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk))
  refine ⟨Wt, hs', hbs', D, hsymbol.trans ?_, hmult, hcut⟩
  funext k
  exact kasteleynBareDispersion_plane w k

end TiltedIsing.Impl.RG
