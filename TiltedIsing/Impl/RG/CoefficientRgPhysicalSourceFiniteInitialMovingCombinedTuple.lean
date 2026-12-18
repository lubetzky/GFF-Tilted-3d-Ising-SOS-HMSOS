-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSplitTuple
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleActivity
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingMark
import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign

/-! # The actual split interaction and free sources on moving tuples -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal

/-- The original signed moving finite coefficient is majorized by the
ordinary thin, selected fat, and single-edge free-source activities.
The support tree and its two root bounds keep the full input footprint. -/
theorem torusFirstTrees_movingCombinedSiteTuple_le_of_class
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {E : Finset (RGTorusEdgeOrbit T)}
    {r d : ℕ} (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ D.parameterRange) (hT : T ∈ D.tori) (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (u rB rW s ε : ℝ) (hu : 0 < u) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hq : 2*s + ε ≤ C.externalExponent)
    (source : RGTorusEdgeOrbit T → ℂ)
    (input : Fin (r+1) → TorusFirstTreesInput T E)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ torusFirstTreesInputSupport (input i))
    (hdet : ∀ P, ((fatChart P).patchMatrix K.weights y).det ≠ 0) :
    let w := K.weights
    let Γ := rgPeriodLattice T.basis
    let pat i := torusFirstTreesInputPattern (input i)
    let support := torusFirstTreesInputSupport (T := T) (F := E)
    let q := 2*s + ε
    let mf := movingFastCovarianceSymbol (sourceFastSetup F p)
    let ms := K.externalMultiplier p
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstTreesMovingPhysicalFastRow T y mf) x z
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance T y mf)
        (fun i => torusFirstTreesMovingSiteInput w y ms rB rW out (pat i)
          ((torusFirstTreesPatchInputSign (pat i) * torusFirstTreesMovingInputActivity D β ξ hT (input i)) *
            torusFirstTreesInputSourceFactor source (input i))))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let interaction (P : RGTorusPattern T) :=
      let geom := 2*s*(3*(rgTorusPatternSupport P).card)
      torusFirstTreesMovingSupportActivity (TorusFirstTreesInputChart.ordinary P).selected C u rB rW q geom
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P source) 1 +
      torusFirstTreesMovingSupportActivity (fatChart P).selected C u rB rW q geom
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P source)
        ((fatChart P).patchMatrix w y).det
    let L := max 1 (max
      (rW * (Real.exp q * C.externalMass) + max 1 (Real.sqrt (1 + u ^ 2)))
      (rB * (Real.exp q * C.externalMass) + max 1 (C.rowMass / u)))
    let free := ENNReal.ofReal (L ^ 2 * Real.exp (12*s))
    let bound := firstTreePatternTupleWeight support (torusFirstTreesCombinedActivity w y source interaction free) k input
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ i, ∑ x ∈ support (input i),
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro w Γ pat support q mf ms k wt interaction L free bound
  let ordinary (P : RGTorusPattern T) := TorusFirstTreesInputChart.ordinary P
  let chart (b : Bool) (x : TorusFirstTreesInput T E) : TorusFirstTreesInputChart (torusFirstTreesInputPattern x) :=
    match x with
    | .inl P => if b then ordinary P else fatChart P
    | .inr e => ordinary (torusFirstTreesFreeSourcePattern e.val)
  let part (b : Bool) (x : TorusFirstTreesInput T E) : ℂ :=
    match x with
    | .inl P => if b then (split.torusThinPart T hT P : ℝ) else (split.torusFatPart T hT P : ℝ)
    | .inr _ => if b then 1 else 0
  let coef (b : Bool) x :=
    (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern x) * part b x) *
      torusFirstTreesInputSourceFactor source x
  have hscalar x : coef true x + coef false x =
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern x) *
        torusFirstTreesMovingInputActivity D β ξ hT x) * torusFirstTreesInputSourceFactor source x := by
    unfold coef
    rw [← add_mul, ← mul_add]
    congr 2
    cases x with
    | inl P =>
      simp only [part, torusFirstTreesMovingInputActivity, ite_true, Bool.false_eq_true, ite_false]
      rw [split.torus_fat_part_definition T hT P, split.torus_thin_part_definition T hT P]
      simp [rgSplitFatCoefficient]
    | inr e => simp [part, torusFirstTreesMovingInputActivity]
  have hsub i : rgTorusPatternSupport (pat i) = support (input i) := torusFirstTrees_inputPattern_support _
  have hmatrix (b : Bool) (x : TorusFirstTreesInput T E) : ((chart b x).patchMatrix w y).det ≠ 0 := by
    have ho (P : RGTorusPattern T) : ((ordinary P).patchMatrix w y).det ≠ 0 := by
      rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
    cases b <;> cases x with
    | inl P => first | exact hdet P | exact ho P
    | inr e => exact ho (torusFirstTreesFreeSourcePattern e.val)
  have h := torusFirstTrees_movingSiteTuple_split_le_of_class T pat (fun b i => chart b (input i))
    (fun b i => coef b (input i)) y hy₀ hy₁ hy₂ F K p hfast hmu hsmall hprofile
    u rB rW s ε hu hrB hrW hs hε hq out marks
    (fun x hx => by
      obtain ⟨i, hi⟩ := hmarks x hx
      exact ⟨i, (hsub i).symm ▸ hi⟩)
    (fun b i _ => hmatrix b (input i))
  dsimp only at h
  simp_rw [hscalar, hsub] at h
  let activity (b : Bool) (x : TorusFirstTreesInput T E) :=
    let ch := chart b x
    let P := torusFirstTreesInputPattern x
    torusFirstTreesMovingSupportActivity ch.selected C u rB rW q (2*s*(3*(support x).card))
      (coef b x * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod) (ch.patchMatrix w y).det
  have hsign (P : RGTorusPattern T) (x det : ℂ) {n t : ℕ}
      (S : SelectedPatchSupport n t) (g : ℝ) :
      torusFirstTreesMovingSupportActivity S C u rB rW q g (torusFirstTreesPatchInputSign P * x) det =
      torusFirstTreesMovingSupportActivity S C u rB rW q g x det := by
    simp only [torusFirstTreesMovingSupportActivity, mul_div_assoc, norm_mul,
      torusFirstTreesPatchInputSign, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hlocal (x : TorusFirstTreesInput T E) : activity true x + activity false x ≤
      torusFirstTreesCombinedActivity w y source interaction free x := by
    cases x with
    | inl P =>
      have hz (b : Bool) : coef b (.inl P) * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod =
          torusFirstTreesPatchInputSign P *
            (part b (.inl P) * (∏ e ∈ P.val, rgBerezinEdgeCoefficient T w y e) *
              rgTorusPatternSourceMultiplier P source) := by
        rw [Finset.prod_map_toList]
        simp only [coef, torusFirstTreesInputPattern, torusFirstTreesInputSourceFactor]
        ring
      have ht : chart true (.inl P) = ordinary P := ite_eq_left rfl
      have hf : chart false (.inl P) = fatChart P := ite_eq_right (by decide : false ≠ true)
      dsimp only [activity, torusFirstTreesInputPattern]
      rw [ht, hf, hz true, hz false, hsign, hsign, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      simp only [part, ordinary, support, interaction, torusFirstTreesCombinedActivity,
        torusFirstTreesInputSupport, rgTorusLabelledThinCoefficient, rgTorusLabelledFatCoefficient,
        ite_true, Bool.false_eq_true, ite_false, le_refl]
    | inr e =>
      let P := torusFirstTreesFreeSourcePattern e.val
      let z := rgBerezinEdgeCoefficient T w y e.val * (Complex.exp (source e.val) - 1)
      have hz : coef true (.inr e) * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod =
          torusFirstTreesPatchInputSign P * z := by
        have hpval : P.val = {e.val} := rfl
        rw [Finset.prod_map_toList, hpval, Finset.prod_singleton]
        change torusFirstTreesPatchInputSign P * 1 * (Complex.exp (source e.val) - 1) *
          rgBerezinEdgeCoefficient T w y e.val = torusFirstTreesPatchInputSign P * z
        dsimp only [z]
        ring
      have hz₀ : coef false (.inr e) = 0 := by simp [coef, part]
      have hcard : (support (.inr e)).card = 2 := by
        change (rgTorusEdgeOrbitSupport e.val).card = 2
        rw [← torusFirstTrees_freeSourcePattern_support, rgTorusPatternSupport_card,
          torusFirstTrees_freeSourcePattern_size]
      have hn : (ordinary P).n = 1 := (ordinary P).size_eq.trans (torusFirstTrees_freeSourcePattern_size e.val)
      unfold activity
      change torusFirstTreesMovingSupportActivity (ordinary P).selected C u rB rW q _
          (coef true (.inr e) * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod)
          ((ordinary P).patchMatrix w y).det +
        torusFirstTreesMovingSupportActivity (ordinary P).selected C u rB rW q _
          (coef false (.inr e) * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod)
          ((ordinary P).patchMatrix w y).det ≤ _
      rw [hz, hsign, hz₀, zero_mul, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one, hcard]
      have hzero g : torusFirstTreesMovingSupportActivity (ordinary P).selected C u rB rW q g 0 1 = 0 := by
        simp only [torusFirstTreesMovingSupportActivity, zero_div, norm_zero, zero_mul, ENNReal.ofReal_zero]
      rw [hzero, add_zero]
      have ho := torusFirstTrees_movingSupportActivity_le_of_ordinary (ordinary P).selected (fun _ => rfl)
        C u rB rW q (2*s*(3*(2 : ℕ))) z
      dsimp only at ho
      refine ho.trans (le_of_eq ?_)
      rw [hn]
      change ENNReal.ofReal (‖z‖ * L ^ (2*1) * Real.exp (2*s*(3*(2 : ℝ)))) =
        ENNReal.ofReal (L ^ 2 * Real.exp (12*s)) * ENNReal.ofReal ‖z‖
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show 2*s*(3*(2 : ℝ)) = 12*s by ring, mul_one]
      ac_rfl
  have hb : firstTreePatternTupleWeight (support ∘ input)
      (fun i => activity true (input i) + activity false (input i)) k id ≤ bound := by
    unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm bound
    apply Finset.sum_le_sum
    intro _ _
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun i _ => hlocal (input i))) bot_le
  exact ⟨h.1.trans hb, fun root => (h.2 root).trans (mul_le_mul_of_nonneg_right hb bot_le)⟩

end TiltedIsing.Impl.RG
