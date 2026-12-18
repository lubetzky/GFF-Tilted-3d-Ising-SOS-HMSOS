-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeTuple
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingCombinedTuple
import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign

/-! # Thin, fat and free-source tuples for the native vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Grassmann
open scoped ENNReal

/-- The same signed tuple splits into the ordinary and selected patch
charts for the absorbed covariance. -/
theorem physicalTorusUVNativeTuple_split_le_of_chartBounds
    {r d : ℕ} (T : RGTorusShape) (P : Fin (r+1) → RGTorusPattern T)
    (ch : Bool → ∀ v, TorusFirstTreesInputChart (P v))
    (coef : Bool → Fin (r+1) → ℂ)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F p O)
    (I E₀ : ℝ) (hI : 0 < I) (hE₀ : 0 ≤ E₀)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E₀)
    (hcapD : E₀ * (2*I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) (M : ℝ) (hM : 0 < M)
    (hm : ∀ k, ‖physicalTorusUVNativeFastSymbol (sourceFastSetup F p) O j k‖ ≤ M)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (u rB rW s ε : ℝ) (hu : 0 < u) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hq : 2*s + ε ≤ C.externalExponent)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (hdet : ∀ b v, coef b v ≠ 0 → ((ch b v).patchMatrix K.weights y).det ≠ 0) :
    let Γ := rgPeriodLattice T.basis
    let support v := rgTorusPatternSupport (P v)
    let q := 2*s + ε
    let mf := physicalTorusUVNativeFastSymbol (sourceFastSetup F p) O j
    let C' := { C with rowMass := M, rowMass_pos := hM }
    let ms := K.externalMultiplier p
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstTreesMovingPhysicalFastRow T y mf) x z
    let input v := torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) (coef true v + coef false v)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance T y mf) input)‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let place b v := torusFirstTreesMovingSupportActivity (ch b v).selected C' u rB rW q
      (2*s*(3*(support v).card))
      (coef b v * ((P v).val.toList.map (rgBerezinEdgeCoefficient T K.weights y)).prod)
      ((ch b v).patchMatrix K.weights y).det
    let bound := firstTreePatternTupleWeight support (fun v => place true v + place false v) k id
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro Γ support q mf C' ms k input wt place bound
  let select (E : Finset (Fin (r+1))) v : Bool := decide (v ∈ E)
  let subInput E v := torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) (coef (select E v) v)
  let spatialWeight (U : Finset (Fin (2*d))) :=
    Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
  let subWt E U := ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (torusFirstTreesMovingSiteCovariance T y mf) (subInput E))‖ * spatialWeight U
  let subBound E := firstTreePatternTupleWeight support (fun v => place (select E v) v) k id
  have hweight v (z : ℂ) : torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) z =
      z • torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) 1 := by
    simp only [torusFirstTrees_movingSiteInput_eq_weightedWord, one_mul, smul_smul]
  have hwt (U : Finset (Fin (2*d))) : wt U ≤ ∑ E, subWt E U := by
    let X v := torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) 1
    have H := torusFirstTrees_cumulantCoord_norm_le_split
      (torusFirstTreesMovingSiteCovariance T y mf) X (coef true) (coef false) U
    simp only [subWt, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    convert H using 1
    · have he : input = fun v => (coef true v + coef false v) • X v := by
        funext v
        exact hweight v _
      rw [he]
    · apply Finset.sum_congr rfl
      intro E _
      have he : subInput E = fun v => (E.piecewise (coef true) (coef false) v) • X v := by
        funext v
        change torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) (coef (select E v) v) =
          (E.piecewise (coef true) (coef false) v) • X v
        rw [hweight v (coef (select E v) v)]
        unfold select Finset.piecewise
        by_cases hv : v ∈ E <;> simp [hv, X]
      rw [he]
  have hB : (∑ E, subBound E) = bound := by
    let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge k (support (firstTreeLabelledParent F j)) (support j.succ)
    have hshape (f : Fin (r+1) → ℝ≥0∞) : firstTreePatternTupleWeight support f k id =
        (∏ v, f v) * trees := by
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
      rw [Finset.mul_sum]
      rfl
    simp only [bound, subBound, hshape, ← Finset.sum_mul]
    congr 1
    rw [Fintype.prod_add]
    apply Finset.sum_congr rfl
    intro E _
    have he (v : Fin (r+1)) : place (select E v) v = E.piecewise (place true) (place false) v := by
      unfold select Finset.piecewise
      by_cases hv : v ∈ E <;> simp [hv]
    simp_rw [he]
    rw [Finset.prod_piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  have hmajor (E : Finset (Fin (r+1))) :=
    physicalTorusUVNativeSiteTuple_le_of_chartBounds T
      (fun v => (ch (select E v) v).a) (fun v => (ch (select E v) v).b) P
      (fun v => (ch (select E v) v).selected) (fun v => (ch (select E v) v).size_eq)
      (fun v => (ch (select E v) v).black_range) (fun v => (ch (select E v) v).white_range)
      y hy₀ hy₁ hy₂ F K p hfast hmu O hO I E₀ hI hE₀ hmap hderiv hcapD hcapJ j M hM hm
      hsmall hprofile u rB rW s ε hu hrB hrW hs hε hq
      out marks hmarks (fun v => coef (select E v) v) (fun v => hdet (select E v) v)
  have hsum (F : Finset (Fin (2*d)) → Prop) [DecidablePred F] :
      (∑ U, ENNReal.ofReal (if F U then wt U else 0)) ≤ ∑ E, ∑ U,
        ENNReal.ofReal (if F U then subWt E U else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro U _
    by_cases hF : F U
    · simp only [hF, ite_true]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun E _ => by dsimp [subWt]; positivity)]
      exact ENNReal.ofReal_le_ofReal (hwt U)
    · simp [hF]
  constructor
  · have h := hsum (fun _ => True)
    simp only [ite_true] at h
    exact h.trans ((Finset.sum_le_sum fun E _ => (hmajor E).1).trans_eq hB)
  · intro root
    apply (hsum (fun U => root ∈ U)).trans
    let L := ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
      Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1))
    apply le_trans (Finset.sum_le_sum (fun E _ => (hmajor E).2 root) :
      _ ≤ ∑ E, subBound E * L)
    rw [← Finset.sum_mul, hB]

/-- Thin and fat coefficients are reassembled before the connected sum.
Free-edge labels carry their own source factors on the same finite
patched Gaussian. -/
theorem physicalTorusUVNativeCombinedTuple_le_of_chartBounds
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
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F p O)
    (I E₀ : ℝ) (hI : 0 < I) (hE₀ : 0 ≤ E₀)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E₀)
    (hcapD : E₀ * (2*I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) (M : ℝ) (hM : 0 < M)
    (hm : ∀ k, ‖physicalTorusUVNativeFastSymbol (sourceFastSetup F p) O j k‖ ≤ M)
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
    let mf := physicalTorusUVNativeFastSymbol (sourceFastSetup F p) O j
    let C' := { C with rowMass := M, rowMass_pos := hM }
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
      torusFirstTreesMovingSupportActivity (TorusFirstTreesInputChart.ordinary P).selected C' u rB rW q geom
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P source) 1 +
      torusFirstTreesMovingSupportActivity (fatChart P).selected C' u rB rW q geom
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P source)
        ((fatChart P).patchMatrix w y).det
    let L := max 1 (max
      (rW * (Real.exp q * C.externalMass) + max 1 (Real.sqrt (1 + u ^ 2)))
      (rB * (Real.exp q * C.externalMass) + max 1 (M / u)))
    let free := ENNReal.ofReal (L ^ 2 * Real.exp (12*s))
    let bound := firstTreePatternTupleWeight support (torusFirstTreesCombinedActivity w y source interaction free) k input
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ i, ∑ x ∈ support (input i),
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro w Γ pat support q mf C' ms k wt interaction L free bound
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
  have h := physicalTorusUVNativeTuple_split_le_of_chartBounds T pat (fun b i => chart b (input i))
    (fun b i => coef b (input i)) y hy₀ hy₁ hy₂ F K p hfast hmu O hO I E₀ hI hE₀ hmap hderiv hcapD hcapJ j M hM hm
    hsmall hprofile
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
    torusFirstTreesMovingSupportActivity ch.selected C' u rB rW q (2*s*(3*(support x).card))
      (coef b x * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod) (ch.patchMatrix w y).det
  have hsign (P : RGTorusPattern T) (x det : ℂ) {n t : ℕ}
      (S : SelectedPatchSupport n t) (g : ℝ) :
      torusFirstTreesMovingSupportActivity S C' u rB rW q g (torusFirstTreesPatchInputSign P * x) det =
      torusFirstTreesMovingSupportActivity S C' u rB rW q g x det := by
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
      change torusFirstTreesMovingSupportActivity (ordinary P).selected C' u rB rW q _
          (coef true (.inr e) * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod)
          ((ordinary P).patchMatrix w y).det +
        torusFirstTreesMovingSupportActivity (ordinary P).selected C' u rB rW q _
          (coef false (.inr e) * (P.val.toList.map (rgBerezinEdgeCoefficient T w y)).prod)
          ((ordinary P).patchMatrix w y).det ≤ _
      rw [hz, hsign, hz₀, zero_mul, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one, hcard]
      have hzero g : torusFirstTreesMovingSupportActivity (ordinary P).selected C' u rB rW q g 0 1 = 0 := by
        simp only [torusFirstTreesMovingSupportActivity, zero_div, norm_zero, zero_mul, ENNReal.ofReal_zero]
      rw [hzero, add_zero]
      have ho := torusFirstTrees_movingSupportActivity_le_of_ordinary (ordinary P).selected (fun _ => rfl)
        C' u rB rW q (2*s*(3*(2 : ℕ))) z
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

end TiltedIsing.Impl.RG.Packet3

