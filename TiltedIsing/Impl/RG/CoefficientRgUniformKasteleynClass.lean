-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynRows
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalUniform
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds

import Mathlib.Tactic

/-! # A common constant record for the physical moving classes -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- On a compact liquid weight set the actual moving first-step classes can share one constant
record, including the ordinary Gram, exterior and weighted row reserves, with a prescribed positive cap, the fat-node margin
and outer-chart bounds for the same witness at the matching scale (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes_of_cap
    (W : CoefficientRgCompactLiquidWeightSet) {c : ℝ} (hc : 0 ≤ c) :
    ∃ extExponent extBound support extLower : ℝ, 0 < extBound ∧ 0 < support ∧ 0 < extLower ∧
    ∀ cap : ℝ, 0 < cap →
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (C : FirstStepFamilyConstants)
        (K : ∀ _ : W.weights, FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (P₀ E a₀ : ℝ),
        C.scale ≤ cap ∧ C.scale = support * s.val ∧
        C.externalExponent ≤ extExponent ∧ C.externalMass ≤ extBound ∧
        C.externalExponent = extLower * Real.sqrt s.val ∧
        CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
          (fun i => freeDimerPressure (K i).weights) c P₀ C.scale C.ordinaryMass E
          a₀ C.externalMass C.rowMass ∧
        (∃ envelope, ∀ i, (K i).envelope = envelope) ∧
        (∃ row : (ℤ × ℤ) → ℝ, (∀ x, 0 ≤ row x) ∧
          Summable (fun x => firstIntegrationSpatialWeight C.externalExponent x * row x) ∧
          ∀ i y x, ‖(K i).externalKernel y x‖ ≤ row x) ∧
        ∀ i : W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
            let F := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
            s.val ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            b ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            s.val ≤ coefficientRgMovingOuterScaleLimit F.source ∧
            C.scale = firstStepFamilyMovingSupportConstant F.source * s.val ∧
            (K i).weights = i.val ∧
            (∀ y x, (K i).covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
            (∀ y k, (K i).externalMultiplier y k =
              firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
            firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤
              freeDimerPressure i.val / 32 ∧
            C.scale ≤ firstIntegrationBoundaryScale i.val / 4 ∧
            C.scale ≤ ‖liquidRootPlus i.val - liquidRootMinus i.val‖ / 12 := by
  classical
  obtain ⟨ε₀, A, hε₀, hA, hrows⟩ := coefficientRgKasteleynMovingFastRows_uniform_with_outerCutoff W
  obtain ⟨M, e, hM, he, hext⟩ :=
    firstStepFamilyPeriodicExternal_norms_uniform_at_exponent
      firstParametersProfile.gevrey firstParametersProfile.support
  obtain ⟨Bext, bext, hBext, hbext, hdecay⟩ :=
    firstIntegrationExternalKernel_bounds_uniform firstParametersProfile.gevrey firstParametersProfile.support
  obtain ⟨P₀, hP₀, hP⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨B₀, hB₀, hboundary⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  obtain ⟨D₀, hD₀, hdistance⟩ := liquidRoot_distance_uniform_lowerBound W
  let E := (2 * Real.exp 1 * c) * (3 * Real.exp e * M)
  let dLimit := min (firstStepFamilyMarginScale P₀ E) (min (B₀ / 4) (D₀ / 12))
  have hdLimit : 0 < dLimit := lt_min (firstStepFamilyMarginScale_pos hP₀)
    (lt_min (by positivity) (by positivity))
  let extLower := min e bext * Real.sqrt A / 4
  have hExtLower : 0 < extLower := by dsimp [extLower]; positivity [lt_min he hbext]
  refine ⟨e, M, A, extLower, hM, hA, hExtLower, fun cap hcap => ?_⟩
  let ε := min ε₀ (min dLimit cap / A)
  refine ⟨ε, lt_min hε₀ (div_pos (lt_min hdLimit hcap) hA), fun s hs b hb hbs => ?_⟩
  let d := A * s.val
  have hd : 0 < d := mul_pos hA s.property
  have hdmin : d ≤ min dLimit cap := by
    have h := mul_le_mul_of_nonneg_left (hs.trans (min_le_right ε₀ _)) hA.le
    rwa [mul_div_cancel₀ _ hA.ne'] at h
  have hds : d ≤ dLimit := hdmin.trans (min_le_left _ _)
  obtain ⟨hdhalf, hmargin⟩ := firstStepFamilyMarginScale_spec hP₀ hd.le
    (hds.trans (min_le_left _ _)) (le_refl E)
  have hdbound (i : W.weights) : d ≤ firstIntegrationBoundaryScale i.val / 4 :=
    (hds.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (by linarith [hboundary i i.property])
  have hddist (i : W.weights) : d ≤ ‖liquidRootPlus i.val - liquidRootMinus i.val‖ / 12 :=
    (hds.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (by linarith [hdistance i i.property])
  obtain ⟨B, a, G, row, hB, ha, hG, hnonneg, hsum, hmass, hrow⟩ :=
    hrows s (hs.trans (min_le_left _ _)) b hb (hbs.trans (min_le_left _ _))
  choose Wt hs' hb' hsZero hbZero hsOuter hA' hnorm hdom using fun (i : W.weights) => hrow i i.property
  let F (i : W.weights) := kasteleynMovingFastFamilyOf i (Wt i) s b hb (hs' i) (hb' i)
  let ae := min e bext * Real.sqrt d / 4
  have hemin : 0 < min e bext := lt_min he hbext
  have hae : 0 < ae := by dsimp [ae]; positivity
  have haele' : ae ≤ e * Real.sqrt d / 4 := by
    dsimp [ae]
    gcongr
    exact min_le_left _ _
  have haeDecay : ae ≤ bext * Real.sqrt (2 * d) / 2 := by
    have hsqrt : Real.sqrt d ≤ Real.sqrt (2 * d) :=
      Real.sqrt_le_sqrt (by linarith [hd.le])
    calc
      _ ≤ bext * Real.sqrt d / 4 := by
        dsimp [ae]
        gcongr
        exact min_le_right _ _
      _ ≤ bext * Real.sqrt (2 * d) / 4 := by gcongr
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg (2 * d)]

  have haele : ae ≤ e := by
    have hrt : Real.sqrt d ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    linarith [mul_le_mul_of_nonneg_left hrt he.le]
  let C : FirstStepFamilyConstants :=
    { ordinaryMass := B + 1
      ordinaryMass_pos := by positivity
      scale := d
      scale_pos := hd
      scale_le_half := hdhalf
      externalExponent := ae
      externalExponent_pos := hae
      externalMass := M
      externalMass_pos := hM
      rowExponent := a
      rowExponent_pos := ha
      rowMass := G
      rowMass_pos := hG }
  have hcost : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) ≤ E :=
    firstStepFamilyExternalCostConstant_le C (by positivity) haele le_rfl
  let rowExt (x : ℤ × ℤ) := Bext * (2 * d) ^ 2 *
    Real.exp (-bext * Real.sqrt ((2 * d) * momentumNorm (x.1, x.2)))
  have hrowExt₀ (x : ℤ × ℤ) : 0 ≤ rowExt x := by dsimp [rowExt]; positivity
  have hrowExt : Summable fun x => firstIntegrationSpatialWeight ae x * rowExt x := by
    obtain ⟨_, _, hsum⟩ := firstIntegrationExternalWeightedL1_le_of_decay bext hbext
    have hb := (hsum (2 * d) Bext ae 0 (by positivity) (by linarith) hBext.le haeDecay
      (fun x => (rowExt x : ℂ)) (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (hrowExt₀ x)])).1
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hrowExt₀ _)] using hb
  have hclass (i : W.weights) :
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.val b) C,
        K.envelope = row ∧ (∀ y x, ‖K.externalKernel y x‖ ≤ rowExt x) ∧ K.weights = i.val ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement (F i) y x) ∧
        (∀ y k, K.externalMultiplier y k =
          firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) := by
    let w := i.val
    let ζ := firstParametersProfile.toFun
    have hsupp := firstParametersProfile.support
    have hp := firstParametersProfile.plateau
    obtain ⟨cov, hcov, hmult, hcut⟩ :=
      firstStepFamilyMoving_covariance_of_supBound (F i) hB.le (hnorm i)
    have hsymbol : cov.symbol = kasteleynSymbol w :=
      hcov.trans (funext fun k => kasteleynBareDispersion_plane w k)
    have hkernel (y) (x) : cov.kernel y x = dressedSourceFastSpatialMatrixElement (F i) y x := by
      rw [FirstStepFamilyCovariance.kernel, hmult]
      exact (firstStepFamilyMoving_normalizedInverse (F i) y x).symm
    have hwboundary : d < firstIntegrationBoundaryScale w / 2 := by
      linarith [hdbound i, firstIntegrationBoundaryScale_pos w]
    have hfourier := (hext w d hd hdhalf hwboundary).2.2
    have hweighted (j : Fin 2) :
        Summable (fun x => firstIntegrationSpatialWeight ae x *
          ‖firstIntegrationExternalKernel w ζ (2 * d) j x‖) ∧
        firstIntegrationExternalWeightedL1 ae
          (firstIntegrationExternalKernel w ζ (2 * d) j) ≤ M * d ^ (j : ℕ) := by
      have hm (x : ℤ × ℤ) :
          firstIntegrationSpatialWeight ae x * ‖firstIntegrationExternalKernel w ζ (2 * d) j x‖ ≤
          firstIntegrationSpatialWeight (e * Real.sqrt d / 4) x *
            ‖firstIntegrationExternalKernel w ζ (2 * d) j x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haele' (Real.sqrt_nonneg _))
      have hh := ((hfourier j).2.1).of_nonneg_of_le
        (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hm
      exact ⟨hh, (hh.tsum_le_tsum hm (hfourier j).2.1).trans (hfourier j).2.2⟩
    have hneighbor := firstIntegrationExternalKernel_neighbor w firstParametersProfile.gevrey.1
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp)
      (2 * d) (by positivity)
    refine ⟨{
      weights := w
      covariance := cov
      symbol_eq := hsymbol
      externalMultiplier := fun _ => firstStepFamilyPeriodicExternal w ζ (2*d)
      external_plateau := ?_
      externalKernel := fun _ => firstIntegrationExternalKernel w ζ (2*d) 0
      external_fourier := ?_
      externalInterior := fun _ => firstIntegrationExternalKernel w ζ (2*d) 1
      external_interior_fourier := ?_
      external_neighbor := fun _ => hneighbor
      external_summable := fun _ => (hweighted 0).1
      external_mass := ?_
      external_interior_summable := fun _ => (hweighted 1).1
      external_interior_mass := ?_
      envelope := row
      envelope_nonneg := hnonneg
      envelope_summable := hsum
      envelope_mass := hmass
      ordinary_le := ?_
      restricted_le := ?_
    }, rfl, fun _ x => by
      simpa only [Fin.val_zero, zero_add] using
        (hdecay w (2 * d) (by positivity) (by linarith) 0 ae haeDecay).1 x,
      rfl, hkernel, fun _ _ => rfl⟩
    · intro y k hk
      rw [hcut] at hk
      have hX : physicalDispersionCutoff (sourceFastSetup (F i) y) k ≠ 0 := by
        intro hzero
        apply hk
        simp [hzero]
      obtain ⟨t, m, n, hk', ht⟩ := firstStepFamilyMoving_support_lift (F i) y k hX
      have ht' : ‖t-liquidRootPlus w‖ ≤ 2*d ∨ ‖t-liquidRootMinus w‖ ≤ 2*d := by
        have hs := hA' i
        have hball : ‖t-liquidRootPlus w‖ ≤ d ∨ ‖t-liquidRootMinus w‖ ≤ d := by
          have hs' : firstStepFamilyMovingSupportConstant (F i).source = A := hs
          rw [hs'] at ht
          simpa [F, kasteleynMovingFastFamilyOf, kasteleynDressedDispersionSourceWith,
            kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint,
            physicalPlaneToComplex, Complex.equivRealProd, w, d] using ht
        exact hball.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith))
      rw [hk']
      exact firstStepFamilyPeriodicExternal_one_of_lift w hsupp hp (by positivity)
        (by linarith [hdbound i]) (by linarith [hddist i, firstStepFamily_liquidRoot_distance_pos w]) t m n ht'
    · intro y x
      simpa only [Fin.val_zero, pow_zero, one_mul] using (hfourier 0).1 x
    · intro y x
      rw [hsymbol]
      simpa only [Fin.val_one, pow_one] using (hfourier 1).1 x
    · intro y
      simpa only [Fin.val_zero, pow_zero, mul_one] using (hweighted 0).2
    · intro y
      simpa only [Fin.val_one, pow_one] using (hweighted 1).2
    · intro y x
      exact (congrArg norm (hkernel y x)).le.trans ((hdom i y).1 x)
    · intro y J c hc x
      have heq :
          (∑ r ∈ J, c r * cov.kernel y (fatPatternSymbolNeighbor x r)) =
            ∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement (F i) y
              (fatPatternSymbolNeighbor x r) := by
        apply Finset.sum_congr rfl
        intro r _
        exact congrArg (c r * ·) (hkernel y (fatPatternSymbolNeighbor x r))
      exact (congrArg norm heq).le.trans ((hdom i y).2 J c hc x)

  choose K henv hextRow hweight hkernel hmult using hclass
  have hExtScale : ae = extLower * Real.sqrt s.val := by
    dsimp [ae, d, extLower]
    rw [Real.sqrt_mul hA.le]
    ring
  refine ⟨C, K, P₀, E, min a ae, hdmin.trans (min_le_right _ _), rfl, haele, le_rfl, hExtScale, ?_,
    ⟨row, henv⟩, ⟨rowExt, hrowExt₀, hrowExt, hextRow⟩, ?_⟩
  · refine ⟨⟨by positivity, hP₀, hd, hmargin, ?_, fun _ => rfl, fun _ => le_rfl,
      fun _ => hcost⟩, hc, lt_min ha hae, fun _ => min_le_left _ _, fun _ => min_le_right _ _,
      fun _ => le_rfl, fun _ => le_rfl⟩
    intro i
    rw [hweight i]
    exact hP i i.property
  · intro i
    refine ⟨Wt i, hs' i, hb' i, hsZero i, hbZero i, hsOuter i, ?_, hweight i, hkernel i,
      hmult i, ?_, hdbound i, hddist i⟩
    · change d = firstStepFamilyMovingSupportConstant (F i).source * s.val
      rw [show firstStepFamilyMovingSupportConstant (F i).source = A from hA' i]
    · exact ((mul_le_mul_of_nonneg_right hcost (Real.sqrt_nonneg _)).trans hmargin).trans
        (by linarith [hP i i.property])

/-- On a compact liquid weight set the actual moving first-step classes can share one constant
record, including the ordinary Gram, exterior and weighted row reserves, with the fat-node margin
and outer-chart bounds for the same witness at the matching scale (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes
    (W : CoefficientRgCompactLiquidWeightSet) {c : ℝ} (hc : 0 ≤ c) :
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (C : FirstStepFamilyConstants)
        (K : ∀ _ : W.weights, FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (P₀ E a₀ : ℝ),
        CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
          (fun i => freeDimerPressure (K i).weights) c P₀ C.scale C.ordinaryMass E
          a₀ C.externalMass C.rowMass ∧
        (∃ envelope, ∀ i, (K i).envelope = envelope) ∧
        (∃ row : (ℤ × ℤ) → ℝ, (∀ x, 0 ≤ row x) ∧
          Summable (fun x => firstIntegrationSpatialWeight C.externalExponent x * row x) ∧
          ∀ i y x, ‖(K i).externalKernel y x‖ ≤ row x) ∧
        ∀ i : W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
            let F := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
            s.val ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            b ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            s.val ≤ coefficientRgMovingOuterScaleLimit F.source ∧
            C.scale = firstStepFamilyMovingSupportConstant F.source * s.val ∧
            (K i).weights = i.val ∧
            (∀ y x, (K i).covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
            (∀ y k, (K i).externalMultiplier y k =
              firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
            firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤
              freeDimerPressure i.val / 32 ∧
            C.scale ≤ firstIntegrationBoundaryScale i.val / 4 ∧
            C.scale ≤ ‖liquidRootPlus i.val - liquidRootMinus i.val‖ / 12 := by
  obtain ⟨_, _, _, _, _, _, _, hcap⟩ :=
    coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes_of_cap W hc
  obtain ⟨ε, hε, h⟩ := hcap 1 one_pos
  refine ⟨ε, hε, fun s hs b hb hbε => ?_⟩
  obtain ⟨C, K, P₀, E, a₀, _, _, _, _, _, hdata⟩ := h s hs b hb hbε
  exact ⟨C, K, P₀, E, a₀, hdata⟩

/-- Compact-uniform outer-cutoff data with the common numerical reserves.
Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]. -/
theorem coefficientRgKasteleynMovingClass_uniform_with_outerCutoff
    (W : CoefficientRgCompactLiquidWeightSet) {c : ℝ} (hc : 0 ≤ c) :
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (C : FirstStepFamilyConstants)
        (K : ∀ _ : W.weights, FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (P₀ E a₀ : ℝ),
        CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
          (fun i => freeDimerPressure (K i).weights) c P₀ C.scale C.ordinaryMass E
          a₀ C.externalMass C.rowMass ∧
        ∀ i : W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
            let F := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
            s.val ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            b ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            s.val ≤ coefficientRgMovingOuterScaleLimit F.source ∧
            C.scale = firstStepFamilyMovingSupportConstant F.source * s.val ∧
            (K i).weights = i.val ∧
            (∀ y x, (K i).covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
            (∀ y k, (K i).externalMultiplier y k =
              firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
            firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤
              freeDimerPressure i.val / 32 ∧
            C.scale ≤ firstIntegrationBoundaryScale i.val / 4 ∧
            C.scale ≤ ‖liquidRootPlus i.val - liquidRootMinus i.val‖ / 12 := by
  obtain ⟨ε, hε, h⟩ := coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes W hc
  refine ⟨ε, hε, fun s hs b hb hbε => ?_⟩
  obtain ⟨C, K, P₀, E, a₀, hspatial, _, _, hclass⟩ := h s hs b hb hbε
  exact ⟨C, K, P₀, E, a₀, hspatial, hclass⟩

/-- On a compact liquid weight set the actual moving first-step classes can share one constant
record, including the ordinary Gram, exterior and weighted row reserves, with the fat-node margin
at the support scale of the matching tie (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgKasteleynMovingClass_uniform
    (W : CoefficientRgCompactLiquidWeightSet) {c : ℝ} (hc : 0 ≤ c) :
    ∃ ε > 0, ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (C : FirstStepFamilyConstants)
        (K : ∀ _ : W.weights, FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (P₀ E a₀ : ℝ),
        CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
          (fun i => freeDimerPressure (K i).weights) c P₀ C.scale C.ordinaryMass E
          a₀ C.externalMass C.rowMass ∧
        ∀ i : W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData i.val),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith i.val Wt),
            let F := kasteleynMovingFastFamilyOf i.val Wt s b hb hs hbs
            C.scale = firstStepFamilyMovingSupportConstant F.source * s.val ∧
            (K i).weights = i.val ∧
            (∀ y x, (K i).covariance.kernel y x = dressedSourceFastSpatialMatrixElement F y x) ∧
            (∀ y k, (K i).externalMultiplier y k =
              firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
            firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤
              freeDimerPressure i.val / 32 ∧
            C.scale ≤ firstIntegrationBoundaryScale i.val / 4 ∧
            C.scale ≤ ‖liquidRootPlus i.val - liquidRootMinus i.val‖ / 12 := by
  obtain ⟨ε, hε, hclass⟩ := coefficientRgKasteleynMovingClass_uniform_with_outerCutoff W hc
  refine ⟨ε, hε, fun s hs b hb hbε => ?_⟩
  obtain ⟨C, K, P₀, E, a₀, hSpatial, h⟩ := hclass s hs b hb hbε
  refine ⟨C, K, P₀, E, a₀, hSpatial, fun i => ?_⟩
  obtain ⟨Wt, hs', hb', _, _, _, hscale, hw, hkernel, hprofile, hcost, hboundary, hdist⟩ := h i
  exact ⟨Wt, hs', hb', hscale, hw, hkernel, hprofile, hcost, hboundary, hdist⟩

end TiltedIsing.Impl.RG
