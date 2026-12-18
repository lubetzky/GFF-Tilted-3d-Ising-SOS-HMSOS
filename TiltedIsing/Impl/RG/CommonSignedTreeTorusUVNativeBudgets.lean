-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingImage
import Mathlib.Tactic

/-! # Uniform native row and Gram budgets at a selected positive scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff ENNReal

private theorem outerSymbol_and_row
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hfast : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) :
    let outer := movingFastCovarianceSymbol (sourceFastSetup F z)
    (∀ k, ‖outer k‖ ≤ C.rowMass) ∧
    ∀ (T : RGTorusShape) y, firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) 0
      (torusFirstStepMovingPeriodicRow T y outer) ≤ C.rowMass := by
  intro outer
  have hfourier k (_ : |k.1| ≤ Real.pi ∧ |k.2| ≤ Real.pi) :
      (∑' x : HexCoord, K.covariance.kernel z x *
        Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))) = outer k := by
    simp_rw [hfast]
    exact movingFastSpatialMatrixElement_latticeFourier F z k
  have hsum := (K.fastSpatialWeightedMass z).1
  have hb := (K.fastSpatialWeightedMass z).2
  have hplain (x : HexCoord) :
      ‖K.covariance.kernel z x‖ ≤ firstIntegrationSpatialWeight C.rowExponent x *
        ‖K.covariance.kernel z x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _)))
  have hplainS := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hplain
  have hp : ∀ k, ‖outer k‖ ≤ C.rowMass := by
    intro k
    have hk := movingFastSpatialMatrixElement_latticeFourier F z k
    simp_rw [← hfast] at hk
    rw [show outer k = _ from hk.symm]
    have hphase (x : HexCoord) :
        ‖Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))‖ = 1 := by
      rw [neg_mul, ← mul_neg, ← Complex.ofReal_neg]
      exact Complex.norm_exp_I_mul_ofReal _
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · simpa only [norm_mul, hphase, mul_one] using hplainS
    · simpa only [norm_mul, hphase, mul_one] using
        (hplainS.tsum_le_tsum hplain hsum).trans hb
  refine ⟨hp,?_⟩
  intro T y
  have houter := (torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier (T := T)
    (K.covariance.kernel z) outer hfourier (a := 0) le_rfl
    (by simpa [firstIntegrationSpatialWeight] using hplainS) y)
  apply houter.trans
  simpa [firstStepPlanarWeightedNorm, firstIntegrationSpatialWeight] using
    (hplainS.tsum_le_tsum hplain hsum).trans hb

private theorem nativeBudgets_of_local
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : AdaptedInfraredCutoffData) (hchart : S2PhysicalChart F z D)
    (r m L : ℝ) (j : Fin 2)
    (hp : ∀ k, ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ r)
    (ho : ∀ (T : RGTorusShape) y, firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) 0
        (torusFirstStepMovingPeriodicRow T y (movingFastCovarianceSymbol (sourceFastSetup F z))) ≤ r)
    (hl : ∀ (T : RGTorusShape) y ν, firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) 0
        (torusFirstStepMovingPeriodicRow T y (fun k =>
          physicalTorusUVLocalCorrection (sourceFastSetup F z) D j ν
            (physicalTorusChartDifference k (D.shell.p ν)))) ≤ L)
    (hq : ∀ ν k, ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) D j ν k‖ ≤ m) :
    let mf := physicalTorusUVNativeFastSymbol (sourceFastSetup F z) D j
    (∀ k, ‖mf k‖ ≤ r+2*m) ∧
    ∀ (T : RGTorusShape) y x, (∑' v, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (torusFirstTreesMovingPhysicalFastRow T y mf) x v) ≤ ENNReal.ofReal (24*(r+2*L)) := by
  intro mf
  constructor
  · intro k
    change ‖physicalTorusUVNativeFastSymbol (sourceFastSetup F z) D j k‖ ≤ _
    rw [physicalTorusUVNativeFast_eq_add_localCorrections F z D hchart j]
    apply (norm_add_le _ _).trans
    refine (add_le_add (hp k) ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun ν _ => hq ν _)))).trans_eq ?_
    simp
  · intro T y x
    have h := physicalTorusUVNativeStencil_row_le_of_localRows T y F z D hchart j
      0 r L le_rfl (ho T y) (hl T y) x
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h (bot_le : (0 : ℝ≥0∞) ≤ 2)).trans_eq ?_
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num : 0 ≤ (24 : ℝ))]
    norm_num

/-- One scale cap and, at each chosen positive scale, one row and Gram
budget for both native vacuum covariances. The chosen budgets precede
the chart, compact weight, twist and torus. Only the original moving row
and the physical chart are used. -/
theorem physicalTorusUVNativeBudgets_of_supportBound
    (B : ℝ) (hB : 0 < B) :
    ∃ cap > 0, ∃ I E₀ : ℝ, 0 < I ∧ 0 < E₀ ∧
    ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ M G : ℝ, 0 < M ∧ 0 ≤ G ∧
    ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
      (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀ = s →
      S2PhysicalChart F z O →
      (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
      ‖O.A.symm.toContinuousLinearMap‖ ≤ I ∧
      (∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E₀) ∧
      E₀ * (2*I)^2 * O.shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * O.shell.dStar.val ≤ 1/16 ∧
      ∀ j : Fin 2,
        let m := physicalTorusUVNativeFastSymbol (sourceFastSetup F z) O j
        (∀ k, ‖m k‖ ≤ M) ∧
        ∀ (T : RGTorusShape) y x, (∑' v, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
          (torusFirstTreesMovingPhysicalFastRow T y m) x v) ≤ ENNReal.ofReal G := by
  obtain ⟨I, M₁, S, _, _, E, Q, hI, hM₁, hS, _, _, hE, hQ, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E)*(2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  let cap := min (min S 1) (min capD capJ)
  have hcap : 0 < cap := lt_min (lt_min hS one_pos) (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity))
  refine ⟨cap,hcap,I,4*E,hI,by positivity,?_⟩
  intro C s hs
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
      x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧
      x.2.1.s₀ = s ∧ S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : X) := i.val.2.2.2
  let P (i : X) := sourceFastSetup i.val.2.1 i.val.2.2.1
  have hO (i : X) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (O i) := i.property.2.2.2
  have hscale (i : X) : (O i).shell.dStar = s := (hO i).1.trans i.property.2.2.1
  have hscale' (i : X) : infraredScale (O i).shell 0 = s.val := by
    simp [infraredScale,hscale i]
  have hbase (i : X) := hcharts i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (by rw [i.property.2.2.1]; exact hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
    i.val.2.2.1 (O i) (hO i)
  have hi (i : X) : ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I := (hbase i).1
  have hm (i : X) : ‖(O i).A.toContinuousLinearMap‖ ≤ M₁ := (hbase i).2.1
  have hD (i : X) (n : ℕ) (q : ℝ × ℝ) := (hbase i).2.2.1 n q
  have h2 (i : X) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 (O i).shell.D q‖ ≤ 4*E := by
    have h := hD i 0 q
    norm_num at h ⊢
    linarith
  have hsmall (i : X) : (O i).shell.dStar.val ≤ 1 ∧
      (4*E) * (2*I)^2 * (O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * (O i).shell.dStar.val ≤ 1/16 := by
    rw [hscale i]
    refine ⟨hs.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity : 0 < (4*E)*(2*I)^2)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (le_div_iff₀' (by positivity : 0 < 1+4*I)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP (i : X) : (P i).s0 = (O i).shell.dStar := (hO i).1.symm
  have hy (i : X) : physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val := by
    rw [congrArg Subtype.val (hO i).1]
    exact i.val.2.2.1.property.trans (mul_le_of_le_one_left i.val.2.1.s₀.property.le
      (i.val.2.1.bStar_small.trans (dressedSourceFastScale_spec i.val.2.1.source).2.2.2.2))
  have hχ (i : X) : (O i).shell.chi = honeycombShellCutoff := by
    rw [funext (hO i).2.2.2.2.2]
    change i.val.2.1.source.chart.chi = _
    rw [i.property.1]
    rfl
  have hseam (i : X) : Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi := by
    rw [hscale', ← hscale i]
    have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hnn : 0 ≤ (O i).shell.dStar.val * (2*I) :=
      mul_nonneg (O i).shell.dStar.property.le (mul_nonneg (by norm_num) hI.le)
    have hq := mul_le_mul_of_nonneg_right hsq hnn
    nlinarith [Real.pi_gt_three, (hsmall i).2.2, (O i).shell.dStar.property]
  have hctrl (i : X) (j w : Fin 2) :=
    physicalTorusUVLocalCorrection_control_of_chartBounds (P i) (O i) (hP i) (hy i)
      I (4*E) hI (by positivity) (hi i) (h2 i) (hsmall i).2.1 (hsmall i).2.2 j w
  have hloc (j : Fin 2) : ∃ L > 0, ∀ i w T y,
      firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) 0
        (torusFirstStepMovingPeriodicRow T y (fun k =>
          physicalTorusUVLocalCorrection (P i) (O i) j w
            (physicalTorusChartDifference k ((O i).shell.p w)))) ≤ L / s.val := by
    obtain ⟨A,R,hA,hR,hjet⟩ :=
      physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives O P honeycombShellCutoff
        honeycombShellCutoff_gevreyTwo hχ honeycombShellCutoff_zero hI hM₁ hE hQ hi hm hP hy hsmall hD j
    obtain ⟨L,a,hL,ha,hrow⟩ := physicalTorusUVLocalCorrection_gridRow_of_rescaledJets O P j I A R
      hI hA hR hi (by intro i; simpa [infraredScale] using (hsmall i).1) hseam
      (fun i w => ⟨(hctrl i j w).1, fun q hq => by
        simpa only [hscale' i, hscale i] using ((hctrl i j w).2.1 hq).2⟩) hjet
    exact ⟨L,hL,fun i w T y => by
      simpa only [hscale' i] using hrow i w T y 0 le_rfl (by positivity)⟩
  obtain ⟨L₀,hL₀,hl₀⟩ := hloc 0
  obtain ⟨L₁,hL₁,hl₁⟩ := hloc 1
  let M := C.rowMass + 32/s.val
  let G := 24*(C.rowMass + 2*(max L₀ L₁ / s.val))
  have hM : 0 < M := add_pos C.rowMass_pos (div_pos (by norm_num) s.property)
  have hL : 0 < max L₀ L₁ := hL₀.trans_le (le_max_left _ _)
  have hG : 0 ≤ G := by
    exact mul_nonneg (by norm_num) (add_nonneg C.rowMass_pos.le
      (mul_nonneg (by norm_num) (div_nonneg hL.le s.property.le)))
  refine ⟨M,G,hM,hG,?_⟩
  intro w F z D K hw hsupport hFs hchart hfast
  let i : X := ⟨⟨w,F,z,D⟩,hw,hsupport,hFs,hchart⟩
  refine ⟨hi i,h2 i,(hsmall i).2.1,(hsmall i).2.2,?_⟩
  intro j mf
  obtain ⟨hp,ho⟩ := outerSymbol_and_row F z K hfast
  have hl (T : RGTorusShape) y ν : firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) 0
        (torusFirstStepMovingPeriodicRow T y (fun k =>
          physicalTorusUVLocalCorrection (P i) (O i) j ν
            (physicalTorusChartDifference k ((O i).shell.p ν)))) ≤ max L₀ L₁ / s.val := by
    fin_cases j
    · exact (hl₀ i ν T y).trans (div_le_div_of_nonneg_right (le_max_left _ _) s.property.le)
    · exact (hl₁ i ν T y).trans (div_le_div_of_nonneg_right (le_max_right _ _) s.property.le)
  have hq ν k : ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) D j ν k‖ ≤ 16/s.val := by
    simpa only [hscale i] using (hctrl i j ν).2.2.1 k
  simpa only [M, G, show 2 * (16 / s.val) = 32 / s.val by ring] using
    nativeBudgets_of_local F z D hchart C.rowMass (16/s.val) (max L₀ L₁/s.val) j hp ho hl hq

end TiltedIsing.Impl.RG.Packet3

