-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalFourier
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff

/-- A single scale-normalized decay coefficient works for the native lattice rows
at every smaller scale. The packet's outer row exponent is retained in the minimum. -/
theorem uvSectionS8Short_uniformNativeWeightedRows_of_supportBound
    (B : ℝ) (hB : 0 < B) :
    ∃ cap aBound : ℝ, 0 < cap ∧ 0 < aBound ∧
    ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ M : ℝ, 0 < M ∧
    ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
      (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀ = s →
      S2PhysicalChart F z O →
      (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ j : Fin 2,
        let a := min C.rowExponent (aBound * Real.sqrt s.val)
        let row (x : HexCoord) := firstIntegrationSpatialWeight a x * ‖physicalVacuumNativeLatticeRow F z O j x‖
        Summable row ∧ (∑' x, row x) ≤ M := by
  obtain ⟨I, M₁, S, _, _, E, Q, hI, hM₁, hS, _, _, hE, hQ, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E)*(2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  let cap := min (min S 1) (min capD capJ)
  have hcap : 0 < cap := lt_min (lt_min hS one_pos) (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity))
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
      x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧
      x.2.1.s₀.val ≤ cap ∧ S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : X) := i.val.2.2.2
  let P (i : X) := sourceFastSetup i.val.2.1 i.val.2.2.1
  have hO (i : X) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (O i) := i.property.2.2.2
  have hscale (i : X) : (O i).shell.dStar = i.val.2.1.s₀ := (hO i).1
  have hscale' (i : X) : infraredScale (O i).shell 0 = i.val.2.1.s₀.val := by
    simp [infraredScale, hscale i]
  have hbase (i : X) := hcharts i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (i.property.2.2.1.trans ((min_le_left _ _).trans (min_le_left _ _)))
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
    have hs := i.property.2.2.1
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
  have hctrl (i : X) (j w : Fin 2) :=
    physicalTorusUVLocalCorrection_control_of_chartBounds (P i) (O i) (hP i) (hy i)
      I (4*E) hI (by positivity) (hi i) (h2 i) (hsmall i).2.1 (hsmall i).2.2 j w
  have hloc (j : Fin 2) : ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ i w,
      let s := i.val.2.1.s₀.val
      let g (x : HexCoord) := shellInverseFourierInterpolation (physicalTorusUVLocalCorrection
        (P i) (O i) j w) (x.1, x.2)
      let row x := firstIntegrationSpatialWeight (a * Real.sqrt s) x * ‖g x‖
      Summable row ∧ (∑' x, row x) ≤ L / s := by
    obtain ⟨A,R,hA,hR,hjet⟩ :=
      physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives O P honeycombShellCutoff
        honeycombShellCutoff_gevreyTwo hχ honeycombShellCutoff_zero hI hM₁ hE hQ hi hm hP hy hsmall hD j
    obtain ⟨Q₀, r, hQ₀, hr, hPoint⟩ :=
      physicalTorusUVLocalCorrection_pointwise_of_rescaledJets O P j I A R hI hA hR hi
        (fun i w => ⟨(hctrl i j w).1, fun q hq =>
          ((hctrl i j w).2.1 hq).2.trans_eq (by simp [infraredScale])⟩) hjet 0 0
    obtain ⟨G, hG, hMass⟩ := infraredWeightedL1_le_of_decay r 1 hr one_pos
    refine ⟨G * Q₀, r / 2, by positivity, by positivity, ?_⟩
    intro i w s g row
    have hs : 0 < s := i.val.2.1.s₀.property
    have hs₁ : s ≤ 1 := by simpa only [hscale i] using (hsmall i).1
    have hh := hMass s (Q₀ * s) hs hs₁ (by positivity) g (fun x => by
      simpa only [g, shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.add_zero,
        pow_one, hscale' i] using hPoint i w (x.1, x.2))
    simpa only [row, firstIntegrationSpatialWeight, Real.sqrt_mul hs.le, mul_assoc,
      infraredWeightedL1] using
      And.intro hh.1 (hh.2.trans_eq (by field_simp [hs.ne']))
  obtain ⟨L₀,a₀,hL₀,ha₀,h₀⟩ := hloc 0
  obtain ⟨L₁,a₁,_,ha₁,h₁⟩ := hloc 1
  let aBound := min a₀ a₁
  let L := max L₀ L₁
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  refine ⟨cap, aBound, hcap, lt_min ha₀ ha₁, ?_⟩
  intro C s hs
  let a := min C.rowExponent (aBound * Real.sqrt s.val)
  let M := C.rowMass + 2*(L / s.val)
  refine ⟨M, add_pos C.rowMass_pos (mul_pos (by norm_num) (div_pos hL s.property)), ?_⟩
  intro w F z O' K hw hsupport hFs hchart hfast j aDef row
  let i : X := ⟨⟨w,F,z,O'⟩,hw,hsupport,by simpa only [hFs] using hs,hchart⟩
  have hmono {G : HexCoord → ℂ} {b N : ℝ} (hab : a ≤ b)
      (hG : Summable (fun x => firstIntegrationSpatialWeight b x * ‖G x‖))
      (hN : (∑' x, firstIntegrationSpatialWeight b x * ‖G x‖) ≤ N) :
      Summable (fun x => firstIntegrationSpatialWeight a x * ‖G x‖) ∧
        (∑' x, firstIntegrationSpatialWeight a x * ‖G x‖) ≤ N := by
    have hle (x : HexCoord) :
        firstIntegrationSpatialWeight a x * ‖G x‖ ≤ firstIntegrationSpatialWeight b x * ‖G x‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))) (norm_nonneg _)
    have h := hG.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hle
    exact ⟨h,(h.tsum_le_tsum hle hG).trans hN⟩
  have hfast' := hmono (min_le_left _ _) (K.fastSpatialWeightedMass z).1 (K.fastSpatialWeightedMass z).2
  simp_rw [hfast] at hfast'
  let g (w : Fin 2) (x : HexCoord) :=
    shellInverseFourierInterpolation (physicalTorusUVLocalCorrection (P i) (O i) j w) (x.1,x.2)
  have hScaleI : i.val.2.1.s₀.val = s.val := congrArg Subtype.val hFs
  have hloc' (w : Fin 2) : Summable (fun x => firstIntegrationSpatialWeight a x * ‖g w x‖) ∧
      (∑' x, firstIntegrationSpatialWeight a x * ‖g w x‖) ≤ L/s.val := by
    fin_cases j
    · have h := h₀ i w
      dsimp only at h
      rw [hScaleI] at h
      exact hmono ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.sqrt_nonneg _))) h.1
        (h.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) s.property.le))
    · have h := h₁ i w
      dsimp only at h
      rw [hScaleI] at h
      exact hmono ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.sqrt_nonneg _))) h.1
        (h.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) s.property.le))
  let major (x : HexCoord) := firstIntegrationSpatialWeight a x * ‖dressedSourceFastSpatialMatrixElement F z x‖ +
    ∑ w : Fin 2, firstIntegrationSpatialWeight a x * ‖g w x‖
  have hmaj : Summable major := hfast'.1.add (summable_sum fun w _ => (hloc' w).1)
  have hle (x : HexCoord) : row x ≤ major x := by
    unfold row physicalVacuumNativeLatticeRow major
    rw [← Finset.mul_sum, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    apply (norm_add_le _ _).trans
    apply add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_))
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hr : Summable row := hmaj.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hle
  refine ⟨hr,(hr.tsum_le_tsum hle hmaj).trans ?_⟩
  unfold major M
  rw [hfast'.1.tsum_add (summable_sum fun w _ => (hloc' w).1),
    Summable.tsum_finsetSum (fun w _ => (hloc' w).1)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun w _ => (hloc' w).2)
  exact add_le_add hfast'.2 (hsum.trans_eq (by simp [two_mul]))

end TiltedIsing.Impl.RG.Packet3
