-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingTorusFourier
public import TiltedIsing.Impl.Transfer.WitnessMovingPatchCovariance
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import Mathlib.Tactic

/-! # The ultraviolet image remainder for the moving fast contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- The actual matched fast line in a local lift differs from the moving
planar line by the nonzero images. Their bound is common over the moving
parameters and all boundary twists (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The geometric input is the distance from the observation ball to the
nonzero periods. -/
theorem lastMode_movingUltravioletImage_le
    (F : DressedDispersionSourceFastFamily) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape) (y : Fin 3 → ℂ) (B L : ℝ), 0 ≤ B → 0 ≤ L →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := torusFirstStepOrientationCharacter y
      (∀ γ : Γ, γ ≠ 0 → B + L ≤ momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ))) →
      ∀ x : HexCoord, momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B →
        ‖τ x * witnessMovingFastQuotient F z y (x : HexCoord ⧸ Γ) -
          dressedSourceFastSpatialMatrixElement F z x‖ ≤ C * Real.exp (-a * Real.sqrt L) := by
  obtain ⟨A, c, hA, hc, hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨K, hK, hbound⟩ := infraredWeightedL1_le_of_decay c 1 hc one_pos
  have ha : 0 < c / 2 := by positivity
  refine ⟨c / 2, K * A, ha, mul_pos hK hA, ?_⟩
  intro z T y B L hB hL Γ τ hperiod x hx
  let f := dressedSourceFastSpatialMatrixElement F z
  let phase : AddChar Γ ℂ := (τ⁻¹).compAddMonoidHom Γ.subtype
  have hp (γ : Γ) : ‖phase γ‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
  obtain ⟨hs, hm⟩ := hbound 1 A one_pos le_rfl hA.le f
    (by simpa only [one_mul] using hdecay z)
  have hs' : Summable (fun p => firstIntegrationSpatialWeight (c / 2) p * ‖f p‖) := by
    simpa only [firstIntegrationSpatialWeight, one_mul] using hs
  have hmass : firstStepPlanarWeightedNorm (c / 2) f ≤ K * A := by
    simpa only [infraredWeightedL1, firstStepPlanarWeightedNorm,
      firstIntegrationSpatialWeight, one_mul, one_pow, div_one] using hm
  have hf : Summable (fun p => ‖f p‖) := by
    apply hs'.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  have hinj : Function.Injective (fun γ : Γ => x + γ.val) :=
    fun i j h => Subtype.ext (add_left_cancel h)
  have hsum : Summable (fun γ : Γ => phase γ * f (x + γ.val)) := by
    apply Summable.of_norm
    simp only [norm_mul, hp, one_mul]
    change Summable ((fun p => ‖f p‖) ∘ fun γ : Γ => x + γ.val)
    exact hf.comp_injective hinj
  change ‖τ x * witnessMovingFastQuotient F z y (x : HexCoord ⧸ Γ) - f x‖ ≤ _
  rw [witnessMovingFastQuotient_eq_localImageSum (T := T) F z y,
    firstStepTwistedImageSum_sub_eq_remainder Γ phase f x hsum]
  exact (firstStepImageRemainder_norm_le Γ phase hp f (c / 2) B L ha hB hL hs' hperiod x hx).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _))

/-- On the local chart of a bounded-shape torus the moving ultraviolet
line has a common stretched exponential error in the torus scale
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingUltravioletImage_shape_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (F : DressedDispersionSourceFastFamily) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        {T : RGTorusShape}, T ∈ D.tori → ∀ (y : Fin 3 → ℂ) (x : HexCoord),
      momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ (T.scale : ℝ) / (12 * D.shapeConstant) →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := torusFirstStepOrientationCharacter y
      ‖τ x * witnessMovingFastQuotient F z y (x : HexCoord ⧸ Γ) -
        dressedSourceFastSpatialMatrixElement F z x‖ ≤ C * Real.exp (-a * Real.sqrt (T.scale : ℝ)) := by
  obtain ⟨a, C, ha, hC, h⟩ := lastMode_movingUltravioletImage_le F
  have hk := D.shapeConstant_pos
  refine ⟨a / Real.sqrt (12 * D.shapeConstant), C, by positivity, hC, ?_⟩
  intro z T hT y x hx Γ τ
  let B : ℝ := (T.scale : ℝ) / (12 * D.shapeConstant)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hperiod (γ : Γ) (hγ : γ ≠ 0) :
      B + B ≤ momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ)) := by
    let e := torusFirstStep_periodModeEquiv T
    let p := e.symm γ
    have hp : p.val ≠ 0 := by
      intro hzero
      apply hγ
      calc
        γ = e p := (e.apply_symm_apply γ).symm
        _ = 0 := by rw [show p = 0 from Subtype.ext hzero, map_zero]
    have hval : γ.val = torusFirstStepModeCoordinates p.val := by
      rw [← e.apply_symm_apply γ]
      rfl
    have hnorm : momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ)) = ‖jetShellSite p.val‖ := by
      rw [hval]
      simp [torusFirstStepModeCoordinates, momentumNorm, jetShellSite, Complex.norm_def,
        Complex.normSq_apply, pow_two]
    rw [hnorm, show B + B = (T.scale : ℝ) / (6 * D.shapeConstant) by
      dsimp only [B]; ring]
    exact torusFirstStep_period_jetShellSite_lower D hT p.val p.property hp
  have hsqrt : Real.sqrt B = Real.sqrt (T.scale : ℝ) / Real.sqrt (12 * D.shapeConstant) :=
    Real.sqrt_div (by positivity) _
  have harg : -a * Real.sqrt B = -(a / Real.sqrt (12 * D.shapeConstant)) * Real.sqrt (T.scale : ℝ) := by
    rw [hsqrt]
    ring
  have he := h z T y B B hB hB hperiod x hx
  rw [harg] at he
  exact he

/-- One image of an actual moving fast line, with the physical gauges
of the two endpoints and the twist of the relative period. -/
@[expose] noncomputable def lastMode_movingFastPairImage (T : RGTorusShape)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (b w : HexCoord) (γ : torusFirstStepModePeriodLattice T) : ℂ :=
  (torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b) *
    ((torusFirstStepOrientationCharacter y)⁻¹ γ.val *
      dressedSourceFastSpatialMatrixElement F z (torusFirstStepModeCoordinates (w - b) + γ.val))

/-- The absolute-convergent line expansion uses the moving covariance in
the input gauge of the rooted vacuum series (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingFastPairImage_hasSum (T : RGTorusShape)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (b w : HexCoord) :
    Summable (fun γ => ‖lastMode_movingFastPairImage T F z y b w γ‖) ∧
    HasSum (lastMode_movingFastPairImage T F z y b w)
      (torusFirstStepModeGauge y * witnessMovingFastQuotient F z y
        (torusFirstStepModeQuotientEquiv T ((w - b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis))) := by
  obtain ⟨A, c, hA, hc, hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨_, _, hbound⟩ := infraredWeightedL1_le_of_decay c 1 hc one_pos
  let f := dressedSourceFastSpatialMatrixElement F z
  obtain ⟨hs, _⟩ := hbound 1 A one_pos le_rfl hA.le f
    (by simpa only [one_mul] using hdecay z)
  have hf : Summable (fun p => ‖f p‖) := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let Γ := torusFirstStepModePeriodLattice T
  let x := R (w - b)
  let gauge := torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b
  have hp (γ : Γ) : ‖τ⁻¹ γ.val‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
  have hshift := hf.comp_injective (i := fun γ : Γ => x + γ.val)
    (fun _ _ h => Subtype.ext (add_left_cancel h))
  have hsum : Summable (fun γ => ‖lastMode_movingFastPairImage T F z y b w γ‖) := by
    have heq : (fun γ : Γ => ‖lastMode_movingFastPairImage T F z y b w γ‖) =
        fun γ : Γ => ‖gauge‖ * ‖f (x + γ.val)‖ := by
      funext γ
      change ‖gauge * (τ⁻¹ γ.val * f (x + γ.val))‖ = _
      have hunit : ‖τ⁻¹ γ.val * f (x + γ.val)‖ = ‖f (x + γ.val)‖ := by
        rw [norm_mul, hp, one_mul]
      exact (norm_mul _ _).trans (congrArg (‖gauge‖ * ·) hunit)
    rw [heq]
    exact hshift.mul_left _
  refine ⟨hsum, hsum.of_norm.hasSum_iff.mpr ?_⟩
  simp only [lastMode_movingFastPairImage, tsum_mul_left, torusFirstStepModeQuotientEquiv_mk]
  change gauge * firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype) f x = _
  rw [← witnessMovingFastQuotient_eq_localImageSum (T := T) F z y]
  have hτw := (τ.val_isUnit (R w)).ne_zero
  have hτb := (τ.val_isUnit (R b)).ne_zero
  dsimp only [gauge, torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge, x]
  change ((τ (R w))⁻¹ * (torusFirstStepModeGauge y * τ (R b))) *
    (τ (R (w - b)) * _) = _
  rw [map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  field_simp [hτw, hτb]

/-- The closing image for the moving fast line is the planar line at the
two chosen endpoint lifts. This places the absolute-convergent expansion
in the same gauge as the closing BBF summand (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingFastPairImage_eq_principal_at_lifts
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (b w : HexCoord) (pb pw : rgPeriodLattice T.basis) :
    lastMode_movingFastPairImage T F z y b w (torusFirstStep_periodModeEquiv T (pw - pb)) =
      lastMode_movingFastPairImage T F z y (b + pb.val) (w + pw.val) 0 := by
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  have hd : R (w - b) + R (pw.val - pb.val) =
      R ((w + pw.val) - (b + pb.val)) := by
    rw [← map_add]
    congr 1
    abel
  change ((τ (R w))⁻¹ * (torusFirstStepModeGauge y * τ (R b))) *
    (τ⁻¹ (R (pw.val - pb.val)) *
      dressedSourceFastSpatialMatrixElement F z (R (w - b) + R (pw.val - pb.val))) = _
  dsimp only [R, τ] at hd ⊢
  simp only [lastMode_movingFastPairImage, torusFirstTreesWhiteSiteGauge,
    torusFirstTreesBlackSiteGauge, AddSubgroup.coe_zero, add_zero,
    AddChar.map_zero_eq_one, one_mul, hd, AddChar.inv_apply, ← map_neg, neg_sub]
  rw [sub_eq_add_neg pb.val pw.val]
  simp only [map_add, map_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_inv_rev]
  ring

/-- The selected column of the actual moving covariance admits an
absolutely convergent expansion using one period for the whole column,
as in the ultraviolet BBF comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingSelectedFastLine_hasSum
    {V : Type*} [Fintype V] [LinearOrder V]
    {T : RGTorusShape} {n t : V → ℕ} (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).white j).val.1)
    (i j : Σ v, Fin (n v)) :
    let image (γ : torusFirstStepModePeriodLattice T) :=
      ∑ l, K j.1 l j.2 * lastMode_movingFastPairImage T F z y (b j.1 l) (w i.1 i.2) γ
    Summable (fun γ => ‖image γ‖) ∧
      HasSum image (torusFirstTreesSelectedCovariance K
        (witnessMovingPhysicalPatchCovariance S F z y)
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j)) := by
  classical
  intro image
  let L l := lastMode_movingFastPairImage_hasSum T F z y (b j.1 l) (w i.1 i.2)
  have hsum := hasSum_sum (s := Finset.univ) (fun l : Fin (n j.1) => fun _ =>
    (L l).2.mul_left (K j.1 l j.2))
  refine ⟨?_, ?_⟩
  · apply (summable_sum (s := Finset.univ) (fun l : Fin (n j.1) => fun _ =>
      (L l).1.mul_left ‖K j.1 l j.2‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro γ
    simpa only [image, norm_mul] using norm_sum_le Finset.univ
      (fun l => K j.1 l j.2 * lastMode_movingFastPairImage T F z y (b j.1 l) (w i.1 i.2) γ)
  · convert hsum using 1
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    simp only [← smul_eq_mul]
    rw [torusFirstTrees_inputColumnMatrix_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [witnessMovingPhysicalPatchCovariance, Matrix.of_apply, smul_eq_mul]
    rw [(firstTreePatchEnum n).apply_symm_apply i,
      (firstTreePatchEnum n).apply_symm_apply ⟨j.1, l⟩]
    rw [QuotientAddGroup.mk_sub, hw, hb]

/-- The nonprincipal images in one moving selected column pay the
distance to the nonzero periods. Summing absolute values before the
column coefficients are combined supplies the marked-line estimate
used for a vacuum root (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingSelectedFastLine_imageTail_le
    (F : DressedDispersionSourceFastFamily) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape) (y : Fin 3 → ℂ) (B L : ℝ), 0 ≤ B → 0 ≤ L →
      let Γ := torusFirstStepModePeriodLattice T
      (∀ γ : Γ, γ ≠ 0 → B + L ≤ momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ))) →
      ∀ {m : ℕ} (b : Fin m → HexCoord) (w : HexCoord) (k : Fin m → ℂ),
        (∀ j, let x := torusFirstStepModeCoordinates (w - b j)
          momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ B) →
        (∑' γ : Γ, if γ = 0 then 0 else
          ‖∑ j, k j * lastMode_movingFastPairImage T F z y (b j) w γ‖) ≤
          (∑ j, ‖k j‖ *
            ‖torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y (b j)‖) *
            (C * Real.exp (-a * Real.sqrt L)) := by
  classical
  obtain ⟨A, c, hA, hc, hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨C, hC, hbound⟩ := infraredWeightedL1_le_of_decay c 1 hc one_pos
  refine ⟨c / 2, C * A, by positivity, mul_pos hC hA, ?_⟩
  intro z T y B L hB hL Γ hperiod m b w k hx
  let f (p : HexCoord) : ℂ := (‖dressedSourceFastSpatialMatrixElement F z p‖ : ℂ)
  have hf (p : HexCoord) : ‖f p‖ = ‖dressedSourceFastSpatialMatrixElement F z p‖ := by
    exact Complex.norm_real _ |>.trans (abs_of_nonneg (norm_nonneg _))
  obtain ⟨hs, hmass⟩ := hbound 1 A one_pos le_rfl hA.le _
    (by simpa only [one_mul] using hdecay z)
  have hs' : Summable (fun p => firstIntegrationSpatialWeight (c / 2) p * ‖f p‖) := by
    simpa only [hf, firstIntegrationSpatialWeight, one_mul] using hs
  have hmass' : firstStepPlanarWeightedNorm (c / 2) f ≤ C * A := by
    simpa only [hf, infraredWeightedL1, firstStepPlanarWeightedNorm,
      firstIntegrationSpatialWeight, one_mul, one_pow, div_one] using hmass
  let g j := ‖torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y (b j)‖
  let F' j (γ : Γ) := lastMode_movingFastPairImage T F z y (b j) w γ
  let t j (γ : Γ) := if γ = 0 then 0 else ‖F' j γ‖
  have ht j : Summable (t j) :=
    (lastMode_movingFastPairImage_hasSum T F z y (b j) w).1.of_nonneg_of_le
      (fun γ => by dsimp only [t]; split <;> positivity)
      (fun γ => by dsimp only [t, F']; split <;> simp)
  have hpair j : (∑' γ, t j γ) ≤ g j * (C * A * Real.exp (-(c / 2) * Real.sqrt L)) := by
    let x := torusFirstStepModeCoordinates (w - b j)
    let f₀ (γ : Γ) := if γ = 0 then 0 else ‖dressedSourceFastSpatialMatrixElement F z (x + γ.val)‖
    have hrewrite (γ : Γ) : t j γ = g j * f₀ γ := by
      by_cases hz : γ = 0
      · simp [t, f₀, hz]
      · have hphase : ‖(torusFirstStepOrientationCharacter y)⁻¹ γ.val‖ = 1 :=
          torusFirstStepOrientationCharacter_norm y (-γ.val)
        simp only [t, f₀, hz, ite_false, F', lastMode_movingFastPairImage,
          norm_mul, hphase, one_mul, g, x]
    have he : firstStepImageRemainder Γ (1 : AddChar Γ ℂ) f x = Complex.ofReal (∑' γ, f₀ γ) := by
      rw [Complex.ofReal_tsum]
      unfold firstStepImageRemainder
      apply tsum_congr
      intro γ
      by_cases hz : γ = 0 <;> simp [hz, f, f₀, AddChar.one_apply]
    have hnorm : ‖firstStepImageRemainder Γ (1 : AddChar Γ ℂ) f x‖ = ∑' γ, f₀ γ := by
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact tsum_nonneg (fun γ => by dsimp only [f₀]; split <;> positivity)
    have hr := firstStepImageRemainder_norm_le Γ (1 : AddChar Γ ℂ) (by simp)
      f (c / 2) B L (by positivity) hB hL hs' hperiod x (hx j)
    rw [hnorm] at hr
    simp only [hrewrite, tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_comm (C * A)]
    exact hr.trans (mul_le_mul_of_nonneg_left hmass' (Real.exp_nonneg _))
  let major (γ : Γ) := ∑ j, ‖k j‖ * t j γ
  have hmaj : Summable major :=
    summable_sum (s := Finset.univ) fun j _ => (ht j).mul_left ‖k j‖
  have hle (γ : Γ) : (if γ = 0 then 0 else ‖∑ j, k j * F' j γ‖) ≤ major γ := by
    by_cases hz : γ = 0
    · simp [hz, major, t]
    · simpa only [major, t, hz, ite_false, norm_mul] using
        norm_sum_le Finset.univ (fun j => k j * F' j γ)
  have hsum := hmaj.of_nonneg_of_le
    (g := fun γ => if γ = 0 then 0 else ‖∑ j, k j * F' j γ‖)
    (fun γ => by split <;> positivity) hle
  refine (hsum.tsum_le_tsum hle hmaj).trans ?_
  change (∑' γ, ∑ j, ‖k j‖ * t j γ) ≤ _
  rw [Summable.tsum_finsetSum (fun j _ => (ht j).mul_left ‖k j‖), Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpair j) (norm_nonneg _)

/-- Expand the actual selected contraction product of a moving fast
BBF tree into period images, keeping the paired contraction order
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The retained determinant
can then be evaluated with the tree's chosen lifts. -/
theorem lastMode_movingSelectedTreeLines_hasSum
    {V : Type*} [Fintype V] [LinearOrder V]
    {T : RGTorusShape} {n t : V → ℕ} (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((S v).white j).val.1)
    {q r : ℕ} (rows columns : Fin q → Σ v, Fin (n v)) (h : ContractionHistory q r) :
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance S F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let line (i : Fin r) (γ : torusFirstStepModePeriodLattice T) :=
      ∑ l, K (col i).1 l (col i).2 *
        lastMode_movingFastPairImage T F z y (b (col i).1 l) (w (row i).1 (row i).2) γ
    HasSum (fun p : Fin r → torusFirstStepModePeriodLattice T => ∏ i, line i (p i))
      (contractionCovarianceProduct C h) := by
  classical
  intro row col C line
  let value (i : Fin r) := torusFirstTreesSelectedCovariance K
    (witnessMovingPhysicalPatchCovariance S F z y)
    ((firstTreePatchEnum n).symm (row i)) ((firstTreePatchEnum n).symm (col i))
  have hline (i : Fin r) : Summable (fun γ => ‖line i γ‖) ∧ HasSum (line i) (value i) :=
    lastMode_movingSelectedFastLine_hasSum S K F z y b w hb hw (row i) (col i)
  have hC : contractionCovarianceProduct C h = ∏ i, value i :=
    torusFirstStep_contractionCovarianceProduct_eq_selectedLines C h
  rw [hC]
  exact jetWick_split_product_hasSum line value (fun i => (hline i).1) (fun i => (hline i).2)

end TiltedIsing.Impl.Transfer
