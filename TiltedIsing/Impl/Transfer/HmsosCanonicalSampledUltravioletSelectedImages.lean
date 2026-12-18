-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletStencil
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTreeLines
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedImages
public import TiltedIsing.Impl.RG.FirstStepFamilyData
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.FirstStepFamilyEdges
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTreeLines
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletGram
import Mathlib.Tactic

/-! # Period images for selected columns of the moving ultraviolet covariance -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical

/-- One image of the actual moving fast contraction. This has the same
torus orientation conventions as the sampled site covariance. -/
@[expose] noncomputable def hmsosSampledUVPairImage (T : RGTorusShape)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : HexCoord) (g : torusFirstStepModePeriodLattice T) : ℂ :=
  torusFirstStepModeGauge y *
    hmsosSampledUVPlanarLine F z y (torusFirstStepModeCoordinates (w - b) + g.val)

private theorem sampledUVPairImage_hasSum (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F z x‖)) (b w : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let R := torusFirstStepModeCoordinates
    let C := hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
      (torusFirstStepBlackModeIndex T (R b : HexCoord ⧸ Γ))
      (torusFirstStepWhiteModeIndex T (R w : HexCoord ⧸ Γ))
    Summable (fun g => ‖hmsosSampledUVPairImage T F z y b w g‖) ∧
      HasSum (hmsosSampledUVPairImage T F z y b w) C := by
  intro Γ R C
  have hnorm (x : HexCoord) : ‖hmsosSampledUVPlanarLine F z y x‖ =
      ‖dressedSourceFastSpatialMatrixElement F z x‖ := by
    rw [hmsosSampledUVPlanarLine, norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm,
      inv_one, one_mul]
  have hs' : Summable (fun x => ‖hmsosSampledUVPlanarLine F z y x‖) := by
    simpa only [hnorm] using hs
  have he : Function.Injective (fun g : Γ => R (w - b) + g.val) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  have hn : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  refine ⟨by simpa only [hmsosSampledUVPairImage, norm_mul, Function.comp_def] using
      (hs'.comp_injective he).mul_left ‖torusFirstStepModeGauge y‖, ?_⟩
  have h := (sampledUVPlanarLine_hasSum_at_lift T y F z hs' (R b) (R w)).mul_left
    (torusFirstStepModeGauge y)
  change HasSum (fun g : Γ => torusFirstStepModeGauge y *
    hmsosSampledUVPlanarLine F z y (R (w - b) + g.val)) C
  rw [map_sub R]
  simpa only [← mul_assoc, mul_inv_cancel₀ hn, one_mul, C] using h

/-- The image at zero, with the selected planar column in the local gauge.
This algebraic identity applies to the moving multiplier, including when
the bare symbol vanishes at one of the sampled modes. -/
private theorem sampledUVSelected_zeroImage_term
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (wgt : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    {n t : ℕ} (S : SelectedPatchSupport n t) (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K = Matrix.diagonal (fun i => if S.patch i = none then 1 else
        (torusFirstStepModeGauge y)⁻¹ *
          (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹) *
      selectedPatchMatrix S wgt *
      Matrix.diagonal (fun j => if S.patch j = none then 1 else
        rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))))
    (a w : HexCoord) (l j : Fin n) :
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    K l j * hmsosSampledUVPairImage T F z y (S.black l + a) w 0 =
      ((τ (R w))⁻¹ * τ (R a) * torusFirstStepProjectedColumnPhase y S j) *
        (selectedPatchMatrix S wgt l j *
          dressedSourceFastSpatialMatrixElement F z (R (w - (S.black l + a)))) := by
  dsimp only
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  have hτ (x : HexCoord) : torusFirstStepOrientationCharacter y x ≠ 0 :=
    ((torusFirstStepOrientationCharacter y).val_isUnit _).ne_zero
  rw [hK]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hmsosSampledUVPairImage,
    hmsosSampledUVPlanarLine, AddSubgroup.coe_zero, add_zero, torusFirstStepProjectedColumnPhase,
    show honeycombOffset (2 : Fin 3) = 0 by rfl, sub_zero,
    torusFirstTrees_localGauge_eq_orientationCharacter y hy₀ (hy 1) (hy 2)]
  rw [map_sub, map_add, AddChar.map_sub_eq_div, AddChar.map_add_eq_mul]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  by_cases hl : S.patch l = none
  · by_cases hlj : l = j
    · subst j
      simp only [hl, ite_true, selectedPatchMatrix]
      ring
    · simp [hl, hlj, selectedPatchMatrix]
  · by_cases hsame : S.patch j = S.patch l
    · simp only [hl, hsame, ite_false, selectedPatchMatrix, ite_true]
      field_simp [hτ, hg]
    · simp [hl, hsame, selectedPatchMatrix]

/-- The sampled covariance of a regular projected canonical tuple is the
absolute sum of its moving planar images. Each image uses the whole
selected planar column in its explicit unit phase.
The lifts translate whole inputs, including the fat patch. Statement (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The fast covariance is
that of the same moving chart on both sides. The size condition is the
existing regular-chart bound. The result holds at every unit twist,
including twists with bare zeros. -/
theorem hmsosSampledUVProjectedSelected_images
    {Ξ : Type} [TopologicalSpace Ξ] (G : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ G.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F z x‖))
    (wgt : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * G.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : Fin (r + 1) → rgPeriodLattice T.basis)
    (i j : Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T wgt y)
    let b l := (S j.1).black l + (a j.1).val
    let w := (S i.1).white i.2 + (a i.1).val
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let image g := ∑ l, K j.1 l j.2 * hmsosSampledUVPairImage T F z y (b l) w g
    Summable (fun g => ‖image g‖) ∧
      HasSum image (torusFirstTreesSelectedCovariance K
        (hmsosSampledUVPatchCovariance ST y (sourceFastSetup F z))
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j)) ∧
      ∀ g : torusFirstStepModePeriodLattice T,
      image g = ((τ (R w + g.val))⁻¹ * τ (R (a j.1).val) *
        torusFirstStepProjectedColumnPhase y (S j.1) j.2) *
        ∑ l, selectedPatchMatrix (S j.1) wgt l j.2 *
          dressedSourceFastSpatialMatrixElement F z (R (w - b l) + g.val) := by
  intro n S ST K b w τ R image
  let h := fun l : Fin (n j.1) => sampledUVPairImage_hasSum T y F z hs (b l) w
  refine ⟨?_, ?_, ?_⟩
  · apply (summable_sum (fun l : Fin (n j.1) => fun _ =>
      (h l).1.mul_left ‖K j.1 l j.2‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro g
    simpa only [image, norm_mul] using (norm_sum_le Finset.univ (fun l =>
      K j.1 l j.2 * hmsosSampledUVPairImage T F z y (b l) w g))
  · have hsum := hasSum_sum (s := Finset.univ) (fun l : Fin (n j.1) => fun _ =>
      (h l).2.mul_left (K j.1 l j.2))
    convert hsum using 1
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    simp only [← smul_eq_mul]
    rw [torusFirstTrees_inputColumnMatrix_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [hmsosSampledUVPatchCovariance, Matrix.submatrix_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hb : (b l : HexCoord ⧸ rgPeriodLattice T.basis) = ((ST j.1).black l).val.1 :=
      quotientMk_add_period T _ (a j.1)
    have hw : (w : HexCoord ⧸ rgPeriodLattice T.basis) = ((ST i.1).white i.2).val.1 :=
      quotientMk_add_period T _ (a i.1)
    rw [← hb, ← hw, ← torusFirstStepModeQuotientEquiv_mk, ← torusFirstStepModeQuotientEquiv_mk]
    simp [torusFirstStepBlackModeIndex, torusFirstStepWhiteModeIndex,
      torusFirstStepTranslateEquiv, show honeycombOffset (2 : Fin 3) = 0 by rfl]
  · intro g
    have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small G T hT
      L M (p j.1) (hi j.1) (hsmall j.1) wgt y hy₀ (hy 1) (hy 2)
    let w' := w + R.symm g.val
    have hw' : R w' = R w + g.val := by
      simp only [w', map_add, AddEquiv.apply_symm_apply]
    have hdiff (l : Fin (n j.1)) : R (w' - b l) = R (w - b l) + g.val := by
      rw [map_sub, hw', map_sub]
      abel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have ht := sampledUVSelected_zeroImage_term T F z wgt y hy₀ hy
      (S j.1) (K j.1) hK (a j.1).val w' l j.2
    change K j.1 l j.2 * hmsosSampledUVPairImage T F z y (b l) w' 0 =
      ((τ (R w'))⁻¹ * τ (R (a j.1).val) * torusFirstStepProjectedColumnPhase y (S j.1) j.2) *
        (selectedPatchMatrix (S j.1) wgt l j.2 *
          dressedSourceFastSpatialMatrixElement F z (R (w' - b l))) at ht
    unfold hmsosSampledUVPairImage at ht ⊢
    have hdiff' := hdiff l
    dsimp only [R] at hdiff'
    simpa only [AddSubgroup.coe_zero, add_zero, hdiff l, hdiff', hw'] using ht

/-- The defect of one selected moving covariance entry on a short
coherent lift. The shortness condition applies only to the original rows
contributing to the selected column. The three-edge bound keeps the
constant independent of the patch size. The phases of the zero image
are those of `hmsosSampledUVProjectedSelected_images`.
Statement (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The decay and shape bounds fix
the winding rate and coefficient before the moving chart, torus, twist
and patch labels. The estimate is on the physical sampled covariance. -/
theorem hmsosSampledUVProjectedSelected_winding_of_uniformSpatialDecay
    {Ξ : Type} [TopologicalSpace Ξ] (G : RGAdmissible Ξ)
    (M₀ c : ℝ) (hM : 0 < M₀) (hc : 0 < c) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (T : RGTorusShape) (_hT : T ∈ G.tori)
        (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
        (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar),
        (∀ x : HexCoord, ‖dressedSourceFastSpatialMatrixElement F z x‖ ≤
          M₀ * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) →
      ∀ (wgt : LiquidHoneycombWeights) (y : Fin 3 → ℂ), y 0 = 1 → (∀ j, ‖y j‖ = 1) →
      ∀ {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
        (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
        (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
          (18 * G.shapeConstant)⁻¹ * (T.scale : ℝ)) →
      ∀ (a : Fin (r + 1) → rgPeriodLattice T.basis)
        (i j : Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1),
        let n v := (firstTreeCanonicalInputData L M (p v)).1
        let S v := (firstTreeCanonicalInputData L M (p v)).2.2
        let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
        let K v := rgTorusPatchMatrix (ST v)
          (torusEntropyPatches_actualBerezinPatchKernel T wgt y)
        let b l := (S j.1).black l + (a j.1).val
        let w := (S i.1).white i.2 + (a i.1).val
        let τ := torusFirstStepOrientationCharacter y
        let R := torusFirstStepModeCoordinates
        (∀ l, K j.1 l j.2 ≠ 0 →
          ‖rgIntegerDisplacement (R (w - b l))‖ ≤
            (T.scale : ℝ) / (24 * G.shapeConstant * Real.sqrt 2)) →
        ‖torusFirstTreesSelectedCovariance K
          (hmsosSampledUVPatchCovariance ST y (sourceFastSetup F z))
          ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) -
          ((τ (R w))⁻¹ * τ (R (a j.1).val) *
            torusFirstStepProjectedColumnPhase y (S j.1) j.2) *
            ∑ l, selectedPatchMatrix (S j.1) wgt l j.2 *
              dressedSourceFastSpatialMatrixElement F z (R (w - b l))‖ ≤
          C * Real.exp (-α * Real.sqrt (T.scale : ℝ)) := by
  obtain ⟨α, C, hα, hC, herr⟩ := sampledUVLiftedCovariance_short_of_decay G M₀ c hM hc
  refine ⟨α, 3 * C, hα, by positivity, ?_⟩
  intro T hT L M F z hdec wgt y hy₀ hy r p hi hsmall a i j n S ST K b w τ R hshort
  let Γ := torusFirstStepModePeriodLattice T
  let f l := hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
      (torusFirstStepBlackModeIndex T (R (b l) : HexCoord ⧸ Γ))
      (torusFirstStepWhiteModeIndex T (R w : HexCoord ⧸ Γ)) -
    hmsosSampledUVPairImage T F z y (b l) w 0
  let B := C * Real.exp (-α * Real.sqrt (T.scale : ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf (l) (hl : K j.1 l j.2 ≠ 0) : ‖f l‖ ≤ B := by
    let x := R w - R (b l)
    let phase := torusFirstStepModeGauge y * (τ x)⁻¹
    have hτ : τ x ≠ 0 := (τ.val_isUnit _).ne_zero
    have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
    have hg' : ‖torusFirstStepModeGauge y‖ = 1 := by
      unfold torusFirstStepModeGauge
      simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
    have hp : ‖phase‖ = 1 := by
      rw [show phase = _ from rfl, norm_mul, hg', norm_inv,
        torusFirstStepOrientationCharacter_norm, inv_one, mul_one]
    have hf' : f l = phase * (hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z)
        (R (b l)) (R w) - dressedSourceFastSpatialMatrixElement F z x) := by
      dsimp only [f]
      rw [hmsosSampledUVPairImage, hmsosSampledUVPlanarLine, AddSubgroup.coe_zero, add_zero,
        map_sub R]
      change _ = phase * ((τ x * (torusFirstStepModeGauge y)⁻¹) * _ - _)
      rw [mul_sub, ← mul_assoc phase]
      have hcancel : phase * (τ x * (torusFirstStepModeGauge y)⁻¹) = 1 := by
        dsimp only [phase]
        field_simp
      rw [hcancel, one_mul]
      dsimp only [phase, x, τ]
      rw [mul_assoc]
    rw [hf', norm_mul, hp, one_mul]
    apply herr F z hdec T hT y _ _
    simpa only [map_sub R] using hshort l hl
  have hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F z x‖) := by
    obtain ⟨κ, B', hκ, _, H⟩ := sampledUVPlanarLine_weightedMass_of_spatialDecay M₀ c hM hc
    have H' := (H F z hdec y).1
    apply H'.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    simp only [hmsosSampledUVPlanarLine, norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm,
      inv_one, one_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  obtain ⟨_, hsum, himage⟩ :=
    hmsosSampledUVProjectedSelected_images G T hT L M F z hs wgt y hy₀ hy p hi hsmall a i j
  have hzero := himage 0
  simp only [AddSubgroup.coe_zero, add_zero] at hzero
  have htotal := hsum.tsum_eq
  have hdist (l : Fin (n j.1)) := (sampledUVPairImage_hasSum T y F z hs (b l) w).2
  have hr := (hasSum_sum (s := Finset.univ) (fun l : Fin (n j.1) => fun _ =>
    (hdist l).mul_left (K j.1 l j.2))).tsum_eq
  change _ = ∑ l, _ at hr
  rw [htotal] at hr
  rw [← hzero, hr]
  change ‖(∑ l, K j.1 l j.2 * hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
      (torusFirstStepBlackModeIndex T (R (b l) : HexCoord ⧸ Γ))
      (torusFirstStepWhiteModeIndex T (R w : HexCoord ⧸ Γ))) -
    ∑ l, K j.1 l j.2 * hmsosSampledUVPairImage T F z y (b l) w 0‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  let f' l := if K j.1 l j.2 = 0 then 0 else f l
  have hnorm (l : Fin (n j.1)) : ‖f' l‖ ≤ B := by
    by_cases hl : K j.1 l j.2 = 0
    · simpa [f', hl] using hB
    · simpa [f', hl] using hf l hl
  have he : (∑ l, K j.1 l j.2 * f l) = ∑ l, K j.1 l j.2 • f' l := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : K j.1 l j.2 = 0 <;> simp [f', hl, smul_eq_mul]
  change ‖∑ l, K j.1 l j.2 * f l‖ ≤ _
  rw [he, mul_assoc]
  exact torusFirstTrees_fatPatchColumn_norm_le (ST j.1) wgt y hy f' B hB hnorm j.2

/-- The absolute image row of a regular selected moving column has the
same weighted mass cap as the bulk fast family. The whole column is
summed before taking norms. This uses the physical centre of the selected
column for every image. The constant is the common row cap, chosen before
the weight, torus, patch and twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVProjectedSelected_imageMass_le
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {C : FirstStepFamilyConstants}
    (G : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ G.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (data : FirstStepFamilyData ι C) (m : ι)
    (hfast : ∀ x, data.covariance.kernel m x = dressedSourceFastSpatialMatrixElement F z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * G.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : Fin (r + 1) → rgPeriodLattice T.basis)
    (i j : Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1) :
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T data.weights y)
    let b l := (S j.1).black l + (a j.1).val
    let w := (S i.1).white i.2 + (a i.1).val
    let R := torusFirstStepModeCoordinates
    let x := (firstTreePatchBlackPosition (S j.1) j.2).1 -
      (selectedPatchFourierCoord (-w) + R (a j.1).val)
    let image g := ∑ l, K j.1 l j.2 * hmsosSampledUVPairImage T F z y (b l) w g
    let row (g : torusFirstStepModePeriodLattice T) :=
      firstIntegrationTreeSpatialWeight C.rowExponent (x + g.val) * ‖image g‖
    Summable row ∧ (∑' g, row g) ≤ C.rowMass := by
  intro S ST K b w R x image row
  let Γ := torusFirstStepModePeriodLattice T
  let f (u : HexCoord) := firstIntegrationTreeSpatialWeight C.rowExponent u * data.envelope u
  have he : Function.Injective (fun g : Γ => x + g.val) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  have hf : Summable (fun g : Γ => f (x + g.val)) := data.envelope_summable.comp_injective he
  have hs : Summable (fun u => ‖dressedSourceFastSpatialMatrixElement F z u‖) := by
    apply data.envelope_summable.of_nonneg_of_le (fun u => norm_nonneg _)
    intro u
    rw [← hfast]
    have hW : 1 ≤ firstIntegrationTreeSpatialWeight C.rowExponent u :=
      Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))
    exact (data.ordinary_le m u).trans (le_mul_of_one_le_left (data.envelope_nonneg u) hW)
  obtain ⟨_, _, himage⟩ := hmsosSampledUVProjectedSelected_images G T hT L M F z hs
    data.weights y hy₀ hy p hi hsmall a i j
  have hrow (g : Γ) : row g ≤ f (x + g.val) := by
    let u := selectedPatchFourierCoord (-w) + R (a j.1).val - g.val
    have hdisp (l) : R (w - b l) + g.val =
        selectedPatchFourierCoord (-(S j.1).black l) - u := by
      dsimp only [u, b]
      rw [← selectedPatchFourierCoord_sub_eq_mode]
      ext <;> simp [selectedPatchFourierCoord, R, torusFirstStepModeCoordinates] <;> omega
    have hphase : ‖((torusFirstStepOrientationCharacter y) (R w + g.val))⁻¹ *
        (torusFirstStepOrientationCharacter y) (R (a j.1).val) *
        torusFirstStepProjectedColumnPhase y (S j.1) j.2‖ = 1 := by
      simp only [norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm,
        torusFirstStepProjectedColumnPhase_norm, inv_one, one_mul]
    have hx : (firstTreePatchBlackPosition (S j.1) j.2).1 - u = x + g.val := by
      dsimp only [u, x]
      abel
    change firstIntegrationTreeSpatialWeight C.rowExponent _ * ‖image g‖ ≤ _
    have heq := himage g
    change image g = _ at heq
    rw [heq, norm_mul, hphase, one_mul]
    change firstIntegrationTreeSpatialWeight C.rowExponent (x + g.val) *
      ‖∑ l, selectedPatchMatrix (S j.1) data.weights l j.2 *
        dressedSourceFastSpatialMatrixElement F z (R (w - b l) + g.val)‖ ≤ _
    simp only [hdisp, ← hfast, ← firstStepFamilyPatchForm_covariance]
    exact mul_le_mul_of_nonneg_left ((firstStepFamilyPatchCovariance_majorant
      (S j.1) data m j.2 u).trans_eq (congrArg data.envelope hx)) (Real.exp_pos _).le
  have hsum := hf.of_nonneg_of_le (fun _ => by dsimp [row, firstIntegrationTreeSpatialWeight]; positivity)
    hrow
  exact ⟨hsum, (hsum.tsum_le_tsum hrow hf).trans
    ((tsum_comp_le_tsum_of_inj data.envelope_summable
      (fun u => mul_nonneg (Real.exp_pos _).le (data.envelope_nonneg u)) he).trans data.envelope_mass)⟩

end TiltedIsing.Impl.Transfer

end
