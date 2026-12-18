-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootedMass
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchSupport
public import TiltedIsing.Impl.RG.TorusFirstStepSignedColourSwap
import Mathlib.Tactic

/-! # Selected fast rows for the sampled ultraviolet source expansion -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical ENNReal

/-- The moving fast convolution at a physical quotient displacement, in
the original torus site gauge with the common white phase factored out
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVFastValue
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (q : HexCoord ⧸ rgPeriodLattice T.basis) : ℂ :=
  let n := torusFirstStepSiteCount T
  let I := torusFirstStepCharacterModeIndex T
  (n : ℂ)⁻¹ * ∑ i : Fin n, movingFastCovarianceSymbol P (hmsosStoppedMomentum T y i) *
    I.symm i (-torusFirstStepModeQuotientEquiv T q)

/-- The sampled Berezin pair gives the physical convolution in the same
site coordinates used by the quotient patch stencils. -/
theorem hmsosSampledUVSiteCovariance_eq_fastValue
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (b w : HexCoord ⧸ rgPeriodLattice T.basis) :
    hmsosSampledUVSiteCovariance T y P
        ((rgBerezinCoordinateIndex T).symm b) ((rgBerezinCoordinateIndex T).symm w) =
      torusFirstStepModeGauge y * hmsosSampledUVFastValue T y P (w - b) := by
  let e := torusFirstStepModeQuotientEquiv T
  have hb : torusFirstStepBlackModeIndex T (e b) = (rgBerezinCoordinateIndex T).symm b := by
    simp [torusFirstStepBlackModeIndex, e]
  have hw : torusFirstStepWhiteModeIndex T (e w) = (rgBerezinCoordinateIndex T).symm w := by
    simp [torusFirstStepWhiteModeIndex, torusFirstStepTranslateEquiv, e,
      show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl]
  rw [← hb, ← hw, hmsosSampledUVSiteCovariance_eq_fourier]
  simp [hmsosSampledUVFastValue, e, neg_sub]

/-- Reindex the sampled fast matrix on the original quotient sites of each
chart. The signed fast-colour swap puts the white sites in the row index
and the black sites in the column index, which transposes the original
matrix. Repeated sites on distinct input words keep their separate
labels (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVPatchCovariance
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    {T : RGTorusShape} (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup) :
    Matrix (Fin (Fintype.card (Σ i, Fin (n i))))
      (Fin (Fintype.card (Σ i, Fin (n i)))) ℂ :=
  (hmsosSampledUVSiteCovariance T y P).transpose.submatrix
    (fun i => let v := firstTreePatchEnum n i
              (rgBerezinCoordinateIndex T).symm ((S v.1).white v.2).val.1)
    (fun i => let v := firstTreePatchEnum n i
              (rgBerezinCoordinateIndex T).symm ((S v.1).black v.2).val.1)

/-- The patch covariance is the exact transport of the moving sampled
cumulant under the signed fast-colour swap and physical site indexing.
The external algebra, including its vacuum coordinate, is fixed
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPatchCumulant_eq
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    {T : RGTorusShape} (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (X : V → GaussianExternalAlgebra (Fintype.card (Σ i, Fin (n i))) d) :
    let white i :=
      let v := firstTreePatchEnum n i
      (rgBerezinCoordinateIndex T).symm ((S v.1).white v.2).val.1
    let black i :=
      let v := firstTreePatchEnum n i
      (rgBerezinCoordinateIndex T).symm ((S v.1).black v.2).val.1
    let L := gaussianExternalGeneratorMap (d := d) white black
    let swap := (torusFirstStepSignedColourSwap (torusFirstStepSiteCount T)).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P)
      (fun i => ExteriorAlgebra.map swap (ExteriorAlgebra.map L (X i))) =
      gaussianCovarianceJointCumulant (hmsosSampledUVPatchCovariance S y P) X := by
  intro white black L swap
  exact (torusFirstStep_signedColourSwap_cumulant (hmsosSampledUVSiteCovariance T y P)
    (fun i => ExteriorAlgebra.map L (X i))).trans
      (gaussianCovarianceJointCumulant_naturality _ white black X)

/-- An actual selected column uses the same three-direction stencil
as the fixed first-step chart, with the moving sampled covariance.
An ordinary column, including the free-source column, is the identity
case. The proof includes every unit twist (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedCovariance_le_stencil
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    {T : RGTorusShape} (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (P : PhysicalDispersionSetup) (a : ℝ) (i j : Σ v, Fin (n v)) :
    let Γ := rgPeriodLattice T.basis
    let x := ((S i.1).white i.2).val
    let z := torusFirstTreesFatColumnSite (S j.1) j.2
    let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K
      (hmsosSampledUVPatchCovariance S y P) ((firstTreePatchEnum n).symm i)
      ((firstTreePatchEnum n).symm j)‖ *
        Real.exp (a * torusFirstTreesQuotientEdgeCost Γ x.1 z.1)) ≤
      torusFirstTreesStencilEdge Γ a (hmsosSampledUVFastValue T y P) x z := by
  intro Γ x z K
  let g := hmsosSampledUVFastValue T y P
  let f := hmsosSampledUVPatchCovariance S y P ((firstTreePatchEnum n).symm i)
  have hlocal := torusFirstTrees_inputColumnMatrix_sum K f j.1 j.2
  simp only [smul_eq_mul] at hlocal
  have he :
      torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance S y P)
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) =
      torusFirstStepModeGauge y * ∑ k, K j.1 k j.2 * g (x.1 - ((S j.1).black k).val.1) := by
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * f k) = _
    rw [hlocal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [f, hmsosSampledUVPatchCovariance, Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [(firstTreePatchEnum n).apply_symm_apply i,
      (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩,
      hmsosSampledUVSiteCovariance_eq_fastValue]
    exact mul_left_comm _ _ _
  have hz : z.1 = torusFirstTreesFatColumnCentre (S j.1) j.2 := by
    dsimp [z, torusFirstTreesFatColumnSite, torusFirstTreesFatColumnCentre]
    split <;> rfl
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  rw [he, norm_mul, hg, one_mul, mul_comm]
  exact torusFirstTrees_selectedContraction_le_stencilEdge (S j.1) w y hy g a x z j.2 hz

/-- The same contraction estimate at the actual selected chart labels.
This supplies the fast-line premise of the source-marked support-tree
bound on both the ordinary and selected ends (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPhysicalPatch_le_stencil
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (a b : V → ℝ) (Q : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (Q v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (Q v)).white : Set HexCoord))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (P : PhysicalDispersionSetup) (s : ℝ)
    (x z : FirstTreePatchLabel n) (hx : x.2 = true) (hz : z.2 = false) :
    let Γ := rgPeriodLattice T.basis
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (Q v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let u := torusFirstTreesSelectedSite Γ S x
    let v := torusFirstTreesSelectedSite Γ S z
    ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance ST y P)
      ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm z.1)‖ *
        Real.exp (s * torusFirstTreesQuotientEdgeCost Γ u.1 v.1)) ≤
      torusFirstTreesStencilEdge Γ s (hmsosSampledUVFastValue T y P) u v := by
  intro Γ ST K u v
  have hu : u = ((ST x.1.1).white x.1.2).val := by
    dsimp only [u, torusFirstTreesSelectedSite, firstTreePatchLabelPosition]
    simp only [hx, ite_true]
    simp [Γ, firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
      selectedPatchFourierCoord, whiteVertex, ST, torusEntropyPatches_quotientPatchSupport]
  have hv : v = torusFirstTreesFatColumnSite (ST z.1.1) z.1.2 := by
    dsimp only [v, torusFirstTreesSelectedSite, firstTreePatchLabelPosition,
      torusFirstTreesFatColumnSite]
    simp only [hz, Bool.false_eq_true, ite_false]
    have hp : (ST z.1.1).patch z.1.2 = (S z.1.1).patch z.1.2 := rfl
    rw [hp]
    by_cases h : (S z.1.1).patch z.1.2 = none
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchVertexEquiv,
        selectedPatchFourierCoord, blackVertex, ST, torusEntropyPatches_quotientPatchSupport]
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchWhitePosition,
        firstTreePatchVertexEquiv, selectedPatchFourierCoord, whiteVertex, ST,
        torusEntropyPatches_quotientPatchSupport]
  rw [hu, hv]
  exact hmsosSampledUVSelectedCovariance_le_stencil ST w y hy P s x.1 z.1

private theorem sampledUVFastValue_norm_eq_periodized
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (q : HexCoord ⧸ rgPeriodLattice T.basis) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    ‖hmsosSampledUVFastValue T y (sourceFastSetup F z) q‖ =
      ‖infraredTwistedPeriodization Γ (τ⁻¹.compAddMonoidHom Γ.subtype)
        (dressedSourceFastSpatialMatrixElement F z) (torusFirstStepModeQuotientEquiv T q)‖ := by
  intro Γ τ
  let p := torusFirstStepModeQuotientEquiv T q
  let x := infraredTorusImageEquiv Γ (p, 0)
  have hx : (x : HexCoord ⧸ Γ) = p - 0 := by
    rw [sub_zero]
    exact infraredTorusImageEquiv_quotient Γ p 0
  have h := hmsosSampledUVSiteCovariance_eq_localImage T y F z 0 p x hx
  have he :
      hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
        (torusFirstStepBlackModeIndex T 0) (torusFirstStepWhiteModeIndex T p) =
      torusFirstStepModeGauge y * hmsosSampledUVFastValue T y (sourceFastSetup F z) q := by
    rw [hmsosSampledUVSiteCovariance_eq_fourier]
    simp [hmsosSampledUVFastValue, p]
  dsimp only at h
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  rw [he, mul_assoc, ← mul_assoc (torusFirstStepModeGauge y)⁻¹, inv_mul_cancel₀ hg, one_mul] at h
  have hr := congrArg norm h
  rw [norm_mul, torusFirstStepOrientationCharacter_norm, one_mul] at hr
  refine hr.trans ?_
  congr 1
  unfold firstStepTwistedImageSum infraredTwistedPeriodization
  apply tsum_congr
  intro γ
  rw [infraredTorusImageEquiv_add]

/-- The summed row for the actual selected fast contractions is uniform
on the compact family's weighted envelope. The radius can be selected
before the weight, torus, source support and twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVStencil_row_le
    {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (m : ι)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel m x = dressedSourceFastSpatialMatrixElement F z x)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a : ℝ) (ha : 0 ≤ a) (hCa : a ≤ C.rowExponent)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' v, torusFirstTreesStencilEdge (rgPeriodLattice T.basis) a
      (hmsosSampledUVFastValue T y (sourceFastSetup F z)) x v) ≤
      12 * ENNReal.ofReal (Real.exp (a * Real.sqrt 2) * C.rowMass) := by
  let Γ := rgPeriodLattice T.basis
  let Γ' := torusFirstStepModePeriodLattice T
  let e := torusFirstStepModeQuotientEquiv T
  let τ := torusFirstStepOrientationCharacter y
  let f := dressedSourceFastSpatialMatrixElement F z
  let g := hmsosSampledUVFastValue T y (sourceFastSetup F z)
  let v := infraredTwistedPeriodization Γ' (τ⁻¹.compAddMonoidHom Γ'.subtype) f
  have hphase (γ : Γ') : ‖τ⁻¹.compAddMonoidHom Γ'.subtype γ‖ = 1 :=
    torusFirstStepOrientationCharacter_norm y (-γ.val)
  have hweight (x : HexCoord) :
      firstIntegrationSpatialWeight a x * ‖f x‖ ≤
        firstIntegrationTreeSpatialWeight C.rowExponent x * K.envelope x := by
    apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
    · apply Real.exp_le_exp.mpr
      have hx := momentumNorm_nonneg (x.1, x.2)
      have hs := Real.sqrt_le_sqrt (show momentumNorm (x.1, x.2) ≤
          1 + momentumNorm (x.1, x.2) by linarith)
      exact mul_le_mul hCa hs (Real.sqrt_nonneg _) C.rowExponent_pos.le
    · dsimp only [f]
      rw [← hfast]
      exact K.ordinary_le m x
  have hf : Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖) :=
    K.envelope_summable.of_nonneg_of_le
      (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hweight
  have hmass : firstStepPlanarWeightedNorm a f ≤ C.rowMass :=
    (hf.tsum_le_tsum hweight K.envelope_summable).trans K.envelope_mass
  have hnorm : firstStepTorusWeightedNorm Γ a g = firstStepTorusWeightedNorm Γ' a v := by
    unfold firstStepTorusWeightedNorm
    rw [← e.toEquiv.sum_comp
      (fun q => Real.exp (a * Real.sqrt (infraredTorusDistance Γ' q)) * ‖v q‖)]
    apply Finset.sum_congr rfl
    intro q _
    change _ = Real.exp (a * Real.sqrt (infraredTorusDistance Γ' (e q))) * ‖v (e q)‖
    rw [torusFirstStep_modeDistance_eq T q, sampledUVFastValue_norm_eq_periodized T y F z q]
  apply (torusFirstTrees_stencilEdge_row_le Γ a ha g x).trans
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left
      ((torusFirstStep_twistedKernel_weightedNorms Γ' _ hphase a ha f hf).trans hmass)
      (Real.exp_pos _).le)) bot_le

end TiltedIsing.Impl.Transfer

end
