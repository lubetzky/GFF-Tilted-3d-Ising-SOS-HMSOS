-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBlocks
import Mathlib.Tactic

/-! # Reserved selected lines and the native planar patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge MeasureTheory Matrix Weak51
open scoped InnerProductSpace ENNReal

/-- Relax the selected lines with a separate majorizing matrix. The residual
integral retains its native covariance and the entire patch determinant. -/
theorem vacuumPlanar_historyMass_mul_patch_le_of_selectedMajorant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q r : ℕ}
    (b w : Fin q → Fin (r+1)) (C A L : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ i j, w i ≠ w j → A i j = 0)
    (hrows : ∀ i, ∑ j, ‖A i j‖ ^ 2 ≤ 3)
    (U W : Fin q → H) (hGram : ∀ i j, (C * A) i j = ⟪U i, W j⟫_ℂ)
    (u v : Fin q → ℝ) (hu : ∀ i, max 1 ‖U i‖ ≤ u i) (hv : ∀ j, max 1 ‖W j‖ ≤ v j) :
    (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList b w,
        ‖contractionCovarianceProduct L h‖ * ‖outerResidualIntegral S b w h C‖) * ‖A.det‖ ≤
      firstTreeEndpointSum b w L * (((∏ i, u i) * ∏ j, v j) * Real.exp (2 * r)) := by
  classical
  let cap := ((∏ i, u i) * ∏ j, v j) * Real.exp (2 * r)
  have hcap : 0 ≤ cap := mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ => zero_le_one.trans ((le_max_left _ _).trans (hu i)))
    (Finset.prod_nonneg fun j _ => zero_le_one.trans ((le_max_left _ _).trans (hv j))))
    (Real.exp_nonneg _)
  unfold firstTreeEndpointSum
  change _ ≤ _ * cap
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S hS
  have hr := wickSpanningTrees_toList_length S hS
  calc
    _ ≤ ∑ h ∈ compatibleContractionHistories S.toList b w,
        ‖contractionCovarianceProduct L h‖ * cap := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro h _
      obtain ⟨e, he⟩ := vacuumPlanar_exists_residualEquiv (vacuumPlanar_history_length_le h)
        (contractionResidualBlack h)
      obtain ⟨f, hf⟩ := vacuumPlanar_exists_residualEquiv (vacuumPlanar_history_length_le h)
        (contractionResidualWhite h)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hmass := vacuumPlanar_residualIntegral_mul_patch_le_of_selectedRowMass
        S b w C A h e f he hf hA U W hGram u v hu hv 3 (fun l => hrows (f (.inr l)))
      rw [hr] at hmass
      simpa only [cap, show (1 + 3 : ℝ) * r / 2 = 2 * r by ring] using hmass
    _ = firstTreeHistoryNormSum S.toList b w L * cap := by rw [firstTreeHistoryNormSum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (firstTreeHistoryNormSum_le S.toList b w L) hcap

/-- Apply the native patch bound while putting the spatial weight on
the selected propagators of the same compatible history. -/
theorem vacuumPlanar_absorbedHistoryMass_of_selectedWeight
    {C₀ : FirstStepFamilyConstants} {q r : ℕ} {n t : Fin (r+1) → ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (cutoff : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (P : ∀ v, SelectedPatchSupport (n v) (t v))
    (white black : Fin q ≃ Σ v, Fin (n v)) (M : ℝ) (hM : 0 ≤ M)
    (weight : HexCoord → ℝ) :
    let g w := physicalTorusUVLocalCorrection (sourceFastSetup F z) O cutoff w
    let μ : Measure (ℝ × ℝ) := volume.prod volume
    let vb (i : Fin q) := (white i).1
    let vw (j : Fin q) := (black j).1
    let x (i : Fin q) := torusFirstStepModeCoordinates ((P (vb i)).white (white i).2)
    let y (j : Fin q) := torusFirstStepModeCoordinates ((P (vw j)).black (black j).2)
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => physicalVacuumNativeLatticeRow F z O cutoff (x i - y j)
    let K : Matrix (Fin q) (Fin q) ℂ := fun i j => (weight (x i - y j) : ℂ) * C i j
    let L := Real.sqrt (1 + u ^ 2 + 2 * M)
    let R (j : Fin q) := Real.sqrt ((max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖) ^ 2 + 18 * M)
    (∀ w, Integrable (g w) μ) →
    (∀ w, ((2 * Real.pi) ^ 2)⁻¹ * (∫ q, ‖g w q‖ ∂μ) ≤ M) →
    (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList vb vw,
        ‖contractionCovarianceProduct K h‖ * ‖outerResidualIntegral S vb vw h C‖) *
      (∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖) ≤
      firstTreeEndpointSum vb vw K * (((∏ _i : Fin q, L) * ∏ j, R j) * Real.exp (2 * r)) := by
  classical
  intro g μ vb vw x y C K L R hg hmass
  obtain ⟨U,hU,hRR⟩ := vacuumPlanar_absorbedPatch_gram_of_localMass F z O cutoff D hD u W B hGram
    M hM hg hmass
  choose U' hinner hU' using (fun v => hRR (P v))
  let A₀ := vacuumPlanarBlockPatch P D.weights
  let C₀' : Matrix (Σ v, Fin (n v)) (Σ v, Fin (n v)) ℂ :=
    fun i j => physicalVacuumNativeLatticeRow F z O cutoff
      (torusFirstStepModeCoordinates ((P i.1).white i.2) -
        torusFirstStepModeCoordinates ((P j.1).black j.2))
  let A : Matrix (Fin q) (Fin q) ℂ := A₀.submatrix black black
  have hA (i j : Fin q) (hij : vw i ≠ vw j) : A i j = 0 := by
    simp only [A, A₀, Matrix.submatrix_apply, vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply]
    exact dite_eq_right (show (black i).1 ≠ (black j).1 from hij)
  have hrows (i : Fin q) : ∑ j, ‖A i j‖ ^ 2 ≤ 3 := by
    rw [show (∑ j, ‖A i j‖ ^ 2) = ∑ j, ‖A₀ (black i) j‖ ^ 2 from
      black.sum_comp (fun j => ‖A₀ (black i) j‖ ^ 2)]
    exact vacuumPlanarBlockPatch_row_sq_le P D.weights (black i)
  have hdet : ‖A.det‖ = ∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖ := by
    rw [show A.det = A₀.det from Matrix.det_submatrix_equiv_self _ _,
      vacuumPlanarBlockPatch_det, norm_prod]
  let U₁ (i : Fin q) := U ((P (vb i)).white (white i).2)
  let U₂ (j : Fin q) := U' (vw j) (black j).2
  have hCA : C * A = (C₀' * A₀).submatrix white black := by
    change C₀'.submatrix white black * A₀.submatrix black black = _
    rw [Matrix.submatrix_mul_equiv]
  have hi (i j : Fin q) : (C * A) i j = ⟪U₁ i, U₂ j⟫_ℂ := by
    rw [hCA, Matrix.submatrix_apply]
    change (C₀' * vacuumPlanarBlockPatch P D.weights) (white i) ⟨(black j).1,(black j).2⟩ = _
    rw [vacuumPlanarBlockPatch_mul_apply]
    exact hinner (vw j) ((P (vb i)).white (white i).2) (black j).2
  have hcap₁ (i : Fin q) : max 1 ‖U₁ i‖ ≤ L := by
    have hp : 0 ≤ 1 + u ^ 2 + 2 * M := by positivity
    exact max_le ((Real.le_sqrt (by norm_num) hp).mpr (by nlinarith [sq_nonneg u]))
      ((Real.le_sqrt (norm_nonneg _) hp).mpr (hU _))
  have hcap₂ (j : Fin q) : max 1 ‖U₂ j‖ ≤ R j := by
    let a := max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖
    have ha : 1 ≤ a := le_max_left _ _
    have hp : 0 ≤ a ^ 2 + 18 * M := by positivity
    exact max_le ((Real.le_sqrt (by norm_num) hp).mpr (by nlinarith))
      ((Real.le_sqrt (norm_nonneg _) hp).mpr (hU' (vw j) (black j).2))
  rw [← hdet]
  exact vacuumPlanar_historyMass_mul_patch_le_of_selectedMajorant vb vw C A K hA hrows U₁ U₂ hi _ _ hcap₁ hcap₂

/-- Bound the planar patch history sum by support trees with the
weight attached to each selected line. -/
theorem vacuumPlanar_absorbedHistoryMass_le_supportProducts_of_selectedWeight
    {C₀ : FirstStepFamilyConstants} {q r : ℕ} {n t : Fin (r+1) → ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (cutoff : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (P : ∀ v, SelectedPatchSupport (n v) (t v)) (white black : Fin q ≃ Σ v, Fin (n v))
    (support : Fin (r+1) → Finset HexVertex)
    (hwhite : ∀ v i, whiteVertex ((P v).white i) ∈ support v)
    (hblack : ∀ v i, blackVertex ((P v).black i) ∈ support v) (M : ℝ) (hM : 0 ≤ M)
    (weight : HexCoord → ℝ) :
    let g w := physicalTorusUVLocalCorrection (sourceFastSetup F z) O cutoff w
    let μ : Measure (ℝ × ℝ) := volume.prod volume
    let f := physicalVacuumNativeLatticeRow F z O cutoff
    let vb (i : Fin q) := (white i).1
    let vw (j : Fin q) := (black j).1
    let x (i : Fin q) := torusFirstStepModeCoordinates ((P (vb i)).white (white i).2)
    let y (j : Fin q) := torusFirstStepModeCoordinates ((P (vw j)).black (black j).2)
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => f (x i - y j)
    let fw (d : HexCoord) := (weight d : ℂ) * f d
    let K : Matrix (Fin q) (Fin q) ℂ := fun i j => fw (x i - y j)
    let L := Real.sqrt (1 + u ^ 2 + 2 * M)
    let R (j : Fin q) := Real.sqrt ((max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖) ^ 2 + 18 * M)
    (∀ w, Integrable (g w) μ) →
    (∀ w, ((2 * Real.pi) ^ 2)⁻¹ * (∫ q, ‖g w q‖ ∂μ) ≤ M) →
    ENNReal.ofReal ((∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList vb vw,
        ‖contractionCovarianceProduct K h‖ * ‖outerResidualIntegral S vb vw h C‖) *
      (∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖)) ≤
      ENNReal.ofReal ((∏ _i : Fin q, L) * ∏ j, R j) *
        ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine fw)
            (support (firstTreeLabelledParent S j)) (support j.succ) := by
  classical
  intro g μ f vb vw x y C fw K L R hg hmass
  let k (a b : HexVertex) : ℝ≥0∞ :=
    ENNReal.ofReal ‖fw (torusFirstStepModeCoordinates a.1 - torusFirstStepModeCoordinates b.1)‖ +
      ENNReal.ofReal ‖fw (torusFirstStepModeCoordinates b.1 - torusFirstStepModeCoordinates a.1)‖
  let w (i : Fin q) := whiteVertex ((P (vb i)).white (white i).2)
  let b (j : Fin q) := blackVertex ((P (vw j)).black (black j).2)
  have hiw : Function.Injective (fun i => (vb i,w i)) := by
    intro i j h
    apply white.injective
    rcases hi : white i with ⟨a,i'⟩
    rcases hj : white j with ⟨d,j'⟩
    have had : a = d := by simpa only [vb, hi, hj] using congrArg Prod.fst h
    subst d
    have hsite : (P (white i).1).white (white i).2 = (P (white j).1).white (white j).2 :=
      congrArg (fun p : Fin (r+1) × HexVertex => p.2.1) h
    rw [hi, hj] at hsite
    exact congrArg (Sigma.mk a) ((P a).white_injective hsite)
  have hib : Function.Injective (fun j => (vw j,b j)) := by
    intro i j h
    apply black.injective
    rcases hi : black i with ⟨a,i'⟩
    rcases hj : black j with ⟨d,j'⟩
    have had : a = d := by simpa only [vw, hi, hj] using congrArg Prod.fst h
    subst d
    have hsite : (P (black i).1).black (black i).2 = (P (black j).1).black (black j).2 :=
      congrArg (fun p : Fin (r+1) × HexVertex => p.2.1) h
    rw [hi, hj] at hsite
    exact congrArg (Sigma.mk a) ((P a).black_injective hsite)
  have htree := firstTreeEndpointSum_le_supportProducts vb vw K w b support k (fun _ _ => add_comm _ _)
    hiw hib (fun i => hwhite _ _) (fun i => hblack _ _) (fun _ _ => le_add_of_nonneg_right bot_le)
  have hhist := vacuumPlanar_absorbedHistoryMass_of_selectedWeight
    F z O cutoff D hD u W B hGram P white black M hM weight hg hmass
  apply (ENNReal.ofReal_le_ofReal hhist).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg vb vw K),
    ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))]
  refine (mul_le_mul_of_nonneg_right htree bot_le).trans_eq ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have hscale : vacuumPlanarAbsorbedLine fw = fun a b => ENNReal.ofReal (Real.exp 2) * (2 * k a b) := by
    funext a b
    change (2 * ENNReal.ofReal (Real.exp 2)) * k a b = _
    ac_rfl
  rw [hscale]
  simp_rw [firstTreeSupportEdge_smul (ENNReal.ofReal (Real.exp 2)) (fun a b => 2 * k a b)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (r : ℝ) 2, mul_comm]

end TiltedIsing.Impl.RG.Packet3

