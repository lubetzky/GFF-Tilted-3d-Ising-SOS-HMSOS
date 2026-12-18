-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTreeMinor
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalSelectedCovariance
public import TiltedIsing.Impl.RG.FirstStepFamilyPatch
public import TiltedIsing.Impl.RG.TorusFirstStepImageForest
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchGram
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchColumns

/-! # Periodization of actual selected BBF contraction lines -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Identify the physical periods with their reflected Fourier-coordinate
periods. The physical side is the index used by the rooted lift equivalence. -/
@[expose] noncomputable def torusFirstStep_periodModeEquiv (T : RGTorusShape) :
    rgPeriodLattice T.basis ≃+ torusFirstStepModePeriodLattice T :=
  torusFirstStepModeCoordinates.addSubgroupMap (rgPeriodLattice T.basis)

/-- A fast line with its boundary-character image factor is exactly the
zero image of its two shifted endpoints in the local gauge. The sign of
the relative lift follows the orientation from black column to white row. -/
theorem torusFirstStep_fastPairImage_eq_principal_at_lifts
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (b w : HexCoord) (pb pw : rgPeriodLattice T.basis) :
    torusFirstStepFastPairImage T D y b w (torusFirstStep_periodModeEquiv T (pw - pb)) =
      torusFirstStepFastPairImage T D y (b + pb.val) (w + pw.val) 0 := by
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  have hd : R (w - b) + R (pw.val - pb.val) =
      R ((w + pw.val) - (b + pb.val)) := by
    rw [← map_add]
    congr 1
    abel
  change ((τ (R w))⁻¹ * (torusFirstStepModeGauge y * τ (R b))) *
    (τ⁻¹ (R (pw.val - pb.val)) *
      firstIntegrationFastKernel D.cutoff (R (w - b) + R (pw.val - pb.val))) = _
  dsimp only [R, τ] at hd ⊢
  simp only [torusFirstStepFastPairImage, torusFirstTreesWhiteSiteGauge,
    torusFirstTreesBlackSiteGauge, AddSubgroup.coe_zero, add_zero,
    AddChar.map_zero_eq_one, one_mul, hd, AddChar.inv_apply, ← map_neg, neg_sub]
  rw [sub_eq_add_neg pb.val pw.val]
  simp only [map_add, map_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_inv_rev]
  ring

/-- A transformed fast entry is the sum of its period images. Each image
takes the entire selected column at the same displacement, as required
by the fat-patch estimate. -/
theorem torusFirstStep_selectedFastLine_hasSum
    {T : RGTorusShape} {n t : V → ℕ} (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) =
      ((S v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) =
      ((S v).white j).val.1)
    (i j : Σ v, Fin (n v)) :
    let image (γ : torusFirstStepModePeriodLattice T) :=
      ∑ l, K j.1 l j.2 * torusFirstStepFastPairImage T D y (b j.1 l) (w i.1 i.2) γ
    Summable (fun γ => ‖image γ‖) ∧
      HasSum image (torusFirstTreesSelectedCovariance K
        (torusFirstTreesPhysicalPatchCovariance S D.cutoff y)
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j)) := by
  classical
  intro image
  let F l := torusFirstStep_fastPairImage_hasSum T D y (b j.1 l) (w i.1 i.2)
  have hsum := hasSum_sum (s := Finset.univ) (fun l : Fin (n j.1) => fun _ =>
    (F l).2.mul_left (K j.1 l j.2))
  refine ⟨?_, ?_⟩
  · apply (summable_sum (s := Finset.univ) (fun l : Fin (n j.1) => fun _ =>
      (F l).1.mul_left ‖K j.1 l j.2‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro γ
    simpa only [image, norm_mul] using
      (norm_sum_le Finset.univ
        (fun l => K j.1 l j.2 * torusFirstStepFastPairImage T D y (b j.1 l) (w i.1 i.2) γ))
  · convert hsum using 1
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    simp only [← smul_eq_mul]
    rw [torusFirstTrees_inputColumnMatrix_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [torusFirstTreesPhysicalPatchCovariance, Matrix.of_apply, smul_eq_mul]
    rw [(firstTreePatchEnum n).apply_symm_apply i,
      (firstTreePatchEnum n).apply_symm_apply ⟨j.1, l⟩]
    rw [QuotientAddGroup.mk_sub, hw, hb]

/-- The selected-column image is the selected planar line on the
two lifted inputs. Every member of that column moves together. -/
theorem torusFirstStep_selectedFastLine_eq_principal_at_lifts
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (b : Fin n → HexCoord) (w : HexCoord) (pb pw : rgPeriodLattice T.basis) :
    (∑ l, K l j * torusFirstStepFastPairImage T D y (b l) w
        (torusFirstStep_periodModeEquiv T (pw - pb))) =
      ∑ l, K l j * torusFirstStepFastPairImage T D y (b l + pb.val) (w + pw.val) 0 := by
  apply Finset.sum_congr rfl
  intro l _
  rw [torusFirstStep_fastPairImage_eq_principal_at_lifts]

/-- Exact periodization of the actual transformed BBF tree product,
indexed by the ordered contracted pairs of the history. The residual
determinant integral remains available as a single independent factor. -/
theorem torusFirstStep_selectedTreeLines_hasSum
    {T : RGTorusShape} {n t : V → ℕ} (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) =
      ((S v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) =
      ((S v).white j).val.1)
    {q r : ℕ} (rows columns : Fin q → Σ v, Fin (n v)) (h : ContractionHistory q r) :
    let row i := rows
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
    let C := (torusFirstTreesSelectedCovariance K
        (torusFirstTreesPhysicalPatchCovariance S D.cutoff y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let line (i : Fin r) (γ : torusFirstStepModePeriodLattice T) :=
      ∑ l, K (col i).1 l (col i).2 *
        torusFirstStepFastPairImage T D y (b (col i).1 l) (w (row i).1 (row i).2) γ
    HasSum (fun p : Fin r → torusFirstStepModePeriodLattice T => ∏ i, line i (p i))
      (contractionCovarianceProduct C h) := by
  classical
  intro row col C line
  let value (i : Fin r) := torusFirstTreesSelectedCovariance K
    (torusFirstTreesPhysicalPatchCovariance S D.cutoff y)
    ((firstTreePatchEnum n).symm (row i)) ((firstTreePatchEnum n).symm (col i))
  have hrow (i : Fin r) : Summable (fun γ => ‖line i γ‖) ∧ HasSum (line i) (value i) :=
    torusFirstStep_selectedFastLine_hasSum S K D y b w hb hw (row i) (col i)
  have hp := jetWick_split_product_hasSum line value
    (fun i => (hrow i).1) (fun i => (hrow i).2)
  have hC : contractionCovarianceProduct C h = ∏ i, value i :=
    torusFirstStep_contractionCovarianceProduct_eq_selectedLines C h
  rw [hC]
  exact hp

/-- The actual selected fast column in a cut-open patch has a weighted
absolutely summable image row. Each image samples the entire planar
column, so interior cancellations are retained in the positive budget. -/
theorem torusFirstStep_actualPatchColumn_weightedImages (D : TorusFirstStepCutoff) :
    ∃ a > 0, ∀ (T : RGTorusShape) (u v : ℝ) (P : RGTorusPattern T)
      {n t : ℕ} (S : SelectedPatchSupport n t)
      (hB : Set.range S.black =
        ((torusEntropyPatches_cutOpenSelectedPattern T u v P).black : Set HexCoord))
      (hW : Set.range S.white =
        ((torusEntropyPatches_cutOpenSelectedPattern T u v P).white : Set HexCoord))
      (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (j : Fin n) (z : HexCoord) (V : Finset HexCoord),
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) →
      (∀ p, S.patch j = some p →
        ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := torusFirstStepOrientationCharacter y
      let R := torusFirstStepModeCoordinates
      let ST := torusEntropyPatches_quotientPatchSupport T u v P S hB hW
      let K := torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y
      let x := firstBalanceBlackCentre S j - R (-z)
      let f := firstIntegrationFastKernel D.cutoff
      let phase := (τ (R z))⁻¹ * torusFirstTreesPhysicalColumnPhase y S j
      let image (γ : Γ) := phase * (τ⁻¹ γ.val *
        firstStepFamilyBlackKernel S D.cutoff.weights f j (x + γ.val))
      let mass (γ : Γ) := firstIntegrationSpatialWeight a (x + γ.val) * ‖image γ‖
      HasSum image (torusFirstStepModeGauge y * ∑ i, rgTorusPatchMatrix ST K i j *
        torusFirstStepActualFastPhysicalValue D.cutoff y
          ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) ∧
      Summable mass ∧
      (∑' γ, mass γ) ≤ ∑' p, firstIntegrationSpatialWeight a p *
        firstIntegrationFastMajorant D.cutoff p := by
  obtain ⟨a, ha, hbnd⟩ := torusFirstStep_patchFastColumnImage_budget D
  obtain ⟨a₀, ha₀, hf⟩ := firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  have hf₀ : Summable (fun p => ‖firstIntegrationFastKernel D.cutoff p‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha₀.le (Real.sqrt_nonneg _))))
  refine ⟨a, ha, ?_⟩
  intro T u v P n t S hB hW y hy₀ hy₁ hy₂ j z V hV hmem Γ τ R ST K x f phase image mass
  let σ : AddChar Γ ℂ := (τ⁻¹).compAddMonoidHom Γ.subtype
  have hτ (p : HexCoord) : ‖τ⁻¹ p‖ = 1 :=
    torusFirstStepOrientationCharacter_norm y (-p)
  have hσ (γ : Γ) : ‖σ γ‖ = 1 := hτ γ.val
  have hphase : ‖phase‖ = 1 := by
    simp [phase, τ, torusFirstStepOrientationCharacter_norm,
      torusFirstTrees_physicalColumnPhase_norm]
  have hshift (p : HexCoord) :
      Summable (fun γ : Γ => σ γ * f (p + γ.val)) := by
    apply Summable.of_norm
    simpa only [norm_mul, hσ, one_mul, Function.comp_def] using
      hf₀.comp_injective (i := fun γ : Γ => p + γ.val)
        (fun _ _ h => Subtype.ext (add_left_cancel h))
  refine ⟨?_, ?_⟩
  · have hgrid (p q : HexCoord) :
        torusFirstStepFastGridCovariance D.cutoff Γ τ⁻¹ p q =
          firstStepTwistedImageSum Γ σ f (p - q) := by
      rw [firstStepFastGridCovariance_eq_image D.cutoff Γ τ⁻¹ hτ D.insideFourierBoundary hf₀,
        infraredTorusImageCovariance_eq_image_sum]
      rfl
    have hcentre : firstBalanceBlackCentre S j - x = R (-z) := by
      dsimp only [x]
      abel
    have hcol :
        torusFirstStepModeGauge y * (∑ i, rgTorusPatchMatrix ST K i j *
          torusFirstStepActualFastPhysicalValue D.cutoff y
            ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) =
        phase * firstStepFamilyBlackKernel S D.cutoff.weights
          (firstStepTwistedImageSum Γ σ f) j x := by
      rw [torusFirstTrees_physicalPatchColumn_eq_correctGram T D u v P S hB hW
        y hy₀ hy₁ hy₂ j z V hV hmem, torusFirstTrees_fatGridPatchForm_covariance]
      apply congrArg (phase * ·)
      unfold firstStepFamilyBlackKernel
      rw [hcentre]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (selectedPatchMatrix S D.cutoff.weights k j * ·)
        (hgrid (selectedPatchFourierCoord (-S.black k)) (R (-z)))
    rw [hcol]
    exact (torusFirstStep_patchColumnImage_hasSum_of_summable
      S D.cutoff.weights f Γ σ j x hshift).mul_left phase
  · simpa only [mass, image, norm_mul, hphase, one_mul, σ,
      AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply] using
      hbnd S Γ σ hσ j x

end TiltedIsing.Impl.RG
