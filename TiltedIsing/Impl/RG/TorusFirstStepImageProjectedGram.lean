-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchGram
public import TiltedIsing.Impl.RG.CorrectGramNode
import Mathlib.Tactic

/-! # Gram vectors on both sides of the selected residual comparison

The marked Gram identity of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]:
"On the short trees apply the marked Gram identity `eq:marked-gram-difference` to each contraction determinant") needs, at a
selected residual minor, a Gram representation of the planar zero images and one
of the torus entries (`torusFirstStep_selectedResidual_commonImage_of_slotGram`,
hypotheses `hzero`, `htotal`). This file provides both for the projected
canonical patches of the regular class:
* `torusFirstStep_projectedPatchColumn_eq_correctGram`: a selected torus column
  of a projected canonical patch is the twisted grid Gram form, with the unit
  phases of the row and of the column; the chart condition is discharged from
  the size bound (`TorusFirstStepImageRegularCharts.lean`);
* `torusFirstStep_projectedSelectedCovariance_gram`: the selected torus
  covariance of the projected canonical patches is a Gram matrix, with the
  vector norms of the torus Gram representation (the projected-canonical
  analogue of `torusFirstTrees_actualSelectedCovariance_gram`);
* `firstTreePatchCovariance_phased_gram`: the planar selected covariance,
  multiplied by unit row and column phases (the zero images of
  `torusFirstStep_projectedSelectedFast_images`), is a Gram matrix with the
  vector norms of the planar representation.
-/

public section
open scoped BigOperators Classical InnerProductSpace

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **A selected column of a projected canonical patch.** On the regular class,
`g · Σ_i K_{ij} · G_T(z - b_i)` is the twisted grid Gram form of the column,
times the inverse character of the row point and the column phase. -/
theorem torusFirstStep_projectedPatchColumn_eq_correctGram {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1)
    (hy2 : ‖y 2‖ = 1) (j : Fin (firstTreeCanonicalInputData L M p).1) (z : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let S := (firstTreeCanonicalInputData L M p).2.2
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let K := torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y
    (torusFirstStepModeGauge y *
      ∑ i, rgTorusPatchMatrix ST K i j *
        torusFirstStepActualFastPhysicalValue D.cutoff y
          ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) =
      ((τ (R z))⁻¹ * torusFirstStepProjectedColumnPhase y S j) *
        torusFirstStepCorrectGramCovariance D.cutoff Γ τ⁻¹
          (firstNodePatchForm S D.cutoff.weights j) (R (-z)) := by
  classical
  intro Γ τ R S ST K
  let g := torusFirstStepModeGauge y
  let G := torusFirstStepFastGridCovariance D.cutoff Γ τ⁻¹
  let f : HexCoord → ℂ := fun x => G (R x) (R (-z))
  let q : Fin (firstTreeCanonicalInputData L M p).1 → ℂ := fun i =>
    torusFirstStepActualFastPhysicalValue D.cutoff y
      ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)
  have hτ (x : HexCoord) : τ (R x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  have hf (i : Fin (firstTreeCanonicalInputData L M p).1) :
      q i = (τ (R z))⁻¹ * (τ (R (S.black i)) * f (-S.black i)) := by
    have h := torusFirstStep_fastGrid_eq_actualFastPhysicalPair (T := T) D y (S.black i) z
    change f (-S.black i) = (τ (R z) * (τ (R (S.black i)))⁻¹) * q i at h
    rw [h]
    field_simp [hτ]
  have hform :
      torusFirstStepCorrectGramCovariance D.cutoff Γ τ⁻¹
        (firstNodePatchForm S D.cutoff.weights j) (R (-z)) =
        ∑ i, selectedPatchMatrix S D.cutoff.weights i j * f (-S.black i) :=
    torusFirstTrees_fatGridPatchForm_covariance D.cutoff Γ τ⁻¹ S j (R (-z))
  have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small F T hT L M p hi hsmall
    D.cutoff.weights y hy0 hy1 hy2
  have hloc (u : HexCoord) : rgTorusLocalTwistGauge y u = τ u :=
    torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2 u
  have hoff : ∀ u : HexCoord, u - honeycombOffset 2 = u := fun u => by
    rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl, sub_zero]
  have hterm (i : Fin (firstTreeCanonicalInputData L M p).1) :
      rgTorusPatchMatrix ST K i j * (τ (R (S.black i)) * f (-S.black i)) =
        (g⁻¹ * torusFirstStepProjectedColumnPhase y S j) *
          (selectedPatchMatrix S D.cutoff.weights i j * f (-S.black i)) := by
    have hKe : rgTorusPatchMatrix ST K i j = (if S.patch i = none then 1 else
        g⁻¹ * (rgTorusLocalTwistGauge y (R (S.black i)))⁻¹) *
        selectedPatchMatrix S D.cutoff.weights i j *
        (if S.patch j = none then 1 else
          rgTorusLocalTwistGauge y (R (S.white j - honeycombOffset 2))) := by
      have h := congrFun (congrFun hK i) j
      simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using h
    rw [hKe]
    simp only [hloc, hoff]
    unfold torusFirstStepProjectedColumnPhase
    simp only [τ, R, g] at hτ hg ⊢
    by_cases hl : S.patch i = none
    · by_cases hij : i = j
      · subst hij
        simp only [hl, ite_true, selectedPatchMatrix]
        field_simp
      · simp [hl, hij, selectedPatchMatrix]
    · by_cases hsame : S.patch j = S.patch i
      · simp only [hl, ite_false, selectedPatchMatrix, hsame, ite_true]
        have h1 := hτ (S.black i)
        field_simp
      · simp [hl, hsame, selectedPatchMatrix]
  have hsum : (∑ i, rgTorusPatchMatrix ST K i j * q i) =
      (τ (R z))⁻¹ * ((g⁻¹ * torusFirstStepProjectedColumnPhase y S j) *
        ∑ i, selectedPatchMatrix S D.cutoff.weights i j * f (-S.black i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf, ← hterm]
    ring
  change g * (∑ i, rgTorusPatchMatrix ST K i j * q i) = _
  rw [hsum, ← hform]
  field_simp

/-- **Gram vectors of the selected torus covariance on the regular class.** For
projected canonical patches below `n / (18 C)` and a torus Gram representation
`(W, B)` of the twisted grid forms, the selected torus covariance is the Gram
matrix of the rows `conj(τ(R w_i)⁻¹) · W(R(-w_i))` and the columns
`phase_j · B(form_j)`; the vector norms are those of the representation. -/
theorem torusFirstStep_projectedSelectedCovariance_gram {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) (Cg u : ℝ) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γ τ Cg u W B →
      ∃ (A E : (Σ v, Fin (n v)) → TorusFirstStepCorrectGramSpace Γ τ),
        (∀ i j, torusFirstTreesSelectedCovariance K
          (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
          ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) = ⟪A i, E j⟫_ℂ) ∧
        (∀ i, ‖A i‖ = ‖W (torusFirstStepModeCoordinates (-(S i.1).white i.2))‖) ∧
        (∀ j, ‖E j‖ = ‖B (firstNodePatchForm (S j.1) D.cutoff.weights j.2)‖) := by
  classical
  intro n S Γ τ ST K W B hrep
  let R := torusFirstStepModeCoordinates
  let σ := torusFirstStepOrientationCharacter y
  let z (i : Σ v, Fin (n v)) := (S i.1).white i.2
  let form (j : Σ v, Fin (n v)) := firstNodePatchForm (S j.1) D.cutoff.weights j.2
  let phase (j : Σ v, Fin (n v)) := torusFirstStepProjectedColumnPhase y (S j.1) j.2
  refine ⟨fun i => (starRingEnd ℂ ((σ (R (z i)))⁻¹)) • W (R (-z i)),
    fun j => phase j • B (form j), ?_, ?_, ?_⟩
  · intro i j
    let Fc := torusFirstTreesPhysicalPatchCovariance ST D.cutoff y ((firstTreePatchEnum n).symm i)
    have h := torusFirstTrees_inputColumnMatrix_sum K Fc j.1 j.2
    simp only [smul_eq_mul] at h
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * Fc k) = _
    rw [h]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    have hc := torusFirstStep_projectedPatchColumn_eq_correctGram F T hT L M (p j.1) (hi j.1)
      (hsmall j.1) D y hy0 hy1 hy2 j.2 (z i)
    calc
      _ = torusFirstStepModeGauge y * (∑ k, K j.1 k j.2 *
          torusFirstStepActualFastPhysicalValue D.cutoff y
            ((z i - (S j.1).black k : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Fc, torusFirstTreesPhysicalPatchCovariance, Matrix.of_apply]
        rw [(firstTreePatchEnum n).apply_symm_apply i,
          (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩]
        let π := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        change K j.1 k j.2 * (torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue
          D.cutoff y (π (z i) - π ((S j.1).black k))) =
          torusFirstStepModeGauge y * (K j.1 k j.2 * torusFirstStepActualFastPhysicalValue
            D.cutoff y (π (z i - (S j.1).black k)))
        rw [map_sub]
        ring
      _ = _ := by
        rw [hc]
        change ((σ (R (z i)))⁻¹ * phase j) *
          torusFirstStepCorrectGramCovariance D.cutoff Γ τ (form j) (R (-z i)) = _
        rw [hrep.1]
        ring
  · intro i
    rw [norm_smul, Complex.norm_conj, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one,
      one_mul]
  · intro j
    rw [norm_smul, torusFirstStepProjectedColumnPhase_norm, one_mul]

/-- **Gram vectors of the phased planar selected covariance.** For a planar
correct-Gram representation `(W, B)` and unit row and column phases, the matrix
`rowPhase a · colPhase b · C_P(a, b)` of the selected planar covariance is the
Gram matrix of `conj(rowPhase a) · W(row a)` and `colPhase b · B(form b)`, with
the vector norms of the representation. -/
theorem firstTreePatchCovariance_phased_gram {V : Type*} [Fintype V] [LinearOrder V]
    {n t : V → ℕ} (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hrep : CorrectGramRepresentation D Cg u W B)
    (rowPhase colPhase : Fin (Fintype.card (Σ v, Fin (n v))) → ℂ)
    (hrow : ∀ a, ‖rowPhase a‖ = 1) (hcol : ∀ b, ‖colPhase b‖ = 1) :
    let U a := (starRingEnd ℂ (rowPhase a)) • W (firstTreePatchRows S a)
    let E b := colPhase b • B (firstTreePatchForms S D b)
    (∀ a b, rowPhase a * colPhase b * firstTreePatchCovariance S D a b = ⟪U a, E b⟫_ℂ) ∧
      (∀ a, ‖U a‖ = ‖W (firstTreePatchRows S a)‖) ∧
      (∀ b, ‖E b‖ = ‖B (firstTreePatchForms S D b)‖) := by
  intro U E
  refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
  · simp only [U, E, inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    rw [← hrep.1]
    unfold firstTreePatchCovariance firstTreeFastCovariance
    ring
  · simp only [U, norm_smul, Complex.norm_conj, hrow, one_mul]
  · simp only [E, norm_smul, hcol, one_mul]

end TiltedIsing.Impl.RG
