-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickNormalizedBlock

import TiltedIsing.Impl.RG.ForestFormulaParameters
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Dominate the interpolation integral at each actual position -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped BigOperators TensorProduct InnerProductSpace

/-- At a fixed complete position word the signed residual integral is
dominated by a single residual minor on the unit interpolation cube.
The selected point may vary with the complete position word. This
gives a pointwise positive comparison to a normalized block whose
Gram vectors depend on those positions. -/
theorem wickResidualIntegral_norm_le_at_cube_point
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q : ℕ}
    (T : Finset (ForestPair V)) (hT : T ∈ wickSpanningTrees)
    (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q T.toList.length) :
    let U := Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1)
    let F (t : T → ℝ) := (wickResidualMatrix T b w C t h).det
    ∃ t ∈ U, ‖∫ u in U, F u‖ ≤ ‖F t‖ := by
  intro U F
  have hc : Continuous F := by
    have ha := (wickSpanningTrees_isTree hT).isAcyclic
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation ha _ _).comp
        (continuous_forestEdgeParameters _ _ T))).mul continuous_const
  have hU : IsCompact U := isCompact_Icc
  have hU₀ : U.Nonempty := ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one⟩
  obtain ⟨t, ht, hmax⟩ := hU.exists_isMaxOn hU₀ hc.norm.continuousOn
  refine ⟨t, ht, ?_⟩
  let _finiteCube : IsFiniteMeasure (volume.restrict U) := ⟨by simp [U, Real.volume_Icc_pi]⟩
  have hu : ∀ᵐ u ∂volume.restrict U, ‖F u‖ ≤ ‖F t‖ :=
    (ae_restrict_mem measurableSet_Icc).mono (fun u hu => hmax hu)
  simpa [U, Real.volume_Icc_pi, Measure.real] using norm_integral_le_of_norm_le_const hu

/-- Extract real row and column budgets from a complex residual matrix
before using the normalized Gram determinant. -/
theorem wickResidualDet_norm_eq_budget_product {v : ℕ}
    (A B : Matrix (Fin v) (Fin v) ℂ) (L R : Fin v → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hR : ∀ j, 0 ≤ R j)
    (h : ∀ i j, A i j = ((L i * R j : ℝ) : ℂ) * B i j) :
    ‖A.det‖ = ((∏ i, L i) * ∏ j, R j) * ‖B.det‖ := by
  have he : A = Matrix.of fun i j => (L i : ℂ) *
      (Matrix.of fun i j => (R j : ℂ) * B i j) i j := by
    ext i j
    change A i j = (L i : ℂ) * ((R j : ℂ) * B i j)
    rw [h i j, Complex.ofReal_mul, mul_assoc]
  rw [he, Matrix.det_mul_column, Matrix.det_mul_row, norm_mul, norm_mul,
    norm_prod, norm_prod]
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (hL _), Real.norm_of_nonneg (hR _)]
  ac_rfl

/-- Construct one normalized comparison block for each fixed child-relative
configuration and complete label. The block dominates the actual integrated
residual determinant at every displacement tuple, with the original row
and column costs extracted. -/
theorem wickSineParentIntegratedBlock_hasInfiniteNormalizedInputs_of_rows
    {p : Fin 2 → ℝ × ℝ} {r q n gap : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ radius : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hS : S.HasDisplacementBound radius) (hr : 0 < radius) (hκ : 0 ≤ κ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (B : Fin q → Fin q → ℝ) (hBpos : ∀ i j, 0 < B i j)
    (hB : ∀ i j,
      let F (x : Pt) := ‖sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
      Summable F ∧ (∑' x, F x) ≤ B i j)
    (child : Fin (r + 1) → ℂ) (N : Fin (r + 1) → ℝ)
    (hNpos : ∀ i, 0 < N i) (hN : ∀ i, ‖child i‖ ≤ N i)
    (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss) :
    letI shellNormedGroup := S.normedGroup
    letI shellInnerSpace := S.innerSpace
    let H := S.gramSpace ⊗[ℂ] EuclideanSpace ℂ (Fin (r + 1))
    let m₀ := q - h.1.val.toList.length
    let dl i := Real.sqrt (cΓ * s) * ((a i).elim 1 (fun _ => radius) * s ^ (l i).2.order)
    let dr j := Real.sqrt (cΓ * s) * ((b j).elim 1 (fun _ => radius) * s ^ (m j).2.order)
    let edgeBudget (v : Fin (r + 1)) :=
      if hv : v = root then 1 else
        let k := jetKernelOneStepParentLineIndex h.1.val h.1.property root ⟨v, hv⟩
        B (jetKernelOneStepHistoryBlackEmbedding h.2.val k) (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
    let z (x : Fin (r + 1) → Pt) :=
      ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm
        (y, wickSineLineAnchors d h root pivot y x)).val
    ∃ L U : (Fin (r + 1) → Pt) → Fin m₀ → H,
      let V : ShortMemorySpatialVertexData Pt H n gap :=
        { branches := r + 1
          loops := m₀
          edge := fun i x => ((edgeBudget i : ℂ)⁻¹) * wickSineParentBlockEdge d h g root κ s a b l m i x
          child := fun i _ => ((N i : ℂ)⁻¹) * child i
          length := fun _ _ => 0
          phase := fun _ => (2 : ℝ) ^ (-((gap : ℝ) + 1))
          left := L
          right := U
          normalization := ζ }
      V.HasInfiniteNormalizedInputs loss ∧
      ∀ (x : Fin (r + 1) → Pt),
        let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
          sineWickCovariance g.value (a i) (b j)
            (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
            (m j, (z x (Fin.castAdd n (Fin.natAdd q j))).2)
        ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix h.1.val d.blackVertex d.whiteVertex C t h.2.val).det‖ ≤
          ((∏ i, dl (contractionResidualBlack h.2.val i)) * ∏ j, dr (contractionResidualWhite h.2.val j)) *
            ‖(Matrix.of fun i j => ⟪L x i, U x j⟫_ℂ).det‖ := by
  let shellNormedGroup := S.normedGroup
  let shellInnerSpace := S.innerSpace
  intro H m₀ dl dr edgeBudget z
  let C (x : Fin (r + 1) → Pt) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    sineWickCovariance g.value (a i) (b j)
      (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
      (m j, (z x (Fin.castAdd n (Fin.natAdd q j))).2)
  have hmax x := wickResidualIntegral_norm_le_at_cube_point h.1.val h.1.property
    d.blackVertex d.whiteVertex (C x) h.2.val
  choose t _ ht using hmax
  obtain ⟨L, U, hV, he⟩ := wickSineParentBlock_hasInfiniteNormalizedInputs_of_rows d h S hS hr hκ
    root pivot y a b l m B hBpos hB t child N hNpos hN loss ζ hζ
  refine ⟨L, U, hV, ?_⟩
  intro x
  have hnonneg (a : Option (Fin 2)) (l : JetLeg) :
      0 ≤ Real.sqrt (cΓ * s) * (a.elim 1 (fun _ => radius) * s ^ l.2.order) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by cases a <;> simp [hr.le]) (pow_nonneg S.scale_pos.le _))
  refine (ht x).trans_eq ?_
  exact wickResidualDet_norm_eq_budget_product _ (Matrix.of fun i j => ⟪L x i, U x j⟫_ℂ)
    (fun i => dl (contractionResidualBlack h.2.val i))
    (fun j => dr (contractionResidualWhite h.2.val j))
    (fun i => hnonneg _ _) (fun j => hnonneg _ _) (he x)

end TiltedIsing.Impl.RG.Packet3
