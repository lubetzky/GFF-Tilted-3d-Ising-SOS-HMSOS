-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalAmplitude
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexMajorant
public import TiltedIsing.Impl.RG.FirstTreesMarkings
import Mathlib.Tactic

/-!
# Explicit BBF channels of the physical recursive vertex

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These are the original occurrence histories, not a
replacement contraction graph. Exterior projection precedes the ordered
Taylor remainder. The recursive child functionals remain inside their
ordered tensor evaluation; no interchange with a child series is implicit.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG
open Grassmann

/-- One actual signed BBF channel, including external extraction and the
interpolated residual determinant (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedVertexBBFChannel
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (S : Finset (ForestPair (Fin (s + 1))))
    (c : ContractionHistory q S.toList.length) : ℂ :=
  ((a.wickSign * (contractionHistorySign c : ℂ)) *
    contractionCovarianceProduct C c *
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex C t c).det) *
    (monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))

/-- Expand the actual truncated expectation into explicit BBF channels.
Repeated field labels are allowed; the histories delete occurrences. -/
theorem renormalizedVertexCumulant_eq_bbf
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      ∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
        ∑ c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a C S c := by
  rw [renormalizedVertexCumulant_eq_forest a heven]
  simp only [gaussianMarkedTreeCoefficient, renormalizedVertexBBFChannel,
    Matrix.submatrix_id_id, map_smul, smul_eq_mul]

/-- Joint Taylor/BBF representation at the actual physical vertex.
The parent test is exterior-projected, and its internal R is replaced
by its exact insertion integral. All child kernels are the actual
recursive ones at their own scales, with their original pinning flags.
This identity needs no estimate or series-interchange premise. -/
theorem renormalizedPhysicalTreeFunctional_vertex_eq_taylor_bbf
    (W : RenormalizedQuasiparticleInteraction) (H : RenormalizedPrescribedHistory)
    (h s q n : ℕ) (α : Fin n → Fin 4) (black white : Fin q → Fin 2)
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (child : (i : Fin (s + 1)) → RenormalizedTree (a.words i).length
      (fun j => renormalizedOccurrenceLabels black white α ((a.words i).get j)))
    (pinned root : Bool) (F : RenormalizedTest n) (hF : ContDiff ℝ ∞ F) :
    renormalizedPhysicalTreeFunctional W H
      (.vertex h s q n α black white a heven child) pinned root F =
      (H.normalizationRatio h)⁻¹ ^ (n / 2) * (Nat.factorial (s + 1) : ℂ)⁻¹ *
        renormalizedTensorEvaluation (fun i => (a.words i).length)
          (fun i => renormalizedPhysicalTreeFunctional W H (child i)
            (pinned && decide (i = 0)) false)
          (fun x => let y := renormalizedOccurrencePositions a x
            (∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
              ∑ c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
                renormalizedVertexBBFChannel a
                  (renormalizedVertexCovariance H h black white y) S c) *
              (if root then renormalizedExteriorTest α F
                else renormalizedExteriorRemainderIntegral n α F)
                (renormalizedExternalPositions y)) := by
  rw [renormalizedPhysicalTreeFunctional, renormalizedSpatialBlock, ← mul_assoc]
  congr 1
  apply congrArg (renormalizedTensorEvaluation _ _)
  funext x
  dsimp only
  rw [renormalizedVertexCumulant_eq_bbf a heven]
  by_cases hr : root = true
  · simp only [hr, ite_true]
  · simp only [hr, ite_false, renormalizedExteriorRemainder_eq_integral n α F hF]

/-- A spanning BBF tree uses exactly s contractions for s+1 children.
Thus only q-s pairs pay the Gram constant. -/
theorem renormalizedVertexBBF_residual_degree
    {s q : ℕ} {S : Finset (ForestPair (Fin (s + 1)))}
    (hS : S ∈ wickSpanningTrees (V := Fin (s + 1)))
    (c : ContractionHistory q S.toList.length) :
    S.toList.length = s ∧ s ≤ q ∧ q - S.toList.length = q - s := by
  have hc := wickSpanningTrees_card hS
  simp only [Fintype.card_fin] at hc
  have hl := contractionHistory_le c
  simp only [Finset.length_toList] at hl ⊢
  omega

/-- Uniform bound for each integrated BBF channel of the actual shell.
The determinant integral has volume one; every selected propagator and
the external extraction factor are retained. In particular no factorial
in the residual degree is introduced by Gram–Hadamard. -/
theorem renormalizedVertexBBFChannel_bound
    (H : RenormalizedPrescribedHistory) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
      (black white : Fin q → Fin 2) (x : RenormalizedPositions (q + q + n))
      (S : Finset (ForestPair (Fin (s + 1))))
      (_hS : S ∈ wickSpanningTrees (V := Fin (s + 1)))
      (c : ContractionHistory q S.toList.length),
      ‖renormalizedVertexBBFChannel a (renormalizedVertexCovariance H h black white x) S c‖ ≤
        ‖contractionCovarianceProduct (renormalizedVertexCovariance H h black white x) c‖ *
          (C * Real.sqrt (infraredScale (H.shellData h) h)) ^ (2 * (q - s)) *
            renormalizedExternalExtractionCost n := by
  obtain ⟨C, hC, hb⟩ := renormalizedVertexCovariance_residual_bound H h
  refine ⟨C, hC, ?_⟩
  intro s q n a black white x S hS c
  have hd : S.card = s := by
    simpa only [Finset.length_toList] using (renormalizedVertexBBF_residual_degree hS c).1
  have hi : ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex
        (renormalizedVertexCovariance H h black white x) t c).det‖ ≤
      (C * Real.sqrt (infraredScale (H.shellData h) h)) ^ (2 * (q - s)) := by
    letI : IsFiniteMeasure (volume.restrict
      (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1))) :=
        ⟨by simp [Real.volume_Icc_pi]⟩
    have he := norm_integral_le_of_norm_le_const
      (μ := volume.restrict (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)))
      (Filter.Eventually.of_forall fun t =>
        hb (Fin (s + 1)) S a.blackVertex a.whiteVertex black white x t c)
    exact he.trans_eq (by simp [Real.volume_Icc_pi, Measure.real, hd])
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  simp only [renormalizedVertexBBFChannel, norm_mul, hε, firstTree_unitSign_norm, one_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) (norm_nonneg _)

/-- Sum all compatible histories on one tree before the spatial sums.
The independent edge weights retain the two orientations and the actual
flavor-diagonal covariance. Distinct-history relaxation is the proved
first-step overcount, imported read-only. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedVertexBBF_tree_mass_bound
    (H : RenormalizedPrescribedHistory) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
      (black white : Fin q → Fin 2) (x : RenormalizedPositions (q + q + n))
      (S : Finset (ForestPair (Fin (s + 1))))
      (_hS : S ∈ wickSpanningTrees (V := Fin (s + 1))),
      (∑ c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        ‖renormalizedVertexBBFChannel a (renormalizedVertexCovariance H h black white x) S c‖) ≤
      (C * Real.sqrt (infraredScale (H.shellData h) h)) ^ (2 * (q - s)) *
        renormalizedExternalExtractionCost n *
          (S.toList.map (fun e => firstTreeEdgeWeight e a.blackVertex a.whiteVertex
            (renormalizedVertexCovariance H h black white x))).prod := by
  obtain ⟨C, hC, hb⟩ := renormalizedVertexBBFChannel_bound H h
  refine ⟨C, hC, ?_⟩
  intro s q n a black white x S hS
  let M := (C * Real.sqrt (infraredScale (H.shellData h) h)) ^ (2 * (q - s)) *
    renormalizedExternalExtractionCost n
  have hM : 0 ≤ M := by
    dsimp [M, renormalizedExternalExtractionCost]
    positivity
  calc
    _ ≤ ∑ c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        M * ‖contractionCovarianceProduct (renormalizedVertexCovariance H h black white x) c‖ := by
      apply Finset.sum_le_sum
      intro c _
      exact (hb a black white x S hS c).trans_eq (by dsimp [M]; ring)
    _ = M * firstTreeHistoryNormSum S.toList a.blackVertex a.whiteVertex
        (renormalizedVertexCovariance H h black white x) := by
      rw [firstTreeHistoryNormSum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstTreeHistoryNormSum_le S.toList a.blackVertex a.whiteVertex _) hM

end TiltedIsing.Impl.RG
