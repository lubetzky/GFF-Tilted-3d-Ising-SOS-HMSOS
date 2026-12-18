-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedBulkTail
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumChannels
import Mathlib.Tactic

/-! # Allocated BBF rows of the connected bulk vacuum on relative source images -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- Complete internal occurrence positions and derivative labels, before any
quotient reduction. Different slots may lie at the same position. -/
abbrev BulkVacuumOccurrences {r : ℕ} (d : SourceRGVacuumColorDatum r) :=
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  Fin (q + q) → JetLeg × Pt

/-- The connected order, ordered colour datum, allocation, full plane word, and
compatible BBF history of a field-free contraction. -/
abbrev BulkVacuumRowIndex (m : ℕ) :=
  Σ r : ℕ, Σ d : SourceRGVacuumColorDatum (r + 1), Σ _ : Fin m → Fin (r + 1),
    BulkVacuumOccurrences d × JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex

/-- One signed allocated vacuum contraction, with its original three
factorials and grouped residual cofactor. The source word is nonempty
in the image comparison, so its labels fix the absolute translation. -/
@[expose] noncomputable def bulkVacuumBBFRow {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (u : BulkVacuumRowIndex e.length) : ℂ :=
  let ⟨r, d, owner, z, h⟩ := u
  let K (i : Fin (r + 1)) := U (subword e owner i)
  let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
    (fun i => (Fin.cast d.vacuum i).elim0)
  (((r + 1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹ *
      ∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)) *
    jetKernelOneStepDatumNormalization d.family *
      (jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask K) occ *
        renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value z) h.1.val h.2.val)

private theorem sum_subtype_histories {A : Type*} {B : A → Type*}
    (forests : Finset A) (histories : (f : A) → Finset (B f)) (v : (f : A) → B f → ℂ) :
    (∑ h : Σ f : forests, histories f.val, v h.1.val h.2.val) =
      ∑ f ∈ forests, ∑ h ∈ histories f, v f h := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ f : forests, ∑ h ∈ histories f.val, v f.val h :=
      Finset.sum_congr rfl (fun f _ => Finset.sum_coe_sort (histories f.val) (v f.val))
    _ = _ := Finset.sum_coe_sort forests (fun f => ∑ h ∈ histories f, v f h)

private theorem bulkVacuumBBFRow_sum_history {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin e.length → Fin (r + 1))
    (z : BulkVacuumOccurrences d) :
    (∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
      bulkVacuumBBFRow g U e ⟨r, d, owner, z, h⟩) =
      (((r + 1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹ *
        ∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)) *
        (jetKernelOneStepDatumNormalization d.family *
          sourceRGVacuumForestRow g d (fun i => U (subword e owner i)) z) := by
  have heven (i : Fin (r+1)) : Even (d.family.words i).length := d.length i ▸ d.even i
  let C := jetKernelOneStepCovariance g.value z
  let R (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :=
    renormalizedVertexBBFChannel d.family C h.1.val h.2.val
  have hsum :
      (∑ h, R h) =
        gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
          C (renormalizedExternalMonomial _) := by
    rw [← renormalizedVertexCumulant_eq_forest _ heven, renormalizedVertexCumulant_eq_bbf _ heven]
    exact sum_subtype_histories wickSpanningTrees
      (fun S => compatibleContractionHistories S.toList d.family.blackVertex d.family.whiteVertex)
      (renormalizedVertexBBFChannel d.family C)
  let K := sourceRGRawMaskedInput d.family d.mask (fun i => U (subword e owner i))
  let P := jetKernelOneStepInputProduct d.family K
    (jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0))
  let c := (((r + 1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹ *
      ∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)) *
    jetKernelOneStepDatumNormalization d.family
  have hf (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
      bulkVacuumBBFRow g U e ⟨r, d, owner, z, h⟩ = (c * P) * R h := by
    simp only [bulkVacuumBBFRow, c, P, K, C, R, mul_assoc]
  simp_rw [hf]
  rw [← Finset.mul_sum, hsum]
  simp only [sourceRGVacuumForestRow, P, K, C, c, mul_assoc]

/-- Reindex the entire signed scalar series by its allocated BBF rows.
The order and colour sums are the ordered recursion's actual sums.
The finite compatible-history sum is taken inside each internal word
before identifying the Wick contraction. -/
theorem bulkVacuumBBFRows_hasSum_of_summable {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) {e : SourceWord} (he : e ≠ [])
    (habs : Summable (fun u => ‖bulkVacuumBBFRow g U e u‖)) :
    HasSum (bulkVacuumBBFRow g U e) (connectedScalar g U e) := by
  let f := bulkVacuumBBFRow g U e
  refine habs.of_norm.hasSum_iff.mpr ?_
  change (∑' u : Σ r : ℕ, _, f u) = _
  simp only [connectedScalar, he, false_and, ite_false]
  rw [habs.of_norm.tsum_sigma]
  apply tsum_congr
  intro r
  have hr := habs.of_norm.sigma_factor r
  rw [hr.tsum_sigma]
  apply tsum_congr
  intro d
  have hd := hr.sigma_factor d
  rw [hd.tsum_sigma, tsum_fintype, allocate]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  have ho := hd.sigma_factor owner
  rw [ho.tsum_prod]
  simp_rw [tsum_fintype]
  change (∑' z, ∑ h, bulkVacuumBBFRow g U e ⟨r, d, owner, z, h⟩) = _
  simp_rw [bulkVacuumBBFRow_sum_history]
  rw [tsum_mul_left, tsum_mul_left, sourceRGVacuumContraction_eq_forest]
  ring

end TiltedIsing.Impl.RG.Packet3

