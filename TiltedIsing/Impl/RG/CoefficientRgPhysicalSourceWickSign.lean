-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredDatum
public import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
import Mathlib.Tactic

/-! # Actual signs of the centered source histories -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

/-- The prefactor of an integrated history in the occurrence cumulant.
Centering changes the covariance entries and leaves this prefactor fixed
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGWickHistorySign
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) : ℂ :=
  a.wickSign * (contractionHistorySign h.2.val : ℂ) *
    (monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))

/-- The actual Wick prefactor is eligible for the signed physical mass bound. -/
theorem norm_sourceRGWickHistorySign
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    ‖sourceRGWickHistorySign a h‖ = 1 := by
  obtain ⟨σ, hσ⟩ := a.wickSign_is_unit_sign
  rw [sourceRGWickHistorySign, norm_mul, norm_mul, hσ, firstTree_unitSign_norm,
    firstTree_unitSign_norm, one_mul, one_mul]
  exact renormalizedExternalExtractionCost_eq_one n

/-- The actual cumulant is the finite sum of the integrated signed channels
on the same history type as the physical lattice representatives. -/
theorem renormalizedVertexCumulant_eq_sum_sourceRGWickHistory
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        sourceRGWickHistorySign a h *
          sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val C := by
  classical
  let B (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length) :=
    renormalizedVertexBBFChannel a C S h
  rw [renormalizedVertexCumulant_eq_bbf a heven C]
  calc
    _ = ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, B h.1.val h.2.val := by
      rw [Fintype.sum_sigma]
      refine (Finset.sum_coe_sort _ _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro S _
      exact (Finset.sum_coe_sort _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      unfold B renormalizedVertexBBFChannel sourceRGWickHistorySign sourceShellHistoryValue
      ac_rfl

end TiltedIsing.Impl.RG
