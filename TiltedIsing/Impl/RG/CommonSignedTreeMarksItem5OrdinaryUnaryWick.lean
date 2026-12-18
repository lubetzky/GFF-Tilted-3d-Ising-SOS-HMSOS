-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PlainBranch

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickIntegratedComparison
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover

/-! # The complete Wick factor on the actual inherited unary mark -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

/-- The inherited unary mark has a single complete ordinary Gram
minor. This estimate applies at the original allocated sites on
either chart, using the shell control of the pairing in the formula. -/
theorem norm_wickFactor_inheritedUnary_le {q n j : ℕ} {D : KernelChart} {e : SourceWord}
    {a : GaussianOccurrenceFamily (Fin (0 + 1)) (q + q + n)}
    (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    {g : JetKernelOneStepPairingData D.p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hm : addr.2.2.2.2 = .inl 0)
    (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let b (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
    let w (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
    let h := addr.2.1
    ‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖ ≤
      ‖jetKernelOneStepDatumNormalization a‖ *
        ((cΓ * s) ^ q *
          ((∏ i, s ^ (b (contractionResidualBlack h.2.val i)).1.2.order) *
            ∏ i, s ^ (w (contractionResidualWhite h.2.val i)).1.2.order)) := by
  intro z b w h
  let C : Matrix (Fin q) (Fin q) ℂ := fun i k => g.value (b i) (w k)
  have hlen : h.1.val.toList.length = 0 :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hlines (u : Fin h.1.val.toList.length → ℂ) : (∏ i, u i) = 1 := by
    haveI : IsEmpty (Fin h.1.val.toList.length) := ⟨by intro i; have hi := i.isLt; omega⟩
    exact Finset.prod_of_isEmpty _
  let U (i : Fin 1) := ((Item5CenteredState.localState D).component H Γ
    (subword e addr.1 i) (addr.2.2.2.1 i (Finset.mem_univ i)))
  have hU (i : Fin 1) : (item5CenteredChild a mask (U i) i z).1 = none := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [U, hc]
    rfl
  have hCov : item5CenteredCovariance g.value
      (fun i => (item5CenteredChild a mask (U i) i z).1) z = C := by
    funext i k
    simp only [item5CenteredCovariance, hU]
    change sineWickCovariance g.value none none (b i) (w k) = C i k
    simp [sineWickCovariance, sineWickWeight, sineWickSite, C]
  have hWord : (subword e addr.1 (0 : Fin 1)).length = e.length := by
    have hs := item5_sum_subword_length e addr.1
    change (∑ i : Fin 1, (subword e addr.1 i).length) = e.length at hs
    simpa only [Fin.sum_univ_one] using hs
  have hFactors :
      addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x =
        jetKernelOneStepDatumNormalization a *
          ((a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
            (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val).det) *
            (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
              (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))) := by
    unfold wickFactor
    dsimp only
    change _ * ((a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
      (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u
          (item5CenteredCovariance g.value (fun i => (item5CenteredChild a mask (U i) i z).1) z)
          (item5CenteredCovariance g.value (fun i => (item5CenteredChild a mask (U i) i z).1) z)
          addr.2.2.2.2) * _) = _
    have hp : (∏ i : Fin (0 + 1), ((subword e addr.1 i).length.factorial : ℂ)) =
        (e.length.factorial : ℂ) := by
      change (∏ i : Fin 1, ((subword e addr.1 i).length.factorial : ℂ)) = _
      rw [Fin.prod_univ_one, hWord]
    simp only [hCov, hm, item5WickMarkCovarianceFactor, hlines, one_mul,
      hp, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
    have hf : (e.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_right_comm ((e.length.factorial : ℂ)⁻¹) (jetKernelOneStepDatumNormalization a)
      (e.length.factorial : ℂ), inv_mul_cancel₀ hf, one_mul]
  obtain ⟨u, -, hu⟩ := wickResidualIntegral_norm_le_at_cube_point h.1.val
    h.1.property a.blackVertex a.whiteVertex C h.2.val
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  rw [hFactors, norm_mul, norm_mul, norm_mul, norm_mul, hε,
    firstTree_unitSign_norm, firstTree_unitSign_norm, one_mul, one_mul]
  change ‖jetKernelOneStepDatumNormalization a‖ *
    (‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val).det‖ *
        renormalizedExternalExtractionCost n) ≤ _
  rw [renormalizedExternalExtractionCost_eq_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact hu.trans ((item5_plainResidual_det_le S a h u b w).trans_eq
    (congrArg (fun v : ℕ => (cΓ * s) ^ v * _) (by omega)))

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
