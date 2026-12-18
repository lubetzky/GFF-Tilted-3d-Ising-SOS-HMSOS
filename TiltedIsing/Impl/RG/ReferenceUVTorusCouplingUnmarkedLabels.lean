-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedProductLabels
import Mathlib.Tactic

/-! # Appending one coupling label while retaining the source order -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Move the added coupling label after all existing coupling and
source labels. The two original lists keep their internal order. -/
@[expose] noncomputable def referenceUV_couplingAppendedLabelEquiv (r q : ℕ) :
    Fin ((r+1)+q) ≃ Fin ((r+q)+1) :=
  (finSumFinEquiv (m := r+1) (n := q)).symm.trans
    ((Equiv.sumCongr (finSumFinEquiv (m := r) (n := 1)).symm (Equiv.refl (Fin q))).trans
      ((Equiv.sumAssoc (Fin r) (Fin 1) (Fin q)).trans
        ((Equiv.sumCongr (Equiv.refl (Fin r)) (Equiv.sumComm (Fin 1) (Fin q))).trans
          ((Equiv.sumAssoc (Fin r) (Fin q) (Fin 1)).symm.trans
            ((Equiv.sumCongr (finSumFinEquiv (m := r) (n := q)) (Equiv.refl (Fin 1))).trans
              (finSumFinEquiv (m := r+q) (n := 1)))))))

private theorem couplingAppendedLabelEquiv_base_l (r q : ℕ) (i : Fin r) :
    referenceUV_couplingAppendedLabelEquiv r q
      ((finSumFinEquiv (m := r+1) (n := q)) (.inl (Fin.castSucc i))) =
      Fin.castSucc ((finSumFinEquiv (m := r) (n := q)) (.inl i)) := by
  have hi : Fin.castSucc i = (finSumFinEquiv (m := r) (n := 1)) (.inl i) := rfl
  rw [hi]
  unfold referenceUV_couplingAppendedLabelEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
    Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    Equiv.refl_apply] <;> rfl

private theorem couplingAppendedLabelEquiv_base_r (r q : ℕ) (i : Fin q) :
    referenceUV_couplingAppendedLabelEquiv r q
      ((finSumFinEquiv (m := r+1) (n := q)) (.inr i)) =
      Fin.castSucc ((finSumFinEquiv (m := r) (n := q)) (.inr i)) := by
  unfold referenceUV_couplingAppendedLabelEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
    Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    Equiv.refl_apply] <;> rfl

private theorem couplingAppendedLabelEquiv_mark (r q : ℕ) :
    referenceUV_couplingAppendedLabelEquiv r q
      ((finSumFinEquiv (m := r+1) (n := q)) (.inl (Fin.last r))) = Fin.last (r+q) := by
  have hi : Fin.last r = (finSumFinEquiv (m := r) (n := 1)) (.inr (0 : Fin 1)) := rfl
  rw [hi]
  unfold referenceUV_couplingAppendedLabelEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
    Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    Equiv.refl_apply] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reordering the added even coupling word to the final label
preserves the finite Gaussian cumulant with arbitrary source probes. -/
theorem referenceUV_torusIntegratedBareCumulant_appendCoupling
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    gaussianCovarianceJointCumulant C (fun i : Fin ((r+1)+q) =>
      referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord L hL M v χ φ i)) =
    gaussianCovarianceJointCumulant C (Fin.lastCases (referenceUV_externalSubstitution P V)
      (fun i : Fin (r+q) => referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord
        L hL M v χ φ i))) := by
  intro C V
  let D := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let W (i : Fin (r+q)) := referenceUV_torusIntegratedBareWord L hL M v χ φ i
  let X : Fin ((r+q)+1) → GaussianExternalAlgebra D d :=
    Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
      (referenceUV_externalSubstitution P V) (fun i => referenceUV_externalSubstitution P (W i))
  have he : ∀ i j, Commute (X i) (X j) := by
    intro i
    refine Fin.lastCases (n := r+q) (motive := fun i => ∀ j, Commute (X i) (X j)) ?_ ?_ i
    · intro j
      refine Fin.lastCases (n := r+q) (motive := fun j => Commute (X (Fin.last (r+q))) (X j)) ?_ ?_ j
      · exact Commute.refl _
      · intro l
        simp only [X, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ((referenceDensityTorusInteraction_even_zeroScalar L hL M 1
          (referenceUV_potentialFourier L v)).1.commute (W l)).map _
    · intro k j
      refine Fin.lastCases (n := r+q) (motive := fun j => Commute (X (Fin.castSucc k)) (X j)) ?_ ?_ j
      · simp only [X, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ((referenceUV_torusIntegratedBareWord_even L hL M v hv hev χ φ hφ k).commute V).map _
      · intro l
        simp only [X, Fin.lastCases_castSucc]
        exact ((referenceUV_torusIntegratedBareWord_even L hL M v hv hev χ φ hφ k).commute (W l)).map _
  have H := referenceUV_gaussianCovarianceJointCumulant_equiv C X he
    (referenceUV_couplingAppendedLabelEquiv r q)
  change _ = gaussianCovarianceJointCumulant C X
  refine Eq.trans ?_ H
  apply congrArg (gaussianCovarianceJointCumulant C)
  funext i
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := r+1) (n := q)).surjective i
  rcases z with z | z
  · refine Fin.lastCases (n := r) (motive := fun z =>
      referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord L hL M v χ φ
        ((finSumFinEquiv (m := r+1) (n := q)) (.inl z))) =
      (X ∘ referenceUV_couplingAppendedLabelEquiv r q) ((finSumFinEquiv (m := r+1) (n := q)) (.inl z))) ?_ ?_ z
    · simp only [Function.comp_apply, couplingAppendedLabelEquiv_mark, X, Fin.lastCases_last,
        referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inl, V]
    · intro k
      simp only [Function.comp_apply, couplingAppendedLabelEquiv_base_l, X, Fin.lastCases_castSucc,
        W, referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inl]
  · simp only [Function.comp_apply, couplingAppendedLabelEquiv_base_r, X, Fin.lastCases_castSucc,
      W, referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inr]

end TiltedIsing.Impl.RG
