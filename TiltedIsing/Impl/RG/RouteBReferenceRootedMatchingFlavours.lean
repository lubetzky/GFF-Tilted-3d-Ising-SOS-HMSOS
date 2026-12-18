-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionModeJet

/-! # The surviving line flavours in the rooted placement sum -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- A nonzero matching covariance fixes the black and white labels
by the flavour read at each white slot. -/
theorem vacuumShellMatching_labels_of_ne_zero
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {q : ℕ} (σ : Equiv.Perm (Fin q)) (z : Fin (q+q+0) → JetLeg × Pt)
    (hg : gaussianMomentCoefficient
      (jetKernelOneStepCovariance (sourceRGShellPairing D K).value z) σ ≠ 0)
    (l : Fin (q+q+0)) :
    (z l).1.1 = routedSlotLabels σ
      (fun e => infraredLabelFlavor (z (Fin.natAdd q e)).1.1) Fin.elim0 l := by
  unfold gaussianMomentCoefficient at hg
  have hLine (e : Fin q) :
      (z (Fin.castAdd q (σ e))).1.1.val % 2 = 0 ∧
      (z (Fin.natAdd q e)).1.1.val % 2 = 1 ∧
      infraredLabelFlavor (z (Fin.castAdd q (σ e))).1.1 = infraredLabelFlavor (z (Fin.natAdd q e)).1.1 := by
    have he := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hg).2 e (Finset.mem_univ e)
    by_contra h
    apply he
    simp only [jetKernelOneStepCovariance, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
    exact ite_eq_right h
  refine Fin.addCases (fun t => ?_) (fun t => t.elim0) l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · have h := hLine (σ.symm i)
    rw [Equiv.apply_symm_apply] at h
    simp only [routedSlotLabels, Fin.append_left]
    exact (black_label_eq_of_even _ h.1).symm.trans (congrArg jetBlackLabel h.2.2)
  · simp only [routedSlotLabels, Fin.append_left, Fin.append_right]
    exact (white_label_eq_of_odd _ (hLine i).2.1).symm

/-- After summing absolute placements, the matching still has just one
flavour per line. The white slots determine the flavour key, and terms
whose black slots disagree with that key have zero covariance. -/
theorem vacuumRootedMatching_tsum_eq_flavours
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {I : Type*} {q : ℕ} (σ : Equiv.Perm (Fin q))
    (z : I → Fin (q+q+0) → JetLeg × Pt) (test : I → ℂ) :
    let row (y : I) := test y *
      gaussianMomentCoefficient (jetKernelOneStepCovariance (sourceRGShellPairing D K).value (z y)) σ
    Summable (fun y => ‖row y‖) →
    (∑' y, row y) = ∑ ω : Fin q → Fin 2,
      ∑' y : {y : I // ∀ l, (z y l).1.1 = routedSlotLabels σ ω Fin.elim0 l}, row y.val := by
  classical
  intro row hRow
  let key (y : I) : Fin q → Fin 2 := fun e => infraredLabelFlavor (z y (Fin.natAdd q e)).1.1
  let P (ω : Fin q → Fin 2) (y : I) :=
    ∀ l, (z y l).1.1 = routedSlotLabels σ ω Fin.elim0 l
  have hKey (y : I) (ω : Fin q → Fin 2) (h : P ω y) : key y = ω := by
    funext e
    have hWhite (v : Fin 2) : infraredLabelFlavor (jetWhiteLabel v) = v := by
      fin_cases v <;> decide
    have he := h (Fin.natAdd q e)
    change infraredLabelFlavor (z y (Fin.natAdd q e)).1.1 = ω e
    rw [he]
    change infraredLabelFlavor (routedSlotLabels σ ω Fin.elim0 (Fin.castAdd 0 (Fin.natAdd q e))) = ω e
    simp only [routedSlotLabels, Fin.append_left, Fin.append_right, hWhite]
  have hSupport (y : I) (hy : row y ≠ 0) : P (key y) y := by
    exact vacuumShellMatching_labels_of_ne_zero D K σ (z y) (mul_ne_zero_iff.mp hy).2
  let E := Equiv.sigmaFiberEquiv key
  have hSigma : Summable (fun y : Σ ω, {y // key y = ω} => row y.2.val) :=
    hRow.of_norm.comp_injective E.injective
  rw [← E.tsum_eq row]
  change (∑' y : Σ ω, {y // key y = ω}, row y.2.val) = _
  rw [hSigma.tsum_sigma, tsum_fintype]
  apply Finset.sum_congr rfl
  intro ω _
  let e : {y // P ω y} ≃ {y : {y // key y = ω} // P ω y.val} :=
    { toFun := fun y => ⟨⟨y.val, hKey y.val ω y.property⟩, y.property⟩
      invFun := fun y => ⟨y.val.val, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hSub : Function.support (fun y : {y // key y = ω} => row y.val) ⊆
      {y | P ω y.val} := by
    intro y hy
    change P ω y.val
    exact (congrArg (fun c => P c y.val) y.property).mp (hSupport y.val hy)
  exact (tsum_subtype_eq_of_support_subset hSub).symm.trans (e.tsum_eq _).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
