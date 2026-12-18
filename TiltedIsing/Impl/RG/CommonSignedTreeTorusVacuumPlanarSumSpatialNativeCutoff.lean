-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCutoff
import Mathlib.Tactic

/-! # The complete native degree cutoff on the finite jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem vacuumPlanarSpatial_outputAlternating_eq_zero_of_repeat
    {n : ℕ} (P : (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (i j : Fin n)
    (hij : i ≠ j) (hα : α i = α j) (hx : x i = x j) :
    jetKernelOneStepAlternating P α x = 0 := by
  have ea : α ∘ Equiv.swap i j = α := funext (Equiv.apply_swap_eq_self hα)
  have ex : x ∘ Equiv.swap i j = x := funext (Equiv.apply_swap_eq_self hx)
  have hs := jetKernelOneStepAlternating_comp P α x (Equiv.swap i j)
  rw [ea, ex, Equiv.Perm.sign_swap hij] at hs
  norm_num at hs
  linear_combination (1 / 2 : ℂ) * hs

private theorem vacuumPlanarSpatial_colorContraction_eq_zero_of_repeat
    {r n : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum r) (K : Fin r → Raw)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (i j : Fin n)
    (hij : i ≠ j) (hα : α i = α j) (hx : x i = x j) :
    sourceRGRawColorContraction g r d K n α x = 0 := by
  by_cases hd : n = d.external
  · subst n
    unfold sourceRGRawColorContraction sourceRGRawSector
    rw [dif_pos (show d.external = firstTreeRoleCount
      (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external from rfl)]
    let P := jetKernelOneStepNormalizedContraction d.family g.value
      (sourceRGRawMaskedInput d.family d.mask K)
    exact vacuumPlanarSpatial_outputAlternating_eq_zero_of_repeat P α x i j hij hα hx
  · unfold sourceRGRawColorContraction sourceRGRawSector
    exact dite_eq_right hd

/-- After applying the original correction field, restricting the output
to the finite jet section enforces the same complete-degree bound.
The carry inherits the finite-degree cutoff, and each contracted term
vanishes on repeated output labels by the original antisymmetrization. -/
theorem vacuumPlanarSpatial_restrictedOrderedField_eq_zero_of_cutoff
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (U : SourceWord → Raw) (e : SourceWord) {n : ℕ}
    (hn : Fintype.card (JetLeg × V) < n) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (hU : U e n α x = 0) :
    vacuumPlanarSpatialRestrict V (orderedField g U) e n α x = 0 := by
  classical
  by_cases hx : ∀ j, x j ∈ V
  · let l (i : Fin n) : JetLeg × V := (α i, ⟨x i, hx i⟩)
    have ht : ¬ Function.Injective l := by
      intro h
      exact (Nat.not_le_of_lt hn) (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective l h)
    obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp ht
    have h (r : ℕ) (d : JetKernelOneStepColorDatum r) (K : Fin r → Raw) :
        sourceRGRawColorContraction g r d K n α x = 0 :=
      vacuumPlanarSpatial_colorContraction_eq_zero_of_repeat g d K α x i j hij
        (congrArg Prod.fst he) (congrArg (fun l : JetLeg × V => l.2.val) he)
    simp only [vacuumPlanarSpatialRestrict, ite_eq_left hx, orderedField, hU, h, allocate,
      mul_zero, Finset.sum_const_zero, tsum_zero, add_zero]
  · exact ite_eq_right hx

end TiltedIsing.Impl.RG.Packet3

