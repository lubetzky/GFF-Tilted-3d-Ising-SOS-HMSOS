-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearSplit
import Mathlib.Tactic

/-! # Absolute assignment sums for the two localized orderings -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- On a selected marked datum the shell bound controls the complete
absolute assignment sum before any external low test. This retains the
convergence needed to add the two signed marked orderings
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedBilinearAssignments_summable_of_centeredInputs
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N) :
    Summable fun v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) =>
      ‖jetKernelOneStepInputProduct d.family (sourceRGRawLocalizedBilinearInput d root b U) v *
        renormalizedVertexCumulant d.family (fun i j =>
          g.value (v (sourceBlackBlock d.pairs d.external i))
            (v (sourceWhiteBlock d.pairs d.external j)))‖ := by
  apply sourceRGCompletePairing_summable_of_labelSums
  intro α
  let i := (d.family.words root).get (b 0)
  let l := (d.family.words root).get (b 1)
  let a := fun j => α ((d.family.words root).get j)
  let c := jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) d.family
  let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    renormalizedVertexCumulant d.family (fun f j => g.value
      (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
  let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
  let z (x : X) := fun j => (α j, x j)
  let F (x : X) := jetKernelOneStepInputProduct d.family
    (sourceRGRawLocalizedBilinearInput d root b U) (z x) * V (z x)
  change Summable fun x : X => ‖F x‖
  have hc : c ≠ 0 := by
    unfold c jetKernelOneStepDatumNormalization
    exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero d.external)
      (Finset.prod_ne_zero_iff.mpr fun v _ => by
        exact_mod_cast Nat.factorial_ne_zero (d.family.words v).length)
  have hroot (x : X) :
      sourceRGRawLocalizedBilinearInput d root b U root a
        (fun j => x ((d.family.words root).get j)) =
      if (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧ d.mask root a then
        let K (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput d.family d.mask U root a (y ∘ b.symm)
        K ![x i, x l] - sourceBilinearLocal K ![x i, x l]
      else 0 := by
    unfold sourceRGRawLocalizedBilinearInput
    rw [Function.update_self]
    have hx : (fun t => x ((d.family.words root).get (b t))) = ![x i, x l] := by
      funext t
      fin_cases t <;> rfl
    let K (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput d.family d.mask U root a (y ∘ b.symm)
    change (if (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧ d.mask root a then
        K (fun t => x ((d.family.words root).get (b t))) -
          sourceBilinearLocal K (fun t => x ((d.family.words root).get (b t))) else 0) = _
    rw [hx]
  rw [show (fun x : X => ‖F x‖) = fun x => ‖c‖⁻¹ * ‖c * F x‖ by
    funext x
    rw [norm_mul c, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]]
  apply Summable.mul_left
  by_cases hg : (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧ d.mask root a
  · obtain ⟨hcov, hOrd, hMark⟩ := hU.unweightedMasses_of_scale G.scale_pos hs₁ hb₀
    have h := (d.bilinearTest_absolute_and_centered_of_shellControl g G hs₁ root b α
      hg.1 hg.2.1 hg.2.2 U 0 pivot hcov hOrd hMark).1
    refine h.congr fun x => congrArg norm ?_
    unfold F jetKernelOneStepInputProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    change _ = c * ((sourceRGRawLocalizedBilinearInput d root b U root a
      (fun j => x ((d.family.words root).get j)) * _) * V (z x))
    rw [hroot, ite_eq_left hg]
    have hOrdinary :
        (∏ u ∈ Finset.univ.erase root, sourceRGRawLocalizedBilinearInput d root b U u
          (fun j => (z x ((d.family.words u).get j)).1)
          (fun j => (z x ((d.family.words u).get j)).2)) =
        ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput d.family d.mask U u
          (fun j => α ((d.family.words u).get j))
          (fun j => (sourceRGMarkedOccurrenceAssignment (z x) i l 0
            ((d.family.words u).get j)).2) := by
      apply Finset.prod_congr rfl
      intro u hu
      have hne := Finset.ne_of_mem_erase hu
      simp only [sourceRGRawLocalizedBilinearInput, Function.update_of_ne hne]
      congr 1
      funext j
      exact congrArg Prod.snd
        (sourceRGCenteredMarkedWord_ordinarySlot d.family (z x) root u hne (b 0) (b 1) j 0).symm
    rw [hOrdinary]
    dsimp only
    change _ * (c * _ * V (z x)) = c * ((_ * _) * V (z x))
    ac_rfl
  · have hz (x : X) : F x = 0 := by
      unfold F jetKernelOneStepInputProduct
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
      change (sourceRGRawLocalizedBilinearInput d root b U root a
        (fun j => x ((d.family.words root).get j)) * _) * V (z x) = 0
      rw [hroot, ite_eq_right hg, zero_mul, zero_mul]
    simp only [hz, mul_zero, norm_zero, summable_zero]

end TiltedIsing.Impl.RG
