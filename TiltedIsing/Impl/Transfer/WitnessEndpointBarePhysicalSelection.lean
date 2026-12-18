-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSelectionReindex
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
import Mathlib.Tactic

/-! # The actual nonconstant sector of a mixed bare-shell degree block -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Removing the vacuum coefficient from a signed degree block leaves
exactly the selections and colour fibres used in the nonconstant mass
estimate. The removed choices are field-free polynomials, including
those at the marked vertex, so this restriction uses the actual
Grassmann scalar projection (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareDegreeBlock_sub_scalar_eq_colorFiber
    {X : Type*} [Fintype X] {r m d : ℕ}
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × X → Fin m)
    (v : JetLeg × X → GeneratorSpace d)
    (weight : ((i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × X) → ℂ) :
    let I := (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × X
    let black (l : JetLeg × X) := decide (l.1.1.val % 2 = 0)
    let P := ∑ z : I, weight z •
      (let words := fun i => List.ofFn (z i)
       let lab := firstTreeInputSlotLabel words
       finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
         (idx ∘ lab) (idx ∘ lab) (v ∘ lab))
    let slot := jetKernelOneStepInputEnum (fun i => f i + 2)
    let coord (z : I) j := z (slot.symm j).1 (slot.symm j).2
    let color (z : I) i j := black (z i j)
    P - grassmannScalarPart d P • 1 =
      ∑ e : {e // e ∈ jetKernelOneStepRetainedBox f},
        ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
          ∑ c : JetKernelOneStepColorFiber f e.val S, ∑ z : I,
            if color z = c.val then
              let role := jetKernelOneStepInputRole S
                (fun i j => jetKernelOneStepColorRepresentative (c.val i j))
              weight z • finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i + 2))
                role c.property.1 (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
            else 0 := by
  intro I black P slot coord color
  let first : ℂ →ₗ[ℂ] Algebra d := LinearMap.id.smulRight 1
  let R : Algebra d →ₗ[ℂ] Algebra d := LinearMap.id - first.comp (grassmannScalarPart d)
  have hR (a : Algebra d) : R a = a - grassmannScalarPart d a • 1 := rfl
  have hRconst (t : ℂ) : R (t • 1) = 0 := by
    rw [hR, map_smul, grassmannScalarPart_eq_augmentation]
    change t • (1 : Algebra d) - (t • (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) 1) • 1 = 0
    rw [map_one, smul_eq_mul, mul_one, sub_self]
  change R P = _
  rw [show P = _ from witnessEndpoint_bareDegreeBlock_eq_selectionColorSum _ hf C idx v weight]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  let B := JetKernelOneStepColorFiber f e.val S
  let role (b : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) :=
    jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (b i j))
  let F (b : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) : Algebra d :=
    ∑ z : I, R (if color z = b then
      weight z • if h : firstTreeRoleCount (role b) .fastWhite = firstTreeRoleCount (role b) .fastBlack then
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i + 2))
          (role b) h (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
      else 0
    else 0)
  change (∑ b, F b) = _
  have hvalid (c : B) : F c.val =
      ∑ z : I, if color z = c.val then
        weight z • finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i + 2))
          (role c.val) c.property.1 (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z) else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hc : color z = c.val
    · have hbal : firstTreeRoleCount (role c.val) .fastWhite =
          firstTreeRoleCount (role c.val) .fastBlack := c.property.1
      have hpos : 2 ≤ firstTreeRoleCount (role c.val) .external := c.property.2.1
      have hne : firstTreeRoleCount (role c.val) .external ≠ 0 := by omega
      simp only [hc, ite_true, dite_eq_left hbal, map_smul]
      rw [hR, finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C _ _ _ _ _ _ hne,
        zero_smul, sub_zero]
    · simp only [hc, ite_false, map_zero]
  have hvanish (b : (i : Fin (r + 1)) → Fin (f i + 2) → Bool)
      (hb : b ∉ (Finset.univ : Finset B).image Subtype.val) : F b = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    by_cases hc : color z = b
    · rw [ite_eq_left hc]
      by_cases hbal : firstTreeRoleCount (role b) .fastWhite = firstTreeRoleCount (role b) .fastBlack
      · rw [dite_eq_left hbal]
        obtain hz | ⟨c, hc⟩ :=
          finiteVolumeBBF_balancedColor_vacuum_or_chart f e.val S b hf hbal
        · have hzero : firstTreeRoleCount (role b) .external = 0 :=
            (jetKernelOneStepInputRole_external_count S _).trans hz
          rw [finiteVolumeBBFChoicePolynomial_eq_vacuum C _ _ hbal _ _ _ hzero,
            smul_smul]
          exact hRconst _
        · exact (hb (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)).elim
      · rw [dite_eq_right hbal, smul_zero, map_zero]
    · rw [ite_eq_right hc, map_zero]
  calc
    _ = ∑ b ∈ (Finset.univ : Finset B).image Subtype.val, F b :=
      (Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => hvanish b hb)).symm
    _ = ∑ c : B, F c.val :=
      Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
    _ = _ := Finset.sum_congr rfl fun c _ => hvalid c

end TiltedIsing.Impl.Transfer
