-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedOutputPhase
import Mathlib.Tactic

/-! # Absolute output fibres of the signed ultraviolet seed -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical

/-- A degree-preserving exterior fibre is indexed by one independent
period for each distinct quotient vertex. The representatives are
absolute and may include any first output cell. -/
@[expose] noncomputable def hmsosSampledUVOutputSupportEquiv
    (T : RGTorusShape) {n : ℕ} (v : Fin n → HexVertex)
    (hv : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ v)) :
    (Fin n → rgPeriodLattice T.basis) ≃
      {S : Finset HexVertex //
        S.image (quotientHex (rgPeriodLattice T.basis)) =
          Finset.univ.image (quotientHex (rgPeriodLattice T.basis) ∘ v) ∧
        Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (S : Set HexVertex)} := by
  let Γ := rgPeriodLattice T.basis
  let proj := quotientHex Γ
  let lift (z : Fin n → Γ) (j : Fin n) : HexVertex := ((v j).1 + (z j).val, (v j).2)
  have hp (z : Fin n → Γ) (j : Fin n) : proj (lift z j) = proj (v j) := by
    apply (quotientHex_eq_iff _ _ _).2
    simpa only [lift, add_sub_cancel_left] using
      And.intro (z j).property (rfl : (v j).2 = (v j).2)
  let pack (z : Fin n → Γ) :
      {S : Finset HexVertex // S.image proj = Finset.univ.image (proj ∘ v) ∧
        Set.InjOn proj (S : Set HexVertex)} :=
    ⟨Finset.univ.image (lift z), by
      refine ⟨?_, ?_⟩
      · rw [Finset.image_image]
        exact congrArg (Finset.univ.image ·) (funext (hp z))
      · intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        rw [hp, hp] at hxy
        exact congrArg (lift z) (hv hxy)⟩
  refine Equiv.ofBijective pack ⟨?_, ?_⟩
  · intro x y hxy
    funext i
    have hsets := congrArg Subtype.val hxy
    change Finset.univ.image (lift x) = Finset.univ.image (lift y) at hsets
    have hi : lift x i ∈ Finset.univ.image (lift y) := by
      rw [← hsets]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hi
    have hij : j = i := hv ((hp y j).symm.trans ((congrArg proj hji).trans (hp x i)))
    subst j
    exact Subtype.ext (add_left_cancel (congrArg Prod.fst hji).symm)
  · intro S
    have existsLift (j : Fin n) : ∃ u ∈ S.val, proj u = proj (v j) := by
      apply Finset.mem_image.mp
      rw [S.property.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    choose u hu hproj using existsLift
    let z (j : Fin n) : Γ :=
      ⟨(u j).1 - (v j).1, ((quotientHex_eq_iff _ _ _).mp (hproj j)).1⟩
    have hl (j : Fin n) : lift z j = u j := by
      apply Prod.ext
      · change (v j).1 + ((u j).1 - (v j).1) = (u j).1
        abel
      · exact ((quotientHex_eq_iff _ _ _).mp (hproj j)).2.symm
    refine ⟨z, Subtype.ext (Finset.ext fun x => ⟨?_, ?_⟩)⟩
    · intro hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hl]
      exact hu j
    · intro hx
      have hpx : proj x ∈ S.val.image proj := Finset.mem_image_of_mem _ hx
      rw [S.property.1] at hpx
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hpx
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      rw [hl]
      exact S.property.2 (hu j) hx ((hproj j).trans hj)

/-- The absolute boundary characters in the retained output chart are
unitary, including at singular unit twists. An exterior ordering sign
can therefore be inserted before taking the absolute fibre mass. -/
theorem hmsosSampledUVAbsoluteOutputPhase_norm
    (T : RGTorusShape) (y : Fin 3 → ℂ) {n : ℕ}
    (colour : Fin n → Bool) (z : Fin n → rgPeriodLattice T.basis) :
    ‖∏ i, torusFirstStepImageBoundaryCharacter T y (colour i) (z i)‖ = 1 := by
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  unfold torusFirstStepImageBoundaryCharacter
  split <;> simp [torusFirstStepOrientationCharacter_norm]

@[simp] theorem hmsosSampledUVOutputSupportEquiv_apply
    (T : RGTorusShape) {n : ℕ} (v : Fin n → HexVertex)
    (hv : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ v))
    (z : Fin n → rgPeriodLattice T.basis) :
    (hmsosSampledUVOutputSupportEquiv T v hv z).val =
      Finset.univ.image (fun j => ((v j).1 + (z j).val, (v j).2)) := rfl

/-- Recover the original spatial vertex and physical colour from the
ordered planar output occurrence. The ordered Fourier position includes
the reflection in the first-step convention. -/
@[expose] def hmsosSampledUVOutputVertex (x : FieldOccurrence) : HexVertex :=
  (-(torusFirstStepModeCoordinates.symm x.2), decide (x.1 = 1))

@[simp] theorem hmsosSampledUVOutputVertex_occurrence (v : HexVertex) :
    hmsosSampledUVOutputVertex (torusFirstStepImageOutputOccurrence v) = v := by
  rcases v with ⟨x, b⟩
  cases b <;> simp [hmsosSampledUVOutputVertex, torusFirstStepImageOutputOccurrence,
    firstTreePlanarOccurrence, torusFirstStepModeCoordinates, selectedPatchFourierCoord]

theorem hmsosSampledUVOutputOccurrence_vertex (x : FieldOccurrence)
    (hx : x.1 = 0 ∨ x.1 = 1) :
    torusFirstStepImageOutputOccurrence (hmsosSampledUVOutputVertex x) = x := by
  rcases x with ⟨a, x⟩
  rcases hx with ha | ha <;> dsimp only at ha <;> subst a <;>
    simp [hmsosSampledUVOutputVertex, torusFirstStepImageOutputOccurrence,
      firstTreePlanarOccurrence, torusFirstStepModeCoordinates, selectedPatchFourierCoord]

/-- The physical row as used by the planar cumulant, parametrized by
independent periods at distinct quotient generators. The equality of
degrees is the exact exterior-algebra test that excludes collisions. -/
@[expose] noncomputable def hmsosSampledUVPhysicalOutputFibre
    (T : RGTorusShape) {n : ℕ} (v : Fin n → HexVertex)
    (hv : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ v)) :
    (Fin n → rgPeriodLattice T.basis) ≃
      {S : Finset FieldOccurrence //
        FirstTreePhysicalSupport S ∧ S.card = n ∧
        S.image (quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex) =
          Finset.univ.image (quotientHex (rgPeriodLattice T.basis) ∘ v)} := by
  let proj := quotientHex (rgPeriodLattice T.basis)
  let U := Finset.univ.image (proj ∘ v)
  let X := {S : Finset HexVertex // S.image proj = U ∧ Set.InjOn proj (S : Set HexVertex)}
  let Y := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.card = n ∧
    S.image (proj ∘ hmsosSampledUVOutputVertex) = U}
  have hU : U.card = n := by
    change (Finset.univ.image (proj ∘ v)).card = n
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let f := torusFirstStepImageOutputOccurrence
  let g := hmsosSampledUVOutputVertex
  have hleft : Function.LeftInverse g f := hmsosSampledUVOutputVertex_occurrence
  have hright (S : Y) (x : FieldOccurrence) (hx : x ∈ S.val) : f (g x) = x :=
    hmsosSampledUVOutputOccurrence_vertex x (S.property.1 x hx)
  let e : X ≃ Y := {
    toFun := fun S => ⟨S.val.image f, by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hx
        cases v'.2 <;> simp [f, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence, *]
      · calc
          _ = S.val.card := Finset.card_image_of_injective _ hleft.injective
          _ = (S.val.image proj).card := (Finset.card_image_of_injOn S.property.2).symm
          _ = n := (congrArg Finset.card S.property.1).trans hU
      · rw [Finset.image_image]
        exact (Finset.image_congr (fun x _ => congrArg proj (hleft x))).trans S.property.1⟩
    invFun := fun S => ⟨S.val.image g, by
      have he : (S.val.image g).image proj = U := by
        rw [Finset.image_image]
        exact S.property.2.2
      have hi : Set.InjOn g (S.val : Set FieldOccurrence) := by
        intro x hx y hy hxy
        rw [← hright S x hx, ← hright S y hy, hxy]
      refine ⟨he, Finset.card_image_iff.mp ?_⟩
      rw [he, hU, Finset.card_image_of_injOn hi, S.property.2.1]⟩
    left_inv := fun S => Subtype.ext (by
      change (S.val.image f).image g = S.val
      rw [Finset.image_image]
      exact (Finset.image_congr (fun x _ => hleft x)).trans Finset.image_id)
    right_inv := fun S => Subtype.ext (by
      change (S.val.image g).image f = S.val
      rw [Finset.image_image]
      exact (Finset.image_congr (hright S)).trans Finset.image_id) }
  exact (hmsosSampledUVOutputSupportEquiv T v hv).trans e

/-- Evaluate the planar coefficient on the actual lifted support before
summing the independent exterior periods. The support-dependent signs
and source amplitudes may be part of `f`. -/
theorem hmsosSampledUVPhysicalOutputFibre_tsum
    (T : RGTorusShape) {n : ℕ} (v : Fin n → HexVertex)
    (hv : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ v))
    (f : Finset FieldOccurrence → ℂ) :
    let Γ := rgPeriodLattice T.basis
    let U := Finset.univ.image (quotientHex Γ ∘ v)
    let Y := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.card = n ∧
      S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) = U}
    (∑' S : Y, f S.val) = ∑' z : Fin n → Γ,
      f (Finset.univ.image (fun j =>
        torusFirstStepImageOutputOccurrence ((v j).1 + (z j).val, (v j).2))) := by
  intro Γ U Y
  let e := hmsosSampledUVPhysicalOutputFibre T v hv
  have hmap (z : Fin n → Γ) : (e z).val = Finset.univ.image (fun j =>
      torusFirstStepImageOutputOccurrence ((v j).1 + (z j).val, (v j).2)) := by
    change (Finset.univ.image (fun j => ((v j).1 + (z j).val, (v j).2))).image
      torusFirstStepImageOutputOccurrence = _
    rw [Finset.image_image]
    rfl
  calc
    _ = ∑' z : Fin n → Γ, f (e z).val := (e.tsum_eq (fun S => f S.val)).symm
    _ = _ := tsum_congr fun z => congrArg f (hmap z)

end TiltedIsing.Impl.Transfer

end
