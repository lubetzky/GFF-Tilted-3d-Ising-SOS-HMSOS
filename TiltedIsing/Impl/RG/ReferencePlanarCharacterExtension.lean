-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Extending period-subgroup characters

The additive circle is divisible, so a homomorphism from a period subgroup
extends to the ambient lattice. This is the additive form of the character
extension needed by the periodized planar marks.
-/

public section
open CategoryTheory
namespace TiltedIsing.Impl.RG

/-- An additive-circle character on a subgroup extends to the ambient group. -/
theorem referencePlanar_addCircle_character_extend
    {G : Type} [AddCommGroup G] (Γ : AddSubgroup G)
    (χ : Γ →+ AddCircle (1 : ℝ)) :
    ∃ ψ : G →+ AddCircle (1 : ℝ), ∀ x : Γ, ψ x = χ x := by
  let i : AddCommGrpCat.of Γ ⟶ AddCommGrpCat.of G := AddCommGrpCat.ofHom Γ.subtype
  let f : AddCommGrpCat.of Γ ⟶ AddCommGrpCat.of (AddCircle (1 : ℝ)) :=
    AddCommGrpCat.ofHom χ
  haveI : Mono i := (AddCommGrpCat.mono_iff_injective i).2 Subtype.val_injective
  obtain ⟨g, hg⟩ := Injective.factors f i
  refine ⟨g.hom, ?_⟩
  intro x
  exact congrArg (fun k : AddCommGrpCat.of Γ ⟶ AddCommGrpCat.of (AddCircle (1 : ℝ)) => k.hom x) hg

/-- Every unit complex character of a subgroup extends to a unit character of
its ambient group. No finite-index assumption is required. -/
theorem referencePlanar_unit_character_extend
    {G : Type} [AddCommGroup G] (Γ : AddSubgroup G)
    (χ : AddChar Γ ℂ) (hχ : ∀ x, ‖χ x‖ = 1) :
    ∃ ψ : AddChar G ℂ, (∀ x, ‖ψ x‖ = 1) ∧ ∀ x : Γ, ψ x = χ x := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let c : Γ → Circle := fun x => ⟨χ x, by
    change χ x ∈ Metric.sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr (hχ x)⟩
  have hc0 : c 0 = 1 := by apply Subtype.ext; simp [c]
  have hcadd (x y : Γ) : c (x + y) = c x * c y := by
    apply Subtype.ext
    exact χ.map_add_eq_mul x y
  let a : Γ →+ AddCircle (1 : ℝ) := {
    toFun := fun x => e.symm (c x)
    map_zero' := by
      apply e.injective
      simp [e, AddCircle.homeomorphCircle_apply, hc0]
    map_add' := by
      intro x y
      apply e.injective
      simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
      simp only [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
      exact hcadd x y }
  obtain ⟨b, hb⟩ := referencePlanar_addCircle_character_extend Γ a
  let ψ : AddChar G ℂ := {
    toFun := fun x => (AddCircle.toCircle (b x) : ℂ)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by intro x y; simp [AddCircle.toCircle_add] }
  refine ⟨ψ, ?_, ?_⟩
  · intro x; exact Circle.norm_coe _
  · intro x
    change (AddCircle.toCircle (b x) : ℂ) = χ x
    rw [hb x]
    change (AddCircle.toCircle (e.symm (c x)) : ℂ) = χ x
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    change (e (e.symm (c x)) : ℂ) = χ x
    rw [Homeomorph.apply_symm_apply]

end TiltedIsing.Impl.RG
