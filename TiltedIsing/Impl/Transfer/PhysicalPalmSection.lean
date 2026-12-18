-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmReference

/-! # The horizontal-face section of the diagonal quotient
§6.2.3 [`sec:hmsos-rooting`]. The event asks whether the reference surface has a
horizontal face projecting to the fixed origin triangle. Its lift has reference
height zero at the origin. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical

/-- Commonly lifted pairs with the reference horizontal face over the origin
at height zero, §6.2.3 [`sec:hmsos-rooting`]. The second height is the actual `T₁` image. -/
abbrev PhysicalPalmSection (n Θ₁ Θ₂ : ℕ+) :=
  {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // rootingT1Height H.1 0 = 0}

/-- The source event `A₃(o)`: the diagonal reference has a horizontal face
above the projected origin black triangle, §6.2.3 [`sec:hmsos-rooting`]. Equivalently,
some common diagonal lift has its horizontal graph face above `(0,0)` at
height zero. The graph representation is proved in `physicalPalm_reference_graph`. -/
def physicalPalmEvent {n Θ₁ Θ₂ : ℕ+}
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) : Prop :=
  ∃ H : PhysicalPalmSection n Θ₁ Θ₂, Quotient.mk _ H.1 = q

/-- Shift the physical height and its actual reference by the reference height
at the origin, exactly the displayed common lift at §6.2.3 [`sec:hmsos-rooting`]. -/
def physicalPalmCommonRoot {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : PhysicalPalmSection n Θ₁ Θ₂ := by
  let v : ℤ × ℤ × ℤ := (0,0,-rootingT1Height H.1 0)
  refine ⟨⟨physicalHmsosTranslate v H.1,
    physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2.1 v⟩,?_⟩
  rw [physicalPalm_reference_translate ⟨H.1,H.2.1⟩ v]
  simp [v,physicalHmsosTranslate]
  change rootingT1Height H.1 (0,0) + -rootingT1Height H.1 (0,0) = 0
  omega

/-- Physical vertical rooting and common reference-face rooting are equivalent,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalPalmSectionEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosRoot n Θ₁ Θ₂ ≃ PhysicalPalmSection n Θ₁ Θ₂ where
  toFun := physicalPalmCommonRoot
  invFun H := physicalHmsosRootOfHeight H.1
  left_inv H := by
    apply Subtype.ext
    funext x
    have hz : H.1 0 = 0 := H.2.2
    simp [physicalPalmCommonRoot,physicalHmsosRootOfHeight,physicalHmsosTranslate]
    exact hz
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have ht := congrFun (physicalPalm_reference_translate H.1 (0,0,-H.1.1 0)) 0
    have hroot : (physicalHmsosRootOfHeight H.1).1 =
        physicalHmsosTranslate (0,0,-H.1.1 0) H.1.1 := by
      funext y
      simp [physicalHmsosRootOfHeight,physicalHmsosTranslate,sub_eq_add_neg]
    simp only [physicalHmsosTranslate] at ht
    have hz := H.2
    change rootingT1Height H.1.1 (0,0) = 0 at hz
    simp [physicalPalmCommonRoot,physicalHmsosTranslate,physicalHmsosRootOfHeight]
    have he : rootingT1Height (physicalHmsosRootOfHeight H.1).1 0 = -H.1.1 0 := by
      rw [hroot]
      change rootingT1Height (physicalHmsosTranslate (0,0,-H.1.1 0) H.1.1) 0 = _
      rw [physicalPalm_reference_translate H.1]
      change rootingT1Height H.1.1 (0,0) + -H.1.1 0 = _
      omega
    change rootingT1Height (fun x => H.1.1 x - H.1.1 0) 0 = -H.1.1 0 at he
    rw [he]
    ring

/-- Two reference-face rooted representatives in one diagonal orbit coincide;
uniqueness follows from monotonicity along that diagonal, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalmSection_toOrbit_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (fun H : PhysicalPalmSection n Θ₁ Θ₂ =>
      (Quotient.mk _ H.1 : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂)) := by
  intro H K h
  obtain ⟨k,hk⟩ := Quotient.exact h
  have hmono := physicalPalm_reference_diagonal_strictMono H.1
  have he : rootingT1Height (physicalHmsosTranslate (k,k,k) H.1.1) 0 =
      rootingT1Height (physicalHmsosTranslate (0,0,0) H.1.1) 0 := by
    rw [← hk,K.2]
    have hh : physicalHmsosTranslate (0,0,0) H.1.1 = H.1.1 := by
      funext x
      simp [physicalHmsosTranslate]
    rw [hh,H.2]
  have hk0 : k = 0 := hmono.injective he
  subst k
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simpa [physicalHmsosTranslate] using (congrFun hk x).symm

/-- A marked horizontal-face diagonal class has one and only one common lift,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalPalmEventEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalPalmSection n Θ₁ Θ₂ ≃
      {q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ // physicalPalmEvent q} :=
  Equiv.ofBijective (fun H => ⟨Quotient.mk _ H.1,H,rfl⟩) ⟨
    fun H K h => physicalPalmSection_toOrbit_injective n Θ₁ Θ₂ (congrArg Subtype.val h),by
      rintro ⟨q,H,hH⟩
      exact ⟨H,Subtype.ext hH⟩⟩

/-- The physical root and its reference-rooted common lift have the same actual
excess energy, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalmCommonRoot_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂ (physicalPalmCommonRoot H).1 =
      physicalHmsosAtomWeight β n Θ₁ Θ₂ H := by
  unfold physicalPalmCommonRoot physicalHmsosHeightClassWeight physicalHmsosAtomWeight
  rw [physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2.1]

end
end TiltedIsing.Impl.Transfer
