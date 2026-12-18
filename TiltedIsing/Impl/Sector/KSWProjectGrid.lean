-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.KSWGrid
public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceBulk

/-! # Fourier-grid dictionary for the fixed comparison symbols -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open scoped Classical Matrix
open TiltedIsing.Impl.RG

noncomputable section

/-- Reverse the first period when the project basis has negative determinant. -/
def referencePeriodSign (T : RGTorusShape) : ℤ :=
  if 0 < T.basis.a * T.basis.d - T.basis.b * T.basis.c then 1 else -1

/-- Rows encode the project periods after reflecting the second Fourier
coordinate in the reference symbol and choosing positive period order. -/
def referencePeriods (T : RGTorusShape) : PeriodMatrix :=
  let B := T.basis
  let s := referencePeriodSign T
  !![s * B.a, s * B.c; B.b, B.d]

/-- The character in positive row order. -/
def referencePeriodCharacter (T : RGTorusShape) (θ : Circle × Circle) : TorusPoint :=
  ((θ.1 : ℂ) ^ referencePeriodSign T, (θ.2 : ℂ))

/-- The reflected Fourier point for the reference symbol. -/
def referencePoint (z : Circle × Circle) : TorusPoint :=
  ((z.1 : ℂ), (z.2⁻¹ : Circle))

theorem referencePeriods_det (T : RGTorusShape) :
    ((referencePeriods T).det : ℝ) = freeSectorVolume T := by
  let B := T.basis
  let d : ℤ := B.a * B.d - B.b * B.c
  have hd : (referencePeriods T).det = referencePeriodSign T * d := by
    simp only [referencePeriods, Matrix.det_fin_two_of, d]
    ring
  rw [hd, freeSectorVolume_eq_abs_det, ← show (d : ℝ) =
    (B.a : ℝ) * B.d - (B.b : ℝ) * B.c by simp [d], ← Int.cast_abs]
  norm_cast
  change (if 0 < d then 1 else -1) * d = |d|
  split
  · rename_i h
    simp [abs_of_pos h]
  · rename_i h
    simp [abs_of_nonpos (le_of_not_gt h)]

theorem referencePeriods_det_pos (T : RGTorusShape) : 0 < (referencePeriods T).det := by
  have hv : 0 < freeSectorVolume T := by
    let : Nonempty (RGTorusBlackVertex T) := ⟨⟨(0, true), rfl⟩⟩
    unfold freeSectorVolume
    exact_mod_cast Fintype.card_pos (α := RGTorusBlackVertex T)
  exact_mod_cast (referencePeriods_det T).symm ▸ hv

/-- Reflecting and coercing the two Fourier coordinates is injective. -/
theorem referencePoint_injective : Function.Injective referencePoint := by
  intro x y h
  apply Prod.ext
  · exact Circle.coe_injective (congrArg Prod.fst h)
  · exact inv_injective (Circle.coe_injective (congrArg Prod.snd h))

private theorem referencePeriodCharacter_injective (T : RGTorusShape) :
    Function.Injective (referencePeriodCharacter T) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (x.1 : ℂ) ^ referencePeriodSign T = (y.1 : ℂ) ^ referencePeriodSign T at h₁
  apply Prod.ext _ (Circle.coe_injective h₂)
  apply Circle.coe_injective
  unfold referencePeriodSign at h₁
  split at h₁
  · simpa using h₁
  · exact inv_injective (by simpa using h₁)

private theorem referencePeriodCharacter_unit (T : RGTorusShape) (θ : Circle × Circle) :
    unitTorus (referencePeriodCharacter T θ) := by
  rw [referencePeriodCharacter, ← Circle.coe_zpow]
  exact ⟨Circle.norm_coe _, Circle.norm_coe _⟩

private theorem referencePoint_unit (z : Circle × Circle) : unitTorus (referencePoint z) :=
  ⟨Circle.norm_coe _, Circle.norm_coe _⟩

private theorem referencePoint_periods (T : RGTorusShape) (z : Circle × Circle) :
    periods (referencePeriods T) (referencePoint z) =
      referencePeriodCharacter T (freeSectorPeriodCharacter T z) := by
  apply Prod.ext
  · simp only [periods, referencePeriods, referencePoint, referencePeriodCharacter,
      freeSectorPeriodCharacter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Circle.coe_mul, Circle.coe_zpow, Circle.coe_inv, inv_zpow, ← zpow_neg, mul_zpow]
    rw [← zpow_mul, ← zpow_mul]
    congr 2 <;> ring
  · simp only [periods, referencePeriods, referencePoint, referencePeriodCharacter,
      freeSectorPeriodCharacter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Circle.coe_mul, Circle.coe_zpow, Circle.coe_inv, inv_zpow, ← zpow_neg]

/-- The grid for a translated reference factor is the project grid with
the second Fourier coordinate reflected. The first boundary character
is inverted when the first row was reversed. -/
theorem referenceCharacterGrid_eq (T : RGTorusShape) (θ : Circle × Circle) :
    characterGrid (referencePeriods T) (referencePeriodCharacter T θ) =
      (freeSectorCharacterGrid T θ).map ⟨referencePoint, referencePoint_injective⟩ := by
  ext p
  rw [mem_characterGrid_iff (referencePeriods_det_pos T) (referencePeriodCharacter_unit T θ),
    Finset.mem_map]
  constructor
  · rintro ⟨hp, hper⟩
    let a : Circle := ⟨p.1, mem_sphere_zero_iff_norm.mpr hp.1⟩
    let b : Circle := ⟨p.2, mem_sphere_zero_iff_norm.mpr hp.2⟩
    let z : Circle × Circle := (a, b⁻¹)
    have hz : referencePoint z = p := by
      simp only [referencePoint, z, inv_inv]
      exact Prod.ext rfl rfl
    refine ⟨z, mem_freeSectorCharacterGrid.mpr ?_, hz⟩
    apply referencePeriodCharacter_injective T
    rw [← referencePoint_periods, hz, hper]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨referencePoint_unit z, (referencePoint_periods T z).trans
      (congrArg (referencePeriodCharacter T) (mem_freeSectorCharacterGrid.mp hz))⟩

/-- On a nonsingular twist, the sum of the reference factors is half
the logarithm of the fixed KSW product for the reflected grid. -/
theorem referenceLogSum_eq (T : RGTorusShape) (σ : OpenDensitySimplex)
    (θ : Circle × Circle) (hθ : θ ≠ 1) :
    (∑ z ∈ freeSectorCharacterGrid T θ, freeSectorReferenceLogFactor (freeSectorNodeHessian σ) z) =
      Real.log (∏ z ∈ characterGrid (referencePeriods T) (referencePeriodCharacter T θ),
        freeSectorReferenceSymbol (freeSectorNodeHessian σ) z) / 2 := by
  rw [referenceCharacterGrid_eq, Finset.prod_map, Real.log_prod]
  · simp only [freeSectorReferenceLogFactor, referencePoint, Function.Embedding.coeFn_mk,
      Finset.sum_div]
  · intro z hz hzero
    have he := (freeSectorReferenceSymbol_eq_zero_iff (freeSectorNodeHessian_posDef σ) _
      (referencePoint_unit z).1 (referencePoint_unit z).2).mp hzero
    have hz₁ : z = 1 := referencePoint_injective (he.trans (show referencePoint 1 = (1, 1) by
      simp [referencePoint]).symm)
    rw [hz₁, mem_freeSectorCharacterGrid] at hz
    exact hθ (by simpa only [← freeSectorPeriodHom_apply, map_one] using hz.symm)

end

end TiltedIsing.KSWDraft

end
