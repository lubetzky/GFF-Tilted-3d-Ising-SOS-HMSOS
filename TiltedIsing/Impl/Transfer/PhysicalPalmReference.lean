-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosLawNode
import TiltedIsing.Impl.Tetris.Sorting

/-! # The actual sorted reference and its common translations
§6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

private theorem palmGraph_of_monotoneSurface (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : HasFiberEnds 2 σ) :
    IsGraphConfiguration σ := by
  have hantiσ : AntitoneIn 2 σ := by
    intro c
    by_cases hc : σ (stepCube c 2) = true
    · have h := hmono (stepCube c 2) 2 hc
      have hstep : stepCube c 2 - TiltedIsing.unitVec 2 = c := by
        rcases c with ⟨x, y, z⟩
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
      rw [hstep] at h
      rw [hc, h]
    · have hfalse : σ (stepCube c 2) = false := Bool.eq_false_of_not_eq_true hc
      simp [AntitoneIn, hfalse]
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hantiω : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hantiσ (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hantiω rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval

/-- The first sorted reference is its actual vertical graph height,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalm_reference_graph {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    rootingT1Config H.1 = occupiedCubeConfiguration (rootingT1Height H.1) := by
  have hH : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  obtain ⟨hm,he,_⟩ := rootingT1_surface_conditions n Θ₁ Θ₂ H.1 hH
  have hg := palmGraph_of_monotoneSurface _ hm (he 2)
  funext c
  exact hg (c.1,c.2.1) c.2.2

private theorem occupied_height_injective {H K : ℤ × ℤ → ℤ}
    (h : occupiedCubeConfiguration H = occupiedCubeConfiguration K) : H = K := by
  funext x
  have he (z : ℤ) : (z < H x) ↔ (z < K x) := by
    have hh := congrFun h (x.1,x.2,z)
    change decide (z < H x) = decide (z < K x) at hh
    constructor
    · intro h
      have ht : decide (z < H x) = true := by simp [h]
      rw [hh] at ht
      simpa using ht
    · intro h
      have ht : decide (z < K x) = true := by simp [h]
      rw [← hh] at ht
      simpa using ht
  by_contra hh
  rcases lt_or_gt_of_ne hh with hl | hl
  · exact (lt_irrefl (H x)) ((he (H x)).mpr hl)
  · exact (lt_irrefl (K x)) ((he (K x)).mp hl)

/-- The actual first-sort reference commutes with all common translations,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalm_reference_translate {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ) :
    rootingT1Height (physicalHmsosTranslate v H.1) =
      physicalHmsosTranslate v (rootingT1Height H.1) := by
  have hH : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  let K : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨physicalHmsosTranslate v H.1,physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩
  apply occupied_height_injective
  rw [← physicalPalm_reference_graph K]
  have ht := (physicalHmsos_class_identification n Θ₁ Θ₂ H.1).2 v hH |>.2
  change rootingT1Config K.1 = physicalHmsosCubeTranslate v (rootingT1Config H.1) at ht
  rw [ht,physicalPalm_reference_graph H]
  funext c
  simp [physicalHmsosCubeTranslate,occupiedCubeConfiguration,physicalHmsosTranslate]
  congr 1
  apply propext
  omega

/-- The sorted reference is nonincreasing along both physical base axes,
§6.2.3 [`sec:hmsos-rooting`] (the reference is monotone). -/
theorem physicalPalm_reference_antitone {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    (∀ y, Antitone (fun x => rootingT1Height H.1 (x,y))) ∧
    (∀ x, Antitone (fun y => rootingT1Height H.1 (x,y))) := by
  have hH : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  have hm := (rootingT1_surface_conditions n Θ₁ Θ₂ H.1 hH).1
  have hg := physicalPalm_reference_graph H
  constructor
  · intro y
    apply antitone_int_of_succ_le
    intro x
    by_contra h
    have hl : rootingT1Height H.1 (x,y) < rootingT1Height H.1 (x+1,y) := by omega
    have ht : rootingT1Config H.1 (x+1,y,rootingT1Height H.1 (x,y)) = true := by
      rw [hg]; simpa [occupiedCubeConfiguration] using hl
    have hh := hm (x+1,y,rootingT1Height H.1 (x,y)) 0 ht
    simpa [TiltedIsing.unitVec,hg,occupiedCubeConfiguration] using hh
  · intro x
    apply antitone_int_of_succ_le
    intro y
    by_contra h
    have hl : rootingT1Height H.1 (x,y) < rootingT1Height H.1 (x,y+1) := by omega
    have ht : rootingT1Config H.1 (x,y+1,rootingT1Height H.1 (x,y)) = true := by
      rw [hg]; simpa [occupiedCubeConfiguration] using hl
    have hh := hm (x,y+1,rootingT1Height H.1 (x,y)) 1 ht
    simpa [TiltedIsing.unitVec,hg,occupiedCubeConfiguration] using hh

/-- As a diagonal translate passes the origin, its sorted reference height
increases strictly. Thus a marked horizontal face has a unique common lift,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalm_reference_diagonal_strictMono {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    StrictMono (fun k : ℤ => rootingT1Height
      (physicalHmsosTranslate (k,k,k) H.1) 0) := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [physicalPalm_reference_translate H,physicalPalm_reference_translate H]
  simp only [physicalHmsosTranslate,Prod.fst_zero,Prod.snd_zero,zero_sub]
  obtain ⟨hx,hy⟩ := physicalPalm_reference_antitone H
  have h₁ := hx (-(k+1)) (show -(k+1) ≤ -k by omega)
  have h₂ := hy (-k) (show -(k+1) ≤ -k by omega)
  dsimp at h₁ h₂
  omega

end
end TiltedIsing.Impl.Transfer
