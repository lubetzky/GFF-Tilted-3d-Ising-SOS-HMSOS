-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPhysicalTrimMass
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

set_option backward.isDefEq.respectTransparency false in
/-- The trim preserves the exterior signs and charge sector.
The sampler acts on relative positions and jet labels in each ordered
color sector before the exterior projection. -/
theorem KernelChart.sourceR_exteriorField (D : KernelChart) (j : ℕ)
    (e : CoefficientRgEdge) (K : SourceRGRawKernel) (hK : SourceRGRawExteriorField K) :
    SourceRGRawExteriorField (D.sourceR j e K) := by
  classical
  letI : JetSamplingKernel := D.sampler
  let L (a : Fin 2 → Fin 4) := sourceBilinearSpatialRemainder D.shell j (bilinear e K a)
  let R := sourceBilinearAlternating L
  have hTwo (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) :
      D.sourceR j e K 2 α x = R (fun i => (α i).1) (fun i => (α i).2)
        (fun i => x i - anchor e) := by
    simp only [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
      sourceRGRawSector, dite_true]
    change K 2 α x + (R _ _ _ - bilinear e K _ _ _) = R _ _ _
    simp only [bilinear, sub_add_cancel, Prod.eta]
    ring
  have hOther (n : ℕ) (hn : n ≠ 2) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      D.sourceR j e K n α x = K n α x := by
    simp [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear, sourceRGRawSector, hn]
  constructor
  · intro n α x π
    by_cases hn : n = 2
    · subst n
      rw [hTwo, hTwo]
      change R ((fun i => (α i).1) ∘ π) ((fun i => (α i).2) ∘ π)
        ((fun i => x i - anchor e) ∘ π) = (π.sign : ℂ) *
          R (fun i => (α i).1) (fun i => (α i).2) (fun i => x i - anchor e)
      exact sourceBilinearAlternating_comp L (fun i => (α i).1) (fun i => (α i).2)
        (fun i => x i - anchor e) π
    · rw [hOther _ hn, hOther _ hn]
      exact hK.1 n α x π
  · intro n α x h
    by_cases hn : n = 2
    · subst n
      let color (i : Fin 2) := (α i).1
      have hColor (π : Equiv.Perm (Fin 2)) : bilinear e K (color ∘ π) = 0 := by
        funext m y
        apply hK.2
        change ∑ i, jetKernelOneStepColorCharge (α (π i)) ≠ 0
        rwa [Equiv.sum_comp π (fun i => jetKernelOneStepColorCharge (α i))]
      have hL (π : Equiv.Perm (Fin 2)) (m : Fin 2 → JetMultiIndex) (y : Fin 2 → ℤ × ℤ) :
          L (color ∘ π) m y = 0 := by
        unfold L sourceBilinearSpatialRemainder
        rw [hColor]
        have hZero (i : RemainderRow) :
            remainderCoefficient D.shell j (0 : (Fin 2 → JetMultiIndex) →
              (Fin 2 → ℤ × ℤ) → ℂ) i = 0 := by
          cases i <;> simp [remainderCoefficient, carried, taylorCoefficient]
        simp [hZero]
      rw [hTwo]
      change ((2 : ℕ).factorial : ℂ)⁻¹ *
        (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
          L (color ∘ π) (fun i => (α (π i)).2) (fun i => x (π i) - anchor e)) = 0
      simp only [hL, mul_zero, Finset.sum_const_zero]
    · rw [hOther _ hn]
      exact hK.2 n α x h

end TiltedIsing.Impl.RG.Packet3
