-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualPeriodPairing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionCoordinates
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation

/-! # Signed repinning of the primitive-zero planar histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

/-- Repinning the reversed quadratic word in each original root history
retains the exterior minus sign and the translation character of the
black-first word. -/
theorem physicalT3_uvPlanarTaggedResidual_swap_repin
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → Raw)
    (J : JetKernel p) (hJ : K 0 = J.value)
    (u v : JetLeg) (x : Pt) (j : OrderedFieldRoot) :
    physicalT3NativeUVPlanarTaggedRoot g K 0 j 2 ![v,u] ![0,-x] =
      -(physicalT3NativeUVPlanarTaggedRoot g K 0 j 2 ![u,v] ![0,x] *
        renormalizedLatticeCharacter (jetWordMomentum p (![u,v] : Fin 2 → JetLeg)) (-x)) := by
  let a : Fin 2 → JetLeg := ![u,v]
  let y : Fin 2 → Pt := ![0,x]
  let z : Fin 2 → Pt := fun l => y l + -x
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have ha : a ∘ σ = ![v,u] := by
    funext l
    fin_cases l <;> simp [a, σ]
  have hz : z ∘ σ = ![0,-x] := by
    funext l
    fin_cases l <;> simp [z, y, σ]
  have hsign : (σ.sign : ℂ) = -1 := by
    rw [show σ = Equiv.swap 0 1 from rfl, Equiv.Perm.sign_swap (by decide)]
    simp
  have hSwap : physicalT3NativeUVPlanarTaggedRoot g K 0 j 2 (a ∘ σ) (z ∘ σ) =
      -physicalT3NativeUVPlanarTaggedRoot g K 0 j 2 a z := by
    rcases j with j | (d | ⟨r,d⟩)
    · change K 0 2 (a ∘ σ) (z ∘ σ) = -K 0 2 a z
      rw [hJ, J.antisymmetric, hsign, neg_one_mul]
    · change physicalT3NativeUVPlanarTaggedColor g d.datum K 0 2 (a ∘ σ) (z ∘ σ) =
        -physicalT3NativeUVPlanarTaggedColor g d.datum K 0 2 a z
      rw [uvResidualSection_taggedColor_perm, hsign, neg_one_mul]
    · change ((r+2).factorial : ℂ)⁻¹ *
          physicalT3NativeUVPlanarTaggedColor g d K 0 2 (a ∘ σ) (z ∘ σ) =
        -(((r+2).factorial : ℂ)⁻¹ * physicalT3NativeUVPlanarTaggedColor g d K 0 2 a z)
      rw [uvResidualSection_taggedColor_perm, hsign, neg_one_mul, mul_neg]
  have hColor {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :
      physicalT3NativeUVPlanarTaggedColor g d K 0 2 a z =
        physicalT3NativeUVPlanarTaggedColor g d K 0 2 a y *
          renormalizedLatticeCharacter (jetWordMomentum p a) (-x) := by
    unfold physicalT3NativeUVPlanarTaggedColor
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    apply sourceRGRawColorContraction_translate g (-x) d
    intro l n b t
    have hzero : (w l).val = 0 := Nat.lt_one_iff.mp (w l).isLt
    simpa only [hzero, hJ] using J.translate n b t (-x)
  have hTranslate : physicalT3NativeUVPlanarTaggedRoot g K 0 j 2 a z =
      physicalT3NativeUVPlanarTaggedRoot g K 0 j 2 a y *
        renormalizedLatticeCharacter (jetWordMomentum p a) (-x) := by
    rcases j with j | (d | ⟨r,d⟩)
    · change K 0 2 a z = K 0 2 a y * _
      rw [hJ]
      exact J.translate 2 a y (-x)
    · exact hColor d.datum
    · simp only [physicalT3NativeUVPlanarTaggedRoot, hColor, mul_assoc]
  rw [ha, hz, hTranslate] at hSwap
  exact hSwap

end TiltedIsing.Impl.RG.Packet3
