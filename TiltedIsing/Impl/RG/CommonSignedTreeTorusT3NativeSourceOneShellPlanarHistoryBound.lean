-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellLiftedDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSourcedIdentity
import Mathlib.Tactic

/-! # Absolute planar histories on the receiving quotient -/

public section

namespace TiltedIsing.Impl.RG

/-- The quotient output weight fits the input and line weights of the
unsubtracted planar history. The residual determinant stays inside the
interpolation integral and is bounded by its unit Gram representation. -/
theorem sourcedPlanarHistory_weighted_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n m₀ : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (eOut : Fin m₀ → ℤ × ℤ) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c s : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s)
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let C := jetKernelOneStepCovariance g (fun i => v (Fin.castAdd n i))
    let W := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : (ℤ × ℤ) ⧸ Γ))
        (fun i => ((v (Fin.natAdd (q + q) i)).2 : (ℤ × ℤ) ⧸ Γ)))))
    ‖sourcedResidualIntegral a h C‖ ≤ 1 →
    (s ^ 2)⁻¹ * W * ‖jetKernelOneStepInputProduct a K v *
      sourcedTreeLines a g h v * sourcedResidualIntegral a h C‖ ≤
      sourcedLiftedHistoryMass a h g K e (κ + c) s v := by
  intro C W hGram
  have hweight := sourcedLifted_weight_mul_reserve Γ a h 0 (fun j => (v j).2)
    e eOut hOut κ c s hκ hc hs.le
  dsimp only at hweight
  have hW : 0 ≤ W := Real.exp_nonneg _
  have hWle := le_trans
    (le_mul_of_one_le_right hW (Real.one_le_exp (by positivity))) hweight
  rw [sourcedLiftedHistoryMass_eq_root_area a h g K e (κ + c) s hs v]
  simp only [norm_mul]
  rw [← mul_assoc ((s ^ 2)⁻¹ * W)]
  apply le_trans (mul_le_of_le_one_right (by positivity) hGram)
  rw [show sourcedTreeLines a g h v = contractionCovarianceProduct C h.2.val from rfl]
  calc
    _ = ((s ^ 2)⁻¹ * (‖jetKernelOneStepInputProduct a K v‖ *
        ‖contractionCovarianceProduct C h.2.val‖)) * W := by ring
    _ ≤ _ := by
      simpa only [C, mul_assoc] using
        mul_le_mul_of_nonneg_left hWle (show 0 ≤ (s ^ 2)⁻¹ *
          (‖jetKernelOneStepInputProduct a K v‖ * ‖contractionCovarianceProduct C h.2.val‖)
          from by positivity)

end TiltedIsing.Impl.RG
