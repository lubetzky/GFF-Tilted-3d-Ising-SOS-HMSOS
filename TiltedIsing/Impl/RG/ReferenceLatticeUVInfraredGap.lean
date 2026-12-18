-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellBounds
public import TiltedIsing.Impl.RG.ReferenceLatticeMomentumBounds
import Mathlib.Tactic

/-! # Uniform ultraviolet shell estimates across the infrared gap -/

public section

namespace TiltedIsing.Impl.RG

/-- An active shell has a uniform position bound even when its mesh is small.
The antiperiodic momentum gap absorbs the apparent small-mesh loss. -/
theorem referenceLattice_active_shell_compact_position_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ h : ℤ, (2 : ℝ)^h * (t*a) ≤ 1 → (∃ k, referenceLatticeTorusShellCutoff χ (t • B) h k ≠ 0) →
      ∀ ω x, ‖referenceLatticeTorusShellImageKernel χ (t • B) h ω x‖ ≤
        C * (2 : ℝ)^h := by
  obtain ⟨a, D, ha, hD, hb⟩ :=
    referenceLattice_compact_dilated_shell_all_positions_bound χ K hK hdet
  obtain ⟨c, hc, hg⟩ := referenceLattice_compact_active_shell_scale_lower K hK hdet
  let C := D * max 1 ((c*a)⁻¹ ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht h hs ⟨k, hk⟩ ω x
  have hgap := hg B hBK t ht χ h k hk
  have hm : 0 < (2 : ℝ)^h * (t*a) := by positivity
  have hca : 0 < c*a := by positivity
  have hlow : c*a ≤ (2 : ℝ)^h * (t*a) := by nlinarith
  have hinv : ((2 : ℝ)^h * (t*a))⁻¹ ≤ (c*a)⁻¹ :=
    (inv_le_inv₀ hm hca).2 hlow
  have hsq : (((2 : ℝ)^h * (t*a))⁻¹)^2 ≤ ((c*a)⁻¹)^2 :=
    pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hm)) hinv 2
  calc
    _ ≤ D * (2 : ℝ)^h / ((2 : ℝ)^h * (t*a))^2 := hb B hBK t ht h hs ω x
    _ = (D * (2 : ℝ)^h) * (((2 : ℝ)^h * (t*a))⁻¹)^2 := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ (D * (2 : ℝ)^h) * ((c*a)⁻¹)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ C * (2 : ℝ)^h := by
      dsimp [C]
      calc
        _ ≤ (D * (2 : ℝ)^h) * max 1 ((c*a)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ = _ := by ring

/-- If no mode meets the shell, its periodized position kernel vanishes. -/
theorem referenceLattice_shellImageKernel_eq_zero_of_inactive
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h : ℤ) (hh : h ≤ N)
    (hinactive : ∀ k, referenceLatticeTorusShellCutoff χ B h k = 0)
    (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeTorusShellImageKernel χ B h ω x = 0 := by
  have H := referenceLatticeUVSpatialBand_shell_eq_image χ B hB N h hh ω (-x)
  simp only [neg_neg] at H
  rw [← H]
  unfold referenceLatticeUVSpatialBand
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k hk
  have hz := hinactive k.1
  change referenceLatticeShellCutoff χ (referenceLatticeModeMomentum B) h k.1 = 0 at hz
  simp [referenceLatticeShellPropagator, hz]

/-- Small-mesh shell kernels obey the same scale bound as active shells;
inactive shells vanish. The constants are uniform over the shape family. -/
theorem referenceLattice_small_mesh_shell_compact_position_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h : ℤ, h ≤ N →
      (2 : ℝ)^h * (t*a) ≤ 1 → ∀ ω x,
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h ω x‖ ≤ C * (2 : ℝ)^h := by
  obtain ⟨a, C, ha, hC, hb⟩ := referenceLattice_active_shell_compact_position_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N h hh hm ω x
  by_cases hactive : ∃ k, referenceLatticeTorusShellCutoff χ (t • B) h k ≠ 0
  · exact hb B hBK t ht h hm hactive ω x
  · have hz : ∀ k, referenceLatticeTorusShellCutoff χ (t • B) h k = 0 := by
      intro k
      by_contra hk
      exact hactive ⟨k, hk⟩
    rw [referenceLattice_shellImageKernel_eq_zero_of_inactive χ (t • B) hB N h hh hz ω x, norm_zero]
    positivity

end TiltedIsing.Impl.RG
