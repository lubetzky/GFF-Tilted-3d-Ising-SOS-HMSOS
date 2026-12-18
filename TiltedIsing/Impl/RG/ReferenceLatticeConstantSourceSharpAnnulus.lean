-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceProductAssembly
import Mathlib.Tactic

/-! # Uniform absolute bound on a sharp momentum annulus -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The uncut quadratic propagator has uniformly bounded absolute mass on
any annulus of fixed ratio, uniformly over a compact lattice family. -/
theorem referenceLattice_compact_uncut_annulus_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (ω : Bool)
      (R : ℝ), 1 ≤ R → ∀ t : Finset (ℤ × ℤ),
      (∀ k ∈ t, R ≤ momentumNorm (referenceLatticeModeMomentum B k) ∧
        momentumNorm (referenceLatticeModeMomentum B k) ≤ 4 * R) →
      (∑ k ∈ t, ‖referenceLatticeUncutMultiplier B ω k‖ ^ 2) ≤ C := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  refine ⟨17 * C, by positivity, ?_⟩
  intro B hBK hB ω R hR t ht
  have hb := hc B hBK 1 (by norm_num) (4 * R) (by positivity)
  simp only [one_smul, one_mul] at hb
  have hsub : t ⊆ hb.1.toFinset := by
    intro k hk
    apply hb.1.mem_toFinset.mpr
    exact (ht k hk).2
  have hcard : (t.card : ℝ) ≤ C * ((4 * R) ^ 2 + 1) := by
    calc
      _ ≤ (hb.1.toFinset.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (referenceLatticeShiftedBall B (4 * R)).ncard := by
        rw [← Set.ncard_eq_toFinset_card _ hb.1]
      _ ≤ _ := hb.2
  have hp (k : ℤ × ℤ) (hk : k ∈ t) :
      ‖referenceLatticeUncutMultiplier B ω k‖ ^ 2 ≤ R⁻¹ ^ 2 := by
    have hnorm : ‖referenceLatticeUncutMultiplier B ω k‖ =
        (momentumNorm (referenceLatticeModeMomentum B k))⁻¹ := by
      rw [referenceLatticeUncutMultiplier, norm_inv, referenceLatticeDiracDispersion_norm,
        referenceLatticeTorusMomentum_eq_physicalModeMomentum, referenceLattice_complexCoordinate_norm]
    rw [hnorm]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [(ht k hk).1]))
      ((inv_le_inv₀ (by linarith [(ht k hk).1]) (by linarith)).2 (ht k hk).1) 2
  calc
    _ ≤ ∑ _k ∈ t, R⁻¹ ^ 2 := Finset.sum_le_sum hp
    _ = (t.card : ℝ) * R⁻¹ ^ 2 := by simp
    _ ≤ (C * ((4 * R) ^ 2 + 1)) * R⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ 17 * C := by
      have hR0 : R ≠ 0 := by linarith
      have hi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
      have hri : R⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 hR
      have hsq : R⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ R)]
      have heq : (C * ((4 * R) ^ 2 + 1)) * R⁻¹ ^ 2 = C * (16 + R⁻¹ ^ 2) := by
        field_simp
        <;> ring
      rw [heq]
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hsq)]

end TiltedIsing.Impl.RG
