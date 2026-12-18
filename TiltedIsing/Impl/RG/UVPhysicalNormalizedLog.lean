-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Normalized Gaussian logarithms and retained field projections -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Grassmann TiltedIsing.Impl.Reference TwoBlock

/-- Applying an augmentation-preserving projection to the Gaussian
finite logarithm gives the physical normalized log in the retained
algebra, as soon as its vacuum is nonzero. -/
theorem packet9UV_projectedGaussianLog_eq_logNormalized
    {b d : ℕ} (hdb : d ≤ b) (R : Algebra b →ₐ[ℂ] Alg d) (W : Algebra b)
    (hR : scalarPart (R W) = grassmannScalarPart b W)
    (hW : grassmannScalarPart b W ≠ 0) :
    R (finiteVolumeConnectedInteraction ((grassmannScalarPart b W)⁻¹ • W)) =
      logNormalized (R W) := by
  let U := (scalarPart (R W))⁻¹ • R W - 1
  have hU : scalarPart U = 0 := by
    simp only [U, map_sub, map_smul, scalarPart_one, smul_eq_mul, hR,
      inv_mul_cancel₀ hW, sub_self]
  let K := 2^(2*b)
  have hK : 4*d ≤ K := by
    have hb := Nat.mul_le_pow (by decide : 2 ≠ 1) (2*b)
    dsimp only [K]
    omega
  let f (j : ℕ) := ((-1 : ℂ)^j / ((j+1 : ℕ) : ℂ)) • U^(j+1)
  have hrange : (Finset.range K).image (fun j => j+1) = (Finset.range (K+1)).erase 0 := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hj
      exact ⟨j-1, by omega, by omega⟩
  have hGaussian :
      R (finiteVolumeConnectedInteraction ((grassmannScalarPart b W)⁻¹ • W)) =
        ∑ j ∈ Finset.range K, f j := by
    have hcard : (Finset.univ : Finset (Finset (Fin (2*b)))).card = K := by
      simp [K, Fintype.card_finset]
    unfold finiteVolumeConnectedInteraction
    simp only [hcard, map_sum, map_smul, map_pow, map_sub, map_one, ← hR]
    rw [← hrange, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, f, U]
  rw [hGaussian]
  change ∑ j ∈ Finset.range K, f j = ∑ j ∈ Finset.range (4*d+2), f j
  let T := max K (4*d+2)
  have htail (i : ℕ) (hi : 4*d ≤ i) : f i = 0 := by
    dsimp only [f]
    rw [pow_eq_zero_of_scalarPart_eq_zero_of_le hU (by omega), smul_zero]
  calc
    _ = ∑ j ∈ Finset.range T, f j :=
      Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi =>
        htail i (hK.trans (Nat.le_of_not_lt fun h => hi (Finset.mem_range.mpr h)))
    _ = _ := (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi =>
      htail i (by simp only [Finset.mem_range, not_lt] at hi; omega)).symm

end TiltedIsing.Impl.RG.Weak51
