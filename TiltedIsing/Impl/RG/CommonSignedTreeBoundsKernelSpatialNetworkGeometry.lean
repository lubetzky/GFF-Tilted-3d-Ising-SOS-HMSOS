-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic

/-! # Re-pinning and scale change for the spatial weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Translating all field occurrences preserves the spatial cost used
in the pinned child norm. -/
theorem wickSpatialLength_sites_translate {n : ℕ} (s : ℝ) (x : Fin n → ℤ × ℤ)
    (z : ℤ × ℤ) :
    wickSpatialLength (wickSpatialSites s (fun i => x i + z)) =
      wickSpatialLength (wickSpatialSites s x) := by
  classical
  let e : (ℝ × ℝ) ≃ᵢ (ℝ × ℝ) :=
    ⟨Equiv.addRight (s • rgIntegerDisplacement z), isometry_add_right _⟩
  have hsite (i : Fin n) : e (s • rgIntegerDisplacement (x i)) =
      s • rgIntegerDisplacement (x i + z) := by
    change s • rgIntegerDisplacement (x i) + s • rgIntegerDisplacement z = _
    rw [← smul_add]
    congr 1
    ext <;> simp [rgIntegerDisplacement]
  have hsets : (wickSpatialSites s x).image e = wickSpatialSites s (fun i => x i + z) := by
    simp only [wickSpatialSites, Finset.image_image]
    exact congrArg (fun f : Fin n → ℝ × ℝ => Finset.univ.image f) (funext hsite)
  rw [← hsets]
  exact wickSpatialLength_image_isometry e _

/-- Rescaling a tuple spends the square root of the scale ratio at
any degree, including sectors whose jets already supply the gain. -/
theorem wickSpatialLength_sites_scale_le {n : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (x : Fin n → ℤ × ℤ) :
    wickSpatialLength (wickSpatialSites t x) ≤
      Real.sqrt (t / s) * wickSpatialLength (wickSpatialSites s x) := by
  classical
  let f : (ℝ × ℝ) → (ℝ × ℝ) := fun y => (t / s) • y
  have hsite (i : Fin n) : f (s • rgIntegerDisplacement (x i)) =
      t • rgIntegerDisplacement (x i) := by
    dsimp only [f]
    rw [smul_smul, div_mul_cancel₀ _ hs.ne']
  have hsets : (wickSpatialSites s x).image f = wickSpatialSites t x := by
    simp only [wickSpatialSites, Finset.image_image]
    exact congrArg (fun g : Fin n → ℝ × ℝ => Finset.univ.image g) (funext hsite)
  rw [← hsets]
  have h := wickSpatialLength_image_le (lipschitzWith_smul (β := ℝ × ℝ) (t / s))
    (wickSpatialSites s x)
  simpa only [coe_nnnorm, Real.norm_of_nonneg (div_nonneg ht hs.le)] using h

end TiltedIsing.Impl.RG.Packet3
