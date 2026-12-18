-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialContraction
public import TiltedIsing.Impl.RG.InfraredTorusPeriodization
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Shell ℓ¹ inputs on every finite lattice torus

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`] uses anchored sums, not volume-normalized averages. Twisted
periodization contracts the actual planar ℓ¹ norm, so the tree convolution
estimate has the same constant on all finite tori, including small ones.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A shell edge on the actual quotient lattice, in the chosen local gauge
of `infraredTwistedPeriodization` (the proof of Corollary 5.35 [`cor:infrared-torus`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def shortMemoryTorusShellEdge
    (D : InfraredShellData) (Γ : AddSubgroup (ℤ × ℤ))
    (phase : Γ → ℂ) (j : ℕ) (flavor : Fin 2)
    (x y : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  infraredTwistedPeriodization Γ phase (shellCovariance D j flavor) (y - x)

/-- Translations of the anchor do not change a finite convolution row sum.
-/
theorem shortMemory_sum_sub_anchor {X : Type*} [AddCommGroup X] [Fintype X]
    (f : X → ℝ) (x : X) : (∑ y, f (y - x)) = ∑ y, f y := by
  let e : X ≃ X :=
    { toFun := fun y => y - x
      invFun := fun y => y + x
      left_inv := fun y => sub_add_cancel y x
      right_inv := fun y => add_sub_cancel_right y x }
  exact e.sum_comp f

/-- Actual twisted shell rows satisfy `C/s_j`, with C chosen before the
volume, shape, twist, scale, flavor and anchor. No condition relating the
torus size to the shell scale is needed for this unweighted ℓ¹ estimate.
-/
theorem shortMemoryTorusShellEdge_uniform_row_bound (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : AddSubgroup (ℤ × ℤ))
      [Fintype ((ℤ × ℤ) ⧸ Γ)] (phase : Γ → ℂ),
      (∀ γ, ‖phase γ‖ = 1) → ∀ j flavor x,
      (∑ y, ‖shortMemoryTorusShellEdge D Γ phase j flavor x y‖) ≤
        C / infraredScale D j := by
  obtain ⟨C, c, hC, hc, hw⟩ := shellCovariance_uniform_weightedL1_zero D
  refine ⟨C, hC, ?_⟩
  intro Γ _ phase hphase j flavor x
  have hdom (z : ℤ × ℤ) : ‖shellCovariance D j flavor z‖ ≤
      Real.exp ((c / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (z.1, z.2))) *
          ‖shellCovariance D j flavor z‖ := by
    apply le_mul_of_one_le_left (norm_nonneg _)
    apply Real.one_le_exp
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hs := (hw j flavor).1.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  unfold shortMemoryTorusShellEdge
  rw [shortMemory_sum_sub_anchor
    (fun y => ‖infraredTwistedPeriodization Γ phase (shellCovariance D j flavor) y‖) x]
  calc
    _ ≤ ∑' z : ℤ × ℤ, ‖shellCovariance D j flavor z‖ :=
      infraredTwistedPeriodization_l1_le Γ phase hphase _ hs
    _ ≤ infraredWeightedL1 (infraredScale D j) c (shellCovariance D j flavor) :=
      hs.tsum_le_tsum hdom (hw j flavor).1
    _ ≤ _ := (hw j flavor).2

end TiltedIsing.Impl.RG
