-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellChildShift
import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import Mathlib.Tactic

/-! # Separation of the planar sources from their nonprincipal images

The long-tree argument of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] uses the minimum
period length. For a fixed finite set of planar sites this separation is
available through the existing large-torus threshold (§5.5.2 [`sec:finite-volume-sources`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- In the mode lattice, every nonzero period on a bounded shape has length
at least (N/(6H)) in the product norm. -/
theorem sourcedModePeriod_norm_lower (T : RGTorusShape) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
    (T.scale : ℝ) / (6 * H) ≤ ‖rgIntegerDisplacement γ.val‖ := by
  obtain ⟨v, hv, heq⟩ := γ.property
  change torusFirstStepModeCoordinates v = γ.val at heq
  have hv0 : v ≠ 0 := by
    intro h
    subst v
    exact hγ (Subtype.ext (by simpa using heq.symm))
  have hdist := rgPeriodDistance_lower_of_shape T H hH hshape v hv hv0
  have hu := (periodDistance_comparison true (realHex v) 0).2
  have hn : coordinateLength (realHex v - 0) ≤ 2 * ‖rgIntegerDisplacement γ.val‖ := by
    have hfst := norm_fst_le (rgIntegerDisplacement γ.val)
    have hsnd := norm_snd_le (rgIntegerDisplacement γ.val)
    rw [← heq] at hfst hsnd
    change |(v.1 : ℝ)| ≤ _ at hfst
    change ‖((-v.2 : ℤ) : ℝ)‖ ≤ _ at hsnd
    have hsnd' : |(v.2 : ℝ)| ≤ ‖rgIntegerDisplacement
        (torusFirstStepModeCoordinates v)‖ := by
      simpa only [Int.cast_neg, Real.norm_eq_abs, abs_neg] using hsnd
    rw [← heq]
    simpa only [coordinateLength, sub_zero, realHex, two_mul] using add_le_add hfst hsnd'
  have hdiv : (T.scale : ℝ) / (3 * H) = 2 * ((T.scale : ℝ) / (6 * H)) := by ring
  rw [hdiv] at hdist
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp (hdist.trans (hu.trans hn))

/-- A threshold uniform in words drawn from the fixed source sites. A
nonprincipal image of any such site is at distance at least (N/(8H))
from every original source site. -/
theorem sourcedChildShift_separation_on_large_tori (sites : Finset HexCoord)
    (H : ℝ) (hH : 0 < H) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ x ∈ sites, ∀ y ∈ sites, ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
        (T.scale : ℝ) / (8 * H) ≤ ‖rgIntegerDisplacement (x + γ.val - y)‖ := by
  let M := ∑ x ∈ sites, ‖rgIntegerDisplacement x‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (48 * H * M)
  refine ⟨N₀, ?_⟩
  intro T hN hshape x hx y hy γ hγ
  have hNM : 48 * H * M ≤ (T.scale : ℝ) := hN₀.trans (by exact_mod_cast hN)
  have hM : 2 * M ≤ (T.scale : ℝ) / (24 * H) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith [show 2 * M * (24 * H) = 48 * H * M by ring]
  have hpoint (z : HexCoord) (hz : z ∈ sites) : ‖rgIntegerDisplacement z‖ ≤ M :=
    Finset.single_le_sum (f := fun z => ‖rgIntegerDisplacement z‖)
      (fun z _ => norm_nonneg _) hz
  have hxy : ‖rgIntegerDisplacement (x - y)‖ ≤ (T.scale : ℝ) / (24 * H) := by
    rw [rgIntegerDisplacement_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (hpoint x hx) (hpoint y hy)).trans
      (by simpa only [two_mul] using hM))
  have hsep := sourcedChildShift_separation (torusFirstStepModePeriodLattice T)
    ((T.scale : ℝ) / (6 * H)) ((T.scale : ℝ) / (24 * H))
    (fun p hp h0 => sourcedModePeriod_norm_lower T H hH hshape ⟨p, hp⟩
      (fun h => h0 (congrArg Subtype.val h))) x y γ.val hxy γ.property
    (fun h => hγ (Subtype.ext h))
  convert hsep using 1
  ring

end TiltedIsing.Impl.RG
