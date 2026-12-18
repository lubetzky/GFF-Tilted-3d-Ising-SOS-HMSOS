-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
public import TiltedIsing.Impl.RG.FirstStepFamilyMoving
public import TiltedIsing.Impl.RG.FirstStepFamilyScale
import Mathlib.Tactic

/-! # Original-model moving covariance class

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The family is constructed over arbitrary liquid weights;
the original bare-symbol identification is a theorem, not a new premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- **Moving source family of the weights `w` for an admissible witness `W`**: any positive
scale `s` and radius `b` below the fast scale of `W` (the smallness is intrinsic,
"for some witness", never a comparison with a selected constant; Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
noncomputable def kasteleynMovingFastFamilyOf (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W)) :
    DressedDispersionSourceFastFamily where
  source := kasteleynDressedDispersionSourceWith w W
  s₀ := s
  bStar := b
  bStar_pos := hb
  s₀_small := hs
  bStar_small := hbsmall

/-- Moving source family at any sufficiently small positive scale and parameter radius, for the
default witness of the weights. -/
noncomputable def kasteleynMovingFastFamily (w : LiquidHoneycombWeights)
    (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w)) :
    DressedDispersionSourceFastFamily :=
  kasteleynMovingFastFamilyOf w (kasteleynDressedDispersionSourceData w).defaultWitness
    s b hb hs hbsmall

/-- The default family is the general family at the default witness. -/
theorem kasteleynMovingFastFamily_eq_of (w : LiquidHoneycombWeights)
    (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w)) :
    kasteleynMovingFastFamily w s b hb hs hbsmall =
      kasteleynMovingFastFamilyOf w (kasteleynDressedDispersionSourceData w).defaultWitness
        s b hb hs hbsmall := rfl

/-- The general family's physical setup has the original Kasteleyn symbol as bare multiplier. -/
theorem kasteleynMovingFastFamilyOf_mu (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (y : DressedSourceParameter s.1 b) :
    (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y).mu =
      kasteleynSymbol w := by
  funext k
  exact kasteleynBareDispersion_plane w k

/-- The physical setup's bare multiplier is exactly the original Kasteleyn symbol
on the whole momentum plane, including both zeros. -/
theorem kasteleynMovingFastFamily_mu (w : LiquidHoneycombWeights)
    (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (y : DressedSourceParameter s.1 b) :
    (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y).mu =
      kasteleynSymbol w := by
  funext k
  exact kasteleynBareDispersion_plane w k

/-- The moving fast family satisfies the multiplier identity with the original
operator, so the fat determinant denominator is never replaced by `D_y`. -/
theorem kasteleynMovingFastFamily_multiplierIdentity (w : LiquidHoneycombWeights)
    (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (y : DressedSourceParameter s.1 b) (k : ℝ × ℝ) :
    kasteleynSymbol w k * movingFastCovarianceSymbol
      (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y) k =
        1-(physicalDispersionCutoff
          (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y) k : ℂ) := by
  have h := movingFirstIntegration_fastCovariance_fullMultiplierIdentity
    (kasteleynMovingFastFamily w s b hb hs hbsmall) y k
  dsimp only at h
  rw [kasteleynMovingFastFamily_mu] at h
  exact h

/-- One Gram class, chosen before the moving parameter, now has the exact
original Kasteleyn symbol rather than a general bare dispersion. -/
theorem kasteleynMovingFastFamily_covariance (w : LiquidHoneycombWeights)
    (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w)) :
    ∃ C : FirstStepFamilyGramConstants,
      ∃ D : FirstStepFamilyCovariance (DressedSourceParameter s.1 b) C,
      D.symbol = kasteleynSymbol w ∧
      D.multiplier = (fun y => movingFastCovarianceSymbol
        (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y)) ∧
      D.cutoff = (fun y k => (physicalDispersionCutoff
        (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y) k : ℂ)) := by
  obtain ⟨C,D,hD,hm,hc⟩ :=
    firstStepFamilyMoving_covariance (kasteleynMovingFastFamily w s b hb hs hbsmall)
  refine ⟨C,D,hD.trans ?_,hm,hc⟩
  funext k
  exact kasteleynBareDispersion_plane w k

end TiltedIsing.Impl.RG
