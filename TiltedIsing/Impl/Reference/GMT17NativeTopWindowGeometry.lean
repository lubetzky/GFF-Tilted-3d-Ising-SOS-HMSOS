-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKineticMomentBound
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Anchored geometry of a fixed spatial window

If the union of the input supports has bounded diameter and includes
the external anchor, every internal site has a centered representative
in a fixed lattice window. This also applies when only the anchor
survives a contraction.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.Grassmann SiteCluster GMT20Parameters

/-- A bounded full support around an anchor at the origin gives
a common bound on the lifted displacements of every vertex. -/
theorem centeredSiteLift_norm_le_of_anchored_diam (n : ℕ)
    (a : Fin 4) (S : Finset (Fin (2 * (2 * pairCount n))))
    (hroot : chargedExternalLeg n (0, a) ∈ S) (g : Fin (2 * (2 * pairCount n))) (hg : g ∈ S) :
    ‖realPosition (centeredSiteLift ((nativeFastSiteEquiv n).symm (genSite g)).1)‖ ≤
      Metric.diam (↑(S.image (nativeGeneratorPosition n)) :
        Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))) := by
  classical
  have hrootSite : genSite (chargedExternalLeg n (0, a)) = nativeFastSiteEquiv n (0, a) := by
    have he : reduceSite n (0 : Position) = 0 := by simp [reduceSite]
    simp only [chargedExternalLeg, he]
    simp [genSite, (nativeFastSiteEquiv n (0, a)).isLt]
  have hd : dist (nativeGeneratorPosition n g) (nativeGeneratorPosition n (chargedExternalLeg n (0, a))) ≤
      Metric.diam (↑(S.image (nativeGeneratorPosition n)) :
        Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))) :=
    Metric.dist_le_diam_of_mem (S.image (nativeGeneratorPosition n)).finite_toSet.isBounded
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem (nativeGeneratorPosition n) hg))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem (nativeGeneratorPosition n) hroot))
  simpa only [dist_nativeGeneratorPosition, hrootSite, Equiv.symm_apply_apply, sub_zero] using hd

/-- A fixed lattice box has no residue collisions once both of its
side lengths are strictly less than the period. -/
theorem reduceSite_injOn_box (n D : ℕ) (hD : D < n + 2) :
    Set.InjOn (reduceSite n)
      {x : Position | |x.1| ≤ (D : ℤ) ∧ |x.2| ≤ (D : ℤ)} := by
  have haxis (x y : ℤ) (hx : |x| ≤ (D : ℤ)) (hy : |y| ≤ (D : ℤ))
      (he : (x : ZMod (side n)) = (y : ZMod (side n))) : x = y := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (side n)).mp he
    have hs : ((side n : ℕ) : ℤ) = 2 * ((n : ℤ) + 2) := by simp [side]
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    have hb : (y - x).natAbs < (side n : ℤ).natAbs := by omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hb
    omega
  intro x hx y hy hxy
  exact Prod.ext (haxis x.1 y.1 hx.1 hy.1 (congrArg Prod.fst hxy))
    (haxis x.2 y.2 hx.2 hy.2 (congrArg Prod.snd hxy))

/-- Inside a fixed box narrower than a half period, each quotient
distance between two lifted sites agrees with their lattice distance. -/
theorem dist_nativeTorusPoint_eq_box (n D : ℕ) (hD : 2 * D ≤ n + 2)
    (x y : Position)
    (hx : |x.1| ≤ (D : ℤ) ∧ |x.2| ≤ (D : ℤ))
    (hy : |y.1| ≤ (D : ℤ) ∧ |y.2| ≤ (D : ℤ)) :
    dist (taylorTorusPoint (side n : ℝ) (realPosition x))
      (taylorTorusPoint (side n : ℝ) (realPosition y)) =
      ‖realPosition y - realPosition x‖ := by
  have hL : (0 : ℝ) < side n := by exact_mod_cast NeZero.pos (side n)
  have hs : (side n : ℝ) / 2 = (n : ℝ) + 2 := by simp [side]
  have hb {a b : ℤ} (ha : |a| ≤ (D : ℤ)) (hb : |b| ≤ (D : ℤ)) :
      |(b : ℝ) - (a : ℝ)| ≤ (side n : ℝ) / 2 := by
    have ha' : |(a : ℝ)| ≤ (D : ℝ) := by exact_mod_cast ha
    have hb' : |(b : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hb
    have hc : 2 * (D : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hD
    rw [hs]
    exact (abs_sub _ _).trans ((add_le_add hb' ha').trans (by linarith))
  rw [dist_taylorTorusPoint hL, quotientRadius, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, realPosition]
  rw [circDist_eq_abs hL.le (hb hx.1 hy.1), circDist_eq_abs hL.le (hb hx.2 hy.2)]

end TiltedIsing.Impl.Reference.GMT17Native
