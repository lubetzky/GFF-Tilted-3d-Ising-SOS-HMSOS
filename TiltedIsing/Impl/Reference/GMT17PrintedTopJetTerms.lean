-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopSplit
public import TiltedIsing.Impl.Reference.GMT17PrintedTopCertificate
public import TiltedIsing.Impl.Reference.GMT17PrintedTrajectory
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourProbe
import all TiltedIsing.Impl.Reference.GMT17NativePlaneConservingReadouts
import Mathlib.Tactic

/-! # Signed bare external factors for the first printed jets -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The conserving pair with two color-1 bare external fields has the
two signed packet assignments in (6.17), p. 49. The first slot carries
the compensating momentum and the second slot carries `(t,0)`. -/
theorem bareDiagonalWord_horizontal (x y : Position) (t : ℝ) :
    wordSymbol ![bareFieldAt x, bareFieldAt y] (fun _ => 0)
      (conservingMomenta (horizontal t)) =
      positionCharacter (t, 0) x * positionCharacter (-t, 0) y -
        positionCharacter (t, 0) y * positionCharacter (-t, 0) x := by
  simp [wordSymbol, Matrix.det_fin_two, fieldSymbol_bareFieldAt, conservingMomenta,
    horizontal, fermiPrefactor, fermiPhase, fermiPoint, positionCharacter]
  ring

/-- The horizontal derivative of one signed bare two-leg word, in the
kernel convention of (6.17), p. 49, and (6.21), p. 49, is
(i(x_1-y_1)). The inverse two cancels the two exterior assignments. -/
theorem bareDiagonalWord_hasDerivAt (x y : Position) :
    HasDerivAt (fun t : ℝ => (2 : ℂ)⁻¹ *
      wordSymbol ![bareFieldAt x, bareFieldAt y] (fun _ => 0) (conservingMomenta (horizontal t)))
      (Complex.I * ((x - y).1 : ℂ)) 0 := by
  have hpos (r : Position) :
      HasDerivAt (fun t : ℝ => positionCharacter (t, 0) r) (Complex.I * (r.1 : ℂ)) 0 := by
    simpa [positionCharacter] using horizontalCharacter_hasDerivAt r 0
  have hneg (r : Position) :
      HasDerivAt (fun t : ℝ => positionCharacter (-t, 0) r) (-(Complex.I * (r.1 : ℂ))) 0 := by
    have hchar (t : ℝ) : positionCharacter (t, 0) (-r) = positionCharacter (-t, 0) r := by
      simp [positionCharacter]
    simpa only [hchar, Prod.fst_neg, Int.cast_neg, mul_neg] using hpos (-r)
  simp_rw [bareDiagonalWord_horizontal]
  have hp := ((hpos x).mul (hneg y)).sub ((hpos y).mul (hneg x))
  convert hp.const_mul ((2 : ℂ)⁻¹) using 1
  simp [positionCharacter]
  ring

/-- A point quartet at zero relative momenta has exactly the signed
permutation weight of (6.33), p. 51. In the pinned kinetic-certificate
coordinates its first position is the origin. -/
theorem quarticWord_zero_eq_orderedWeight (w : Fin 4 → Leg) (hw : (w 0).1 = 0) :
    wordSymbol (fun i => planeFieldAt (w i)) id 0 = planeTopOrderedQuarticWeight w := by
  classical
  let c : Fin 4 → Fin 4 := fun i => (w i).2
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i t => if c i = t then 1 else 0
  have he : wordSymbol (fun i => planeFieldAt (w i)) id 0 = M.det := by
    unfold wordSymbol
    congr 1
    ext i t
    simp [fieldSymbol, planeFieldAt, Finsupp.linearCombination, positionCharacter, M, c]
  rw [he, planeTopOrderedQuarticWeight]
  by_cases hc : Function.Injective c
  · rw [dite_eq_left ⟨hw, hc⟩]
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective c hc.bijective_of_finite
    have hm : M = (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix σ id := by
      ext i t
      simp [M, σ, Matrix.one_apply, eq_comm]
    rw [hm, Matrix.det_permute, Matrix.det_one, mul_one]
  · rw [dite_eq_right (fun h => hc h.2)]
    obtain ⟨i, t, hit, hne⟩ := Function.not_injective_iff.mp hc
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp only [M, Matrix.of_apply, hit]

/-- The explicit first-shell certificate transfers to the tested
trajectory once the two whole-tree top jets have been identified.
Only a first-step identification is used. -/
theorem first_ne_initial_of_printed_top_jets :
    ∃ r > 0, ∀ a : ℝ, 0 < |a| → |a| < r → ∀ w,
      HasPrintedTrajectory a w →
      (∀ U ell z, Step a 0 (fun _ => (bareCoordinate a, 0)) U → Jets 1 U ell z →
        (ell : ℂ) = (bareCoordinate a : ℂ) + planeEll (planeFastContribution 0 (planeBare a)) ∧
        (z : ℂ) = planeRatio (planeFastContribution 0 (planeBare a))) →
      w 1 ≠ w 0 := by
  obtain ⟨r, hr, hcert⟩ := first_ne_initial_of_top_jets
  refine ⟨r, hr, fun a ha har w hw hb => ?_⟩
  obtain ⟨h0, U, ell, z, hU, hj, _, h1⟩ := hw.first_readout
  obtain ⟨he, hz⟩ := hb U ell z hU hj
  rw [h0, h1]
  exact hcert a ha har ell z he hz

end TiltedIsing.Impl.Reference.GMT17Printed
