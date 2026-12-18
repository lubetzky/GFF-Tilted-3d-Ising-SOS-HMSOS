-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeTrim
import TiltedIsing.Impl.Reference.PositionContactAtomReadout
import Mathlib.Tactic

/-! # Ordered coincidence contacts on a conserving moving coordinate -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Ordered local atoms restore the same contact subtracted by the
one-source Taylor branches. The test is at the moving source transfer,
so the signed contact identity applies to the free and proper unary rows. -/
theorem nativeTransferWord_contact_coord
    (w : Window) {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs)
    (r : ℝ) (hr : 0 < r) [Fact (0 < r*(packet7InitialRadius w.D / 2*w.L))]
    (β : Fin f → Bool × Bool) (q : Fin 1 → ℤ × ℤ)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let geom := nativePositionTrimGeometryT T r hr
    let read := (basis _).coord u
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∑ l : NativePositionLocalLabel 1, read (finiteWindowTransferWord w
      (nativePositionLocalWordLabels.colors 1 l) (nativePositionLocalWordLabels.directions 1 l) q
      (VectorMeasure.dirac 0 (nativePositionContactAmplitude trim geom β 1 U l)))) =
      trim.contactReadT c w.L T r hr a β read U := by
  intro c T a geom read hConserve
  let coeff (l : NativePositionLocalLabel 1) := nativePositionContactAmplitude trim geom β 1 U l
  let localRead (l : NativePositionLocalLabel 1) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a read l (fun _ => []) (fun _ => 0)
  have hAtom (l : NativePositionLocalLabel 1) :
      read (finiteWindowTransferWord w (nativePositionLocalWordLabels.colors 1 l)
        (nativePositionLocalWordLabels.directions 1 l) q (VectorMeasure.dirac 0 (coeff l))) =
      (T : ℂ)^2 * (localRead l * coeff l) :=
    finiteWindowTransferWord_coord_dirac_zero w l (fun _ => []) q (coeff l) u hConserve
  change (∑ l : NativePositionLocalLabel 1, read (finiteWindowTransferWord w
    (nativePositionLocalWordLabels.colors 1 l) (nativePositionLocalWordLabels.directions 1 l) q
    (VectorMeasure.dirac 0 (coeff l)))) = _
  simp_rw [hAtom]
  rw [← Finset.mul_sum]
  cases trim with
  | keep h =>
    have hZero (l : NativePositionLocalLabel 1) : coeff l = 0 := by
      dsimp only [coeff]
      unfold nativePositionContactAmplitude
      split <;> simp [NativePositionTrim.contactAmplitudes]
    simp [hZero, NativePositionTrim.contactReadT]
  | marked hf hm hd =>
    subst f
    let A := nativePositionTrimFirstContact geom (.inr 0) U
    have hCoeff (l : NativePositionLocalLabel 1) :
        coeff l = nativePositionQuadraticContactSign β l (fun _ => []) (fun _ => []) * A := by
      dsimp only [coeff]
      have hList : (NativePositionTrim.marked rfl hm hd).contactAmplitudes geom U =
          [(fun _ => [], A)] := rfl
      unfold nativePositionContactAmplitude
      rw [hList, dite_eq_left (show (2 : ℕ) = nativePositionLocalWordLabels.degree 1 l from rfl)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [dite_eq_left trivial]
      simp only [inv_one, one_pow, one_mul] <;> rfl
    change _ = (T : ℂ)^2 * (nativeCenteredRetainedRead c w.L T a read 2 β 0 * A)
    have hC : nativeCenteredRetainedRead c w.L T a read 2 β 0 =
        nativeOrdinaryLabelledRetainedRead c w.L T a read β (fun _ => []) (fun _ => 0) := by
      simp only [nativeCenteredRetainedRead, nativeOrdinaryLabelledRetainedRead, nativeOrdinaryOccurrenceJet_nil]
      rfl
    rw [hC, nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hCoeff]
    dsimp only [localRead]
    ring
  | quadratic hf hm hd => omega
  | slope hf hm hd => omega
  | quartic hf hm hd => omega

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
