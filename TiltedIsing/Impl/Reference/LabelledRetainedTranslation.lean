-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledRetainedRead
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import Mathlib.Tactic

/-! # Native translation characters of external derivative-labelled fields -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Translating all restored probes multiplies the exterior coordinate
by the product of its own finite field characters. -/
theorem nativeOrdinaryLabelledRetainedRead_coord_translate (c L T : ℝ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L))) (n : ℕ) (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ))
    (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    let test := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs
    test (fun l => y l + z) =
      (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) * test y := by
  classical
  intro test
  let character := nativeCenteredRetainedTranslation c L T z
  have hprobe (b : Bool × Bool) (d : List (ℝ × ℝ)) (x : ℝ × ℝ) :
      nativeOrdinaryOccurrenceJet c L T a b d (x+z) =
        diagGen character (nativeOrdinaryOccurrenceJet c L T a b d x) := by
    unfold nativeOrdinaryOccurrenceJet
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_smul, diagGen_single_scale, smul_smul, character,
      nativeCenteredRetainedTranslation_phiIdx, Equiv.symm_apply_apply]
    by_cases hb : decide (p.2 = 1) = b.1
    · simp only [ite_eq_left hb]
      have hsign : (if b.2 then x+z else -(x+z)) =
          (if b.2 then x else -x) + (if !b.2 then -z else z) := by
        cases h : b.2 <;> simp [h, add_comm]
      have hphase (x y : ℝ × ℝ) :
          referenceDensityTorusRawFourierPhase T p.1.val (x+y) =
            referenceDensityTorusRawFourierPhase T p.1.val x +
              referenceDensityTorusRawFourierPhase T p.1.val y := by
        simp only [referenceDensityTorusRawFourierPhase, Prod.fst_add, Prod.snd_add]
        push_cast
        ring
      rw [hsign, hphase, Complex.exp_add]
      exact congrArg (fun v : ℂ => v • (Pi.single (phiIdx (irEquiv c L p) (!b.2)) 1 : Gen _))
        (by ring)
    · simp only [ite_eq_right hb, zero_mul]
  unfold test nativeOrdinaryLabelledRetainedRead
  simp_rw [hprobe]
  rw [show ExteriorAlgebra.ιMulti ℂ n (fun l =>
      diagGen character (nativeOrdinaryOccurrenceJet c L T a (β l) (dirs l) (y l))) =
      torus character (ExteriorAlgebra.ιMulti ℂ n (fun l =>
        nativeOrdinaryOccurrenceJet c L T a (β l) (dirs l) (y l))) by
    rw [torus, ExteriorAlgebra.map_apply_ιMulti]
    rfl]
  exact repr_torus character _ u

/-- Every momentum-neutral exterior coordinate defines a translation
invariant readout of the retained word. -/
theorem nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral (c L T : ℝ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hu : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (n : ℕ) (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    let test := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs
    test (fun l => y l + z) = test y := by
  intro test
  exact (nativeOrdinaryLabelledRetainedRead_coord_translate c L T a u n β dirs y z).trans
    (by rw [hu z, one_mul])

end TiltedIsing.Impl.Reference.Packet7R1
