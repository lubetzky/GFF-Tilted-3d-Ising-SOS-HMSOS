-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingRows
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import Mathlib.Tactic

/-! # Local reference density at a labelled transfer -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The native local density carrying the periodic transfer from the plus
mode (a) to the minus mode (a+n). Both modes must be retained. The area
and divisor are in the units of the native receiving recursion. -/
@[expose] noncomputable def nativeSourceUnitAtTransfer
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (n : ℤ × ℤ) : Alg (irDim (packet7InitialRadius D) L) :=
  let c := packet7InitialRadius D
  (nativeDivisor D g j * ((L : ℂ) ^ 2)⁻¹) •
    ∑ a ∈ irModes c L, phiMode c L true a w * phiMode c L false (a + n) w

/-- At zero transfer the local atom is the unit used for the density recursion. -/
theorem nativeSourceUnitAtTransfer_zero (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    nativeSourceUnitAtTransfer D g w L j 0 = nativeSourceUnit D g w L j := by
  classical
  unfold nativeSourceUnitAtTransfer nativeSourceUnit localQuadratic
  simp only [add_zero, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_smul]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · simp
  · intro v _ hv
    simp [hv]

/-- The antiperiodic parts of the two mode phases cancel. The resulting
translation character depends only on the periodic transfer. -/
theorem nativeOrdinaryTranslate_nativeSourceUnitAtTransfer (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) (n : ℤ × ℤ) (T : ℝ) (z : ℝ × ℝ) :
    nativeOrdinaryTranslate (packet7InitialRadius D) L T z
        (nativeSourceUnitAtTransfer D g w L j n) =
      Complex.exp (referenceDensityTorusRawFourierPhase T 0 (-z) -
        referenceDensityTorusRawFourierPhase T n (-z)) •
        nativeSourceUnitAtTransfer D g w L j n := by
  let q := Complex.exp (referenceDensityTorusRawFourierPhase T 0 (-z) -
    referenceDensityTorusRawFourierPhase T n (-z))
  have hphase (a : ℤ × ℤ) :
      translationPhase T z a * (translationPhase T z (a + n))⁻¹ = q := by
    have h := translationPhase_conserve T z a (a + n) n
    rw [show a - (a + n) + n = 0 by abel] at h
    have hn := translationPhase_ne_zero T z n
    have h0 := translationPhase_ne_zero T z 0
    dsimp only [q]
    rw [Complex.exp_sub]
    change _ = translationPhase T z 0 / translationPhase T z n
    field_simp at h ⊢
    linear_combination h
  unfold nativeSourceUnitAtTransfer
  change _ = q • _
  simp only [map_smul, map_sum, map_mul, nativeOrdinaryTranslate_phiMode,
    Bool.false_eq_true, ite_true, ite_false, smul_mul_smul_comm, hphase]
  rw [smul_comm q (nativeDivisor D g j * ((L : ℂ) ^ 2)⁻¹)]
  simp only [Finset.smul_sum]

end TiltedIsing.Impl.Reference.Packet7R1
