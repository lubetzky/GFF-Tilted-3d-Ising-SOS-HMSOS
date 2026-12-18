-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepActualExternalSpatial
public import TiltedIsing.Impl.RG.TorusFirstStepFastSitePairing
import Mathlib.Tactic

/-! # External profile in the actual slow-field change of coordinates -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge

private theorem characterPairSum {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (χ η : AddChar Q ℂ) :
    (∑ z : Q, χ (-z) * η z) = if χ = η then (Fintype.card Q : ℂ) else 0 := by
  classical
  calc
    _ = ∑ z : Q, (η / χ) z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [AddChar.div_apply, AddChar.map_neg_eq_inv]
      ring
    _ = _ := by
      rw [AddChar.sum_eq_ite]
      have he : η / χ = 0 ↔ χ = η := by
        change η / χ = 1 ↔ χ = η
        rw [div_eq_one, eq_comm]
      simp [he]

/-- The periodic-coordinate external convolution value at an actual
mode-quotient displacement. Its modulus is unchanged by the lift gauge. -/
@[expose] noncomputable def torusFirstStepActualExternalQuotientValue {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (j : Fin 2)
    (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℂ :=
  (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℂ)⁻¹ *
    ∑ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      torusFirstStepActualExternalSymbol D y j η * η (-x)

/-- Convolution of the ordinary external profile at a black site
reproduces its original Fourier wave on every retained mode. -/
theorem torusFirstStep_actualExternal_blackWave_eq {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hslow : 0 < torusFirstStepActualModeCutoff D.cutoff y η)
    (b : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    (∑ z, torusFirstStepActualExternalQuotientValue D y 0 (z - b) * η z) = η b := by
  classical
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hcard : Fintype.card Q = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hn : (n : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  let f : Q → ℂ := torusFirstStepActualExternalQuotientValue D y 0
  let s := torusFirstStepActualExternalSymbol (T := T) D y 0
  have hs : s η = 1 := by
    simpa [s, torusFirstStepActualExternalSymbol] using
      torusFirstStep_externalPlateau_of_separation D y hsep η hslow
  have hlocal : (∑ z : Q, f z * η z) = 1 := by
    change (∑ z : Q, ((n : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, s χ * χ (-z)) * η z) = 1
    calc
      _ = (n : ℂ)⁻¹ * ∑ z : Q, ∑ χ : AddChar Q ℂ, s χ * (χ (-z) * η z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = (n : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, s χ * (if χ = η then (Fintype.card Q : ℂ) else 0) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, characterPairSum]
      _ = 1 := by
        simp [hcard, mul_ite, hs, hn]
  calc
    _ = ∑ z : Q, f z * η (z + b) := by
      apply Fintype.sum_equiv (Equiv.subRight b)
      intro z
      simp [f]
    _ = (∑ z : Q, f z * η z) * η b := by
      rw [Finset.sum_mul]
      simp only [AddChar.map_add_eq_mul, mul_assoc]
    _ = η b := by rw [hlocal, one_mul]

/-- The dual (white) Fourier wave uses the reverse displacement with the
same profile. The identity holds before the common white gauge factor. -/
theorem torusFirstStep_actualExternal_whiteWave_eq {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hslow : 0 < torusFirstStepActualModeCutoff D.cutoff y η)
    (b : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    (∑ z, torusFirstStepActualExternalQuotientValue D y 0 (b - z) * η (-z)) = η (-b) := by
  convert torusFirstStep_actualExternal_blackWave_eq D y hsep η hslow (-b) using 1
  apply Fintype.sum_equiv (Equiv.neg _)
  intro z
  rw [Equiv.neg_apply, neg_sub_neg]

end TiltedIsing.Impl.RG
