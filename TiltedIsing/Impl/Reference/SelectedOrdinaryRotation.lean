-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import all TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import Mathlib.Tactic

/-! # Signed quarter-turn of the native receiving potential -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock

/-- The quarter-turn permutes antiperiodic momentum labels. -/
@[expose] def nativeQuarterTurnPerm : Equiv.Perm (ℤ × ℤ) where
  toFun := nativeQuarterTurn
  invFun n := (n.2, -n.1 - 1)
  left_inv n := by ext <;> simp [nativeQuarterTurn]
  right_inv n := by ext <;> simp [nativeQuarterTurn]

private theorem nativeQuarterTurnPerm_apply (n : ℤ × ℤ) :
    nativeQuarterTurnPerm n = nativeQuarterTurn n := rfl

/-- The quarter-turn acts on plus fields with phase `iω`. -/
@[expose] noncomputable def nativeQuarterTurnAction {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Alg (irDim c L) →ₐ[ℂ] Alg (irDim c L) :=
  nativeMomentumAction nativeQuarterTurnPerm (nativeQuarterTurn_mem_irModes hc hL)
    (Equiv.refl ℤˣ) (fun w => Complex.I * ((w : ℤ) : ℂ))

private theorem nativeQuarterTurn_covariance (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ) (a : Fin (irDim c L)) :
    let w := ((irEquiv c L).symm a).2
    (Complex.I * ((w : ℤ) : ℂ)) * P.shellCovariance c L j z
      (nativeMomentumPerm nativeQuarterTurnPerm (nativeQuarterTurn_mem_irModes hc hL)
        (Equiv.refl ℤˣ) a) = P.shellCovariance c L j z a := by
  obtain ⟨⟨⟨n, hn⟩, w⟩, rfl⟩ := (irEquiv c L).surjective a
  change let a := irEquiv c L (⟨n, hn⟩, w)
    (Complex.I * ((((irEquiv c L).symm a).2 : ℤ) : ℂ)) *
      P.shellCovariance c L j z (nativeMomentumPerm nativeQuarterTurnPerm
        (nativeQuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ) a) =
      P.shellCovariance c L j z a
  dsimp only
  rw [Equiv.symm_apply_apply, nativeMomentumPerm_apply nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ) n hn w]
  exact native_shellCovariance_nativeQuarterTurn P hc hL j z hn w

/-- Quarter-turn symmetry propagates through the actual native IR recursion
from the finite UV restart, with the actual thermodynamic ratio at each step. -/
theorem nativePotential_quarterTurn_of_restart (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (v : GMT20NativePotential) (g : ℂ)
    (hUV : nativeQuarterTurnAction hc hL (gmt20NativeUVRestart P profile c v g L) =
      gmt20NativeUVRestart P profile c v g L) (j : ℕ) :
    nativeQuarterTurnAction hc hL (gmt20NativePotential P profile c v g j L) =
      gmt20NativePotential P profile c v g j L := by
  induction j with
  | zero => exact hUV
  | succ j ih =>
    exact nativePotential_succ_invariant_of_momentumAction P profile nativeQuarterTurnPerm
      (nativeQuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ)
      (fun w => Complex.I * ((w : ℤ) : ℂ)) (native_dispersion_nativeQuarterTurn P L)
      (nativeQuarterTurn_covariance P hc hL) v g j ih

/-- The first slope of the actual finite prepared input is determined by its
second slope if the restart has the signed quarter-turn symmetry. -/
theorem nativePotential_preparedGrad_fst_of_quarterTurn_restart
    (P : GMT20Parameters) (profile : GMT20NativeUVProfile) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hsize : 2 * Real.pi / c ≤ L)
    (v : GMT20NativePotential) (g : ℂ)
    (hUV : nativeQuarterTurnAction hc hL (gmt20NativeUVRestart P profile c v g L) =
      gmt20NativeUVRestart P profile c v g L) (j : ℕ) (z : ℂ) (w : ℤˣ) :
    let X := gmt20NativeShellInput P c L z (gmt20NativePotential P profile c v g j L)
    ((finiteLocalValues c L X).grad w).1 =
      -(Complex.I * ((w : ℤ) : ℂ)) * ((finiteLocalValues c L X).grad w).2 := by
  intro X
  have hV := nativePotential_quarterTurn_of_restart P profile hc hL v g hUV j
  have hraw := nativeFiniteGrad_fst_eq_of_quarterTurn _ w (fun n =>
    twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
      (nativeQuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ) (fun a => Complex.I * ((a : ℤ) : ℂ))
      _ hV n w)
  simp only [X, nativeShellInput_finiteGrad_eq P hc hL hsize, hraw]
  rcases Int.units_eq_one_or w with rfl | rfl <;> norm_num <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
