-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedTrimSeries
import TiltedIsing.Impl.Reference.LabelledContacts
import all TiltedIsing.Impl.Reference.PositionContactVariation

/-! # Field-divided one-mark contact mass -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1

/-- The restored atom of the one-mark Taylor batch costs the incoming
row mass times the norm of the actual outgoing inverse divisor.
Its nonzero case has two fields and one source. -/
theorem finiteWindowOneMarkTrim_restoredAtom_mass_le
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ R : ℝ) (hκ : 0 < κ) (hR : 0 < R)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    [Fact (0 < (R/2) * (packet7InitialRadius w.D / 2 * w.L))]
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs) (U : VM f 1) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let ζ := 1 + zAt w g (j+1)
    let G := nativePositionTrimGeometryT T R hR
    let row := finiteWindowOneMarkTrimBranch trim G ζ U (.inr ())
    nativeJetMass T κ ρ (R/2) (R/2) row.1 row.2 ≤
      ‖ζ⁻¹‖ₑ * nativeJetMass T κ ρ R R dirs U := by
  intro T ζ G row
  cases trim with
  | keep h =>
    change nativeJetMass T κ ρ (R/2) (R/2) (fun _ => []) (VectorMeasure.dirac 0
      (ζ⁻¹ ^ (f/2) * 0)) ≤ _
    rw [nativeJetMass_dirac_contact ⟨.inr 0⟩, mul_zero, enorm_zero, mul_zero]
    exact bot_le
  | quadratic _ hm _ => cases hm
  | slope _ hm _ => cases hm
  | quartic _ hm _ => cases hm
  | marked hf _ hd =>
    subst f
    change nativeJetMass T κ ρ (R/2) (R/2) (fun _ => []) (VectorMeasure.dirac 0
      (ζ⁻¹ ^ (2/2) * nativePositionTrimFirstContact G (.inr 0) U)) ≤ _
    rw [nativeJetMass_dirac_contact ⟨.inr 0⟩]
    have hWeight (s : ℝ) (hs : 0 < s) : ρ^2 * (Real.sqrt s)^2 * s / s^2 = ρ^2 := by
      rw [Real.sq_sqrt hs.le]
      field_simp
    have hOrder : ordinaryJetOrder (fun _ : Fin 2 => []) = 0 := by simp [ordinaryJetOrder]
    rw [hOrder, zero_add, pow_one, hWeight (R/2) (half_pos hR)]
    simp only [show (2 : ℕ)/2 = 1 by decide, pow_one, enorm_mul]
    have hContact := nativePositionFirstContactT_enorm_le T κ R hR hκ (.inr 0) U
    calc
      _ ≤ ENNReal.ofReal (ρ^2) * (‖ζ⁻¹‖ₑ * ∫⁻ x,
          referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hContact)
      _ = _ := by
        rw [nativeJetMass, hd, zero_add, pow_one, hWeight R hR]
        ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
