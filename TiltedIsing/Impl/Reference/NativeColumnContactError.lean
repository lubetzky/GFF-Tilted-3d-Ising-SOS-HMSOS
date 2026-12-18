-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnReadout
import TiltedIsing.Impl.Reference.NativeColumnShellMass

/-! # Corner errors for signed column limits -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On the actual transfer rows a period-independent bound on the
noncontact mass gives the real-norm corner budget for the signed limit. -/
theorem nativeOutgoingProbe_contactError_norm_le_of_transferReads
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (κ ρ η B : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hη₀ : 0 ≤ η) (hη : η ≤ 1)
    (hB : 0 ≤ B) (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U x
    let Y := nativeReceivingRemainder D g w L j x
    let Q := nativeReceivingLowModeProjection c L (j+1)
    let corners : Finset (ℤ × ℤ) := {(0,0), (-1,0), (0,-1), (-1,-1)}
    (∀ n ∈ corners, n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
    Real.pi / T ≤ η*(R/2) →
    nativeDivisor D g (j+1) ≠ 0 →
    nativeChargeMap c L Y = Y →
    packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
        (new.directions 1 l) (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
        (read (Q (nativeReceivingTransfer D g L j x)))) →
    (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ b : NativePositionLocalLabel 1, l ≠ .contact b},
      nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l.val) (rows 1 l.val)) ≤ ENNReal.ofReal B →
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b
    ‖α - nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x) *
      nativeSourceUnitAtomAmplitude D g (j+1)‖ ≤ (12 * (ρ^2)⁻¹ * B) * η := by
  intro c T R a new rows Y Q corners hModes hPi hd hCharge hTurn hReads hMass b α
  have hFin := hMass.trans_lt ENNReal.ofReal_lt_top
  letI (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :
      IsFiniteMeasure (rows 1 l).variation :=
    nativePositionColumnRowsT_variation_finite_of_noncontactMass labels D g w j L κ ρ
      hκ hρ U x hFin l
  have hTotal := nativePositionColumnRowsT_mass_le_of_transferReads labels D g w j L hL κ ρ
    η hκ hρ hη U x hModes hPi hd hCharge hTurn hReads
  have hErr := nativeOutgoingProbe_contactError_enorm_le_of_centeredMass labels D g w j L
    κ ρ η hρ U x hFin hTotal
  have hBound := hErr.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hMass))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 12*η),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ^2)⁻¹), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hBound
  refine hBound.trans_eq ?_
  ring

end TiltedIsing.Impl.Reference.Packet7R1
