-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SampledCoefficientReadout
public import TiltedIsing.Impl.Reference.C3SeedOrderedFourier
import Mathlib.Tactic

/-! # Native C.3 colours and orientation for the finite-mode readout -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The interleaved native bit is true on the sampled black slots. -/
@[expose] def packet7C3NativeModeColour (a : Fin 4) : Bool :=
  decide (a.val % 2 = 0)

/-- Convert a physical sampled flavour to the oriented native chirality. -/
@[expose] noncomputable def packet7C3NativeModeChirality
    (G : AdaptedInfraredCutoffData) (a : Fin 4) : ℤˣ :=
  if referenceLatticeOrientedFlavor G (infraredLabelFlavor a) = 0 then 1 else -1

/-- The two generator labels invert the ordered C.3 Fourier transport
on every physical slot. -/
theorem packet7C3SeedJetLabel_nativeMode (G : AdaptedInfraredCutoffData) (a : Fin 4) :
    packet7C3SeedJetLabel G (packet7C3NativeModeChirality G a)
      (packet7C3NativeModeColour a) = a := by
  have h (v : Fin 2) :
      (if (if v = 0 then (1 : ℤˣ) else -1) = 1 then (0 : Fin 2) else 1) = v := by
    fin_cases v <;> decide
  unfold packet7C3SeedJetLabel packet7C3NativeModeChirality
  rw [h, referenceLatticeOrientedFlavor_involutive]
  fin_cases a <;> decide

/-- The earlier mode bit selects the opposite native colour for every sampled
slot. This discrepancy occurs before multiplying or contracting any words. -/
theorem packet7C3EarlyModeColour_ne_nativeModeColour (a : Fin 4) :
    decide (a.val % 2 = 1) ≠ packet7C3NativeModeColour a := by
  fin_cases a <;> decide

/-- A sampled field label and one of the retained C.3 antiperiodic modes. -/
abbrev Packet7C3NativeMode (G : AdaptedInfraredCutoffData) (L : ℝ) :=
  Fin 4 × {n : ℤ × ℤ // n ∈ irModes (packet7InitialRadius G) L}

/-- The selected mode in the physical chart of the sampled kernel. -/
@[expose] noncomputable def packet7C3NativeModeMomentum
    (G : AdaptedInfraredCutoffData) (L : ℝ) (x : Packet7C3NativeMode G L) : ℝ × ℝ :=
  (packet7C3Parameters G).modeMomentum L x.2.val

/-- The signed mode generator carries the per-slot colour factor of the
ordered native Fourier readout. -/
@[expose] noncomputable def packet7C3NativeModeGenerator
    (G : AdaptedInfraredCutoffData) (L : ℝ)
    (x : Packet7C3NativeMode G L) :
    TwoBlock.Gen (irDim (packet7InitialRadius G) L) :=
  let p := packet7C3NativeModeColour x.1
  (if p then (1 : ℂ) else -1) •
    Pi.single (TwoBlock.phiIdx
      (irEquiv (packet7InitialRadius G) L (x.2, packet7C3NativeModeChirality G x.1)) p) 1

/-- Finite exterior evaluation using the native mode labels and colour factors.
The reciprocal constraint and ordered-word volume divisor are retained. -/
@[expose] noncomputable def packet7C3CalibratedAntiperiodization
    (G : AdaptedInfraredCutoffData) (L : ℝ) (K : JetKernel G.shell.p) :
    TwoBlock.Alg (irDim (packet7InitialRadius G) L) := by
  classical
  exact packet7C3ModeSymbolPolynomial (M := Packet7C3NativeMode G L) (p := G.shell.p)
    (d := irDim (packet7InitialRadius G) L) Prod.fst (packet7C3NativeModeMomentum G L)
    (packet7C3NativeModeGenerator G L)
    (fun n => (((L : ℂ) ^ 2) ^ (n + 1) * ((n + 2).factorial : ℂ))⁻¹) K.symbol

/-- Reading the signed ordinary sampled measures in the calibrated C.3
mode convention reproduces the finite exterior polynomial. -/
theorem packet7C3ReadSampledOrdinaryMeasures_eq_calibratedAntiperiodization
    (G : AdaptedInfraredCutoffData) (L : ℝ) {K : JetKernel G.shell.p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    packet7C3ReadSampledOrdinaryMeasures (M := Packet7C3NativeMode G L)
      (d := irDim (packet7InitialRadius G) L) (p := G.shell.p)
      Prod.fst (packet7C3NativeModeMomentum G L)
      (packet7C3NativeModeGenerator G L)
      (fun n => (((L : ℂ) ^ 2) ^ (n + 1) * ((n + 2).factorial : ℂ))⁻¹)
      (packet7C3SampledOrdinaryMeasures K) =
      packet7C3CalibratedAntiperiodization G L K := by
  classical
  exact packet7C3ReadSampledOrdinaryMeasures_eq_finiteModePolynomial _ _ _ _ hK hκ hρ hs

end TiltedIsing.Impl.Reference
