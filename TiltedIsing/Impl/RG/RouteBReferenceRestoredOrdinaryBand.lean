-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
import TiltedIsing.Impl.Reference.C3SeedRoutedInput
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.JetKernelNormAlgebra
import Mathlib.Tactic

/-! # Conserving Fourier symbols of the restored Route B ordinary seed -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open MeasureTheory

open Classical in
/-- On the conserving first band the restored Route B seed has the C.3
ordinary symbol with the full local subtraction and the normalized
quartic reinserted. This formula includes the quadratic sector. -/
theorem routeBRestoreInitialOrdinaryQuartic_symbol_of_finitePinned
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let ζ := 1 + nativeStepRatio D g 0
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    let N := packet7C3OrdinaryPhysicalCoefficients D ν
    let J := o4PretrimEndpoint D N
    let K := J.normalize ζ
    let X := routeBOrientedTaylorRun A b g c V hfin
    let Y := routeBRestoreInitialOrdinaryQuartic A g X
    let L := JetKernel.localize D.shell.p s ⟨0, 0, packet7C3Quartic D g 0⟩
    (∀ i, momentumNorm (D.A (q i)) < 2 * s) →
    (∑ i, infraredPhysicalMomenta D.shell.p α q i) = 0 →
    J.ReferenceFlavorNeutral →
    (∀ a, IsFiniteMeasure (referencePlanar_endpointMarks N (n+1) a).variation) →
    (∀ a, ∀ᵐ x ∂(referencePlanar_endpointMarks N (n+1) a).variation, x 0 = 0) →
    K.FiniteAt κ ρ s → X.ordinary.FiniteAt κ ρ s →
    Y.ordinary.symbol (n+1) α q =
      if Even (n+2) ∧ InfraredBalancedLabels α ∧ (∑ i, referenceFlavorCharge (α i)) = 0 then
        L.symbol (n+1) α q + ζ⁻¹ ^ ((n+2)/2) * o4ContinuumEndpointSymbol N (n+1) α q -
          (JetKernel.localize D.shell.p s (K.localReadout s)).symbol (n+1) α q
      else 0 := by
  classical
  intro D s ζ ν N J K X Y L hq hzero hJ hPinMass hPin hK hX
  have h := packet7C3FirstSampledInput_symbol_eq_of_physicalFourier D
    (fun j => packet7C3Quartic D g j) (nativeStepRatio D g) ν
    hκ hρ n α q hq hzero hJ hPinMass hPin hK hX
  exact h

/-- The restored seed pays only the local-embedding bound for the
quartic insertion, at the same spatial and degree weights as the
trimmed endpoint. -/
theorem routeBRestoreInitialOrdinaryQuartic_normAt_le
    (A : AdaptedInfraredCutoffData) (g κ ρ : ℝ)
    (X : Item5PrescribedExpansion (physicalKernelChart A false)) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    (routeBRestoreInitialOrdinaryQuartic A g X).ordinary.normAt κ ρ s ≤
      X.ordinary.normAt κ ρ s +
        ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ‖packet7C3Quartic D g 0‖) := by
  intro D s
  let l : JetLocalCoefficients := ⟨0, 0, packet7C3Quartic D g 0⟩
  let K := JetKernel.localize (physicalKernelChart A false).p s l
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hl : (l.magnitude : ℝ) = ‖packet7C3Quartic D g 0‖ := by
    simp [l, JetLocalCoefficients.magnitude]
  change (K.add X.ordinary).normAt κ ρ s ≤ _
  calc
    _ ≤ K.normAt κ ρ s + X.ordinary.normAt κ ρ s :=
      K.add_normAt_le X.ordinary κ ρ s hs.le
    _ ≤ _ := by
      have hK : K.normAt κ ρ s ≤
          ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ‖packet7C3Quartic D g 0‖) := by
        rw [← hl]
        exact JetKernel.localize_normAt_le _ κ ρ s hs l
      rw [add_comm]
      exact add_le_add_right hK _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
