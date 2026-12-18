-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.RouteBRetainedProbeLimit
public import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
public import TiltedIsing.Impl.RG.DensityPositiveLagZeroOrder

import TiltedIsing.Impl.RG.SelectedMarkedScalarReadout
import all TiltedIsing.Impl.RG.DensitySampledUnitOrders
import TiltedIsing.Impl.Reference.PlaneBirthCarry
import TiltedIsing.Impl.Reference.NativeSeedProbeMass

/-! # Signed zero-momentum read of a plane density word -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open GMT20Parameters

/-- The derivative-free quadratic plane probe reads the signed mass in
outgoing unit normalization. Reversing the two field colours reverses
the sign, and the other chirality pairs have no contribution. -/
theorem packet8Density_planeOutgoingProbe_eq_signedMass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (β : Fin 2 → Bool × Bool)
    (V : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation] :
    let s := packet7InitialRadius D / 2
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let ε : ℂ :=
      if (β 0).1 = decide (w = 1) ∧ (β 1).1 = decide (w = 1) ∧
          (β 0).2 = true ∧ (β 1).2 = false then 1
      else if (β 0).1 = decide (w = 1) ∧ (β 1).1 = decide (w = 1) ∧
          (β 0).2 = false ∧ (β 1).2 = true then -1 else 0
    routeBPlaneOutgoingProbe D g w j a β (fun _ => []) V =
      ε * V Set.univ / nativeSourceUnitAtomAmplitude D g j := by
  intro s a ε
  have hSquare : (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc))^2 =
      s^3 * (packet7C3Parameters D).sqrtDisc :=
    Real.sq_sqrt (mul_nonneg (pow_nonneg (packet7InitialRadius_half_pos D).le 3)
      (packet7C3Parameters D).sqrtDisc_pos.le)
  have hWeight : nativeUVLowestModeTest 0 w β = fun _ => ε := by
    funext y
    exact nativeUVLowestModeTest_zero_eq_components w β y
  have hOrder : ordinaryJetOrder (fun _ : Fin 2 => []) = 0 :=
    (ordinaryJetOrder_eq_zero_iff _).mpr (fun _ => rfl)
  unfold routeBPlaneOutgoingProbe
  rw [dite_eq_left rfl, ite_eq_left hOrder, hWeight, VectorMeasure.integral_const,
    ContinuousLinearMap.mul_apply']
  let B := ((s^3 * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)
  have hA : a⁻¹^2 = B := by
    simp only [a, inv_inv, ← Complex.ofReal_pow, hSquare, B]
  have hAmp : nativeSourceUnitAtomAmplitude D g j =
      nativeDivisor D g j * B⁻¹ * (s : ℂ)^2 := by
    simp only [nativeSourceUnitAtomAmplitude, B, s, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_ofNat]
  change (nativeDivisor D g j)⁻¹ * ((s : ℂ)⁻¹)^2 * a⁻¹^2 * (ε * V Set.univ) =
    ε * V Set.univ / nativeSourceUnitAtomAmplitude D g j
  rw [hA, div_eq_mul_inv (ε * V Set.univ), hAmp, mul_inv_rev, mul_inv_rev, inv_inv, ← inv_pow]
  ring

/-- The ordered birth atom has positive sign. Its uncontracted
field-divided plane read is exactly the direct native carry. -/
theorem packet8Density_planeBirthAtom_read_eq_nativeCarry
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hd : nativeDivisor D g j ≠ 0) (hd' : nativeDivisor D g (j+1) ≠ 0) :
    let s := packet7InitialRadius D / 2
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    routeBPlaneOutgoingProbe D g w (j+1) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
        ((nativeDivisor D g j)⁻¹ * nativeSourceUnitAtomAmplitude D g j)) =
      nativeCarry D j g := by
  intro s a
  rw [packet8Density_planeOutgoingProbe_eq_signedMass]
  simp only [nativePositionLocalPairColors, Matrix.cons_val_zero, Matrix.cons_val_one,
    and_self, ite_true, one_mul,
    VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)]
  apply (div_eq_iff (nativeSourceUnitAtomAmplitude_ne_zero D g (j+1) hd')).2
  exact (nativeSourceUnitAtomAmplitude_divisor_cancel D g j hd).trans
    (nativeSourceUnitAtomAmplitude_divisor_cancel D g (j+1) hd').symm

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open GMT20Parameters Weak51.FiniteWindow.TwoRun

/-- At unit birth the signed plane atom and the sampled zeroth ordinary
order give the same normalized carry, before the contact subtraction. -/
theorem packet8Density_planeBirthAtom_read_eq_sampledZeroOrder
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let B := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let s := packet7InitialRadius D / 2
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    nativeDivisor D g j ≠ 0 → nativeDivisor D g (j+1) ≠ 0 →
    routeBPlaneOutgoingProbe D g w (j+1) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
        ((nativeDivisor D g j)⁻¹ * nativeSourceUnitAtomAmplitude D g j)) =
      (B.withUnitSource j e i i).diagonalOrdinaryOrder j e i 0 / (1 + B.outgoing j) := by
  intro D B w s a hd hd'
  rw [packet8Density_planeBirthAtom_read_eq_nativeCarry D g w j hd hd',
    diagonalOrdinaryOrder_zero_at_unit_birth B rfl j e i,
    packet8Density_restoredUnit_outgoingDivisor_eq_native A b g c V hfin j]
  exact (one_div _).symm

end TiltedIsing.Impl.RG.Packet3
