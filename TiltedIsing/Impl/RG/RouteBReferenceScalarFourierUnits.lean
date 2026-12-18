-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
public import TiltedIsing.Impl.RG.RouteBReferenceShapeFibre
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.Reference.PlaneScalars

/-! # Physical Fourier units on an arbitrary-order scalar allocation -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- After the ordered source test has paid for its factorial, the
incoming Fourier conversions cancel the remaining owner factorials and
the lattice field factorials. The surviving factor is the scalar
physical square times the plane occurrence, center and line factors. -/
theorem packet9RouteB_scalarFourierUnits
    (D : AdaptedInfraredCutoffData) {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let G := packet9RouteBVacuumDatum d
    let s := packet7InitialRadius D / 2
    (((d.r + 1).factorial : ℂ)⁻¹ * ∏ i, ((d.sources i).factorial : ℂ)) *
      (jetKernelOneStepDatumNormalization G.family *
        ∏ i, (((d.fields i).factorial : ℂ) / ((d.sources i).factorial : ℂ)) *
          (packet7C3SeedPhysicalFactor D (d.fields i) : ℂ)) =
      (s : ℂ)^2 * selectedPlaneOccurrenceFactor d *
        (((s ^ 2 : ℝ) : ℂ)^d.r * (((packet7C3Parameters D).sqrtDisc : ℂ) / (s : ℂ))^d.q) := by
  intro G s
  have hFields : ∑ i, d.fields i = 0 + 2 * d.q := by
    have h := Fintype.card_congr d.pick
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hLength (i : Fin (d.r + 1)) : (G.family.words i).length = d.fields i :=
    (G.length i).trans (packet9RouteBVacuumDatum_degree d i)
  have hNorm : jetKernelOneStepDatumNormalization G.family *
      ∏ i, ((d.fields i).factorial : ℂ) = 1 := by
    unfold jetKernelOneStepDatumNormalization
    simp only [G.vacuum, Nat.factorial_zero, Nat.cast_one, hLength, one_div]
    exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d.fields i)))
  have hFac : (∏ i, ((d.sources i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let M := ∏ i, ((d.sources i).factorial : ℂ)
  let P := ∏ i, (packet7C3SeedPhysicalFactor D (d.fields i) : ℂ)
  calc
    _ = (((d.r + 1).factorial : ℂ)⁻¹ *
        (jetKernelOneStepDatumNormalization G.family * ∏ i, ((d.fields i).factorial : ℂ))) *
        ((M * M⁻¹) * P) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv, M, P]
      ring
    _ = _ := by
      rw [hNorm, mul_inv_cancel₀ hFac, mul_one, one_mul, show P =
        _ from prod_packet7C3SeedPhysicalFactor_complex D d.fields 0 d.q hFields]
      simp only [packet7C3SeedPhysicalFactor, pow_zero, mul_one, Complex.ofReal_pow,
        selectedPlaneOccurrenceFactor, Nat.factorial_zero, Nat.cast_one, s]
      ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
