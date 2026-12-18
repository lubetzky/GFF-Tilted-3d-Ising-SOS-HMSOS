-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
public import TiltedIsing.Impl.Reference.PlaneKineticContactSum
import all TiltedIsing.Impl.Reference.C3QuarticSampledShell
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-! # The pure prescribed scalar as a quadratic symbol difference -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The positive native chirality reads the common scalar of the actual
unrescaled pure reference kernel. The adapted second axis has dispersion
`√Δ` at unit momentum, and subtraction at zero removes the mass term.
The phase and finiteness hypotheses are supplied by the guarded pure
reference prefix. -/
theorem criticalComplexPrefixScalar_mul_sqrtDisc_eq_of_symbolPhases
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q z : Fin (j + 1) → ℂ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    let s := infraredScale D.shell (j + 1)
    let w := referenceLatticeOrientedFlavor D 0
    let P := packet7C3Parameters D
    let L := JetKernel.localize D.shell.p s (K.localReadout s)
    K.FiniteAt κ ρ s →
    K.ReferenceSymbolPhaseAt .quarterTurn D j →
    K.ReferenceSymbolPhaseAt .reflection D j →
    criticalComplexPrefixScalar D j (q, z) * (P.sqrtDisc : ℂ) =
      L.symbol 1 (jetQuadraticLabels w) (fun _ => P.chart (0, 1)) -
        L.symbol 1 (jetQuadraticLabels w) (fun _ => 0) := by
  intro K s w P L hfin hrot href
  obtain ⟨a, ha⟩ := hfin.referenceCommonSlope_of_symbolPhases hκ hρ hrot href
  have hne : linearDispersion D.shell 0 (jetMomentumBasis 0) ≠ 0 := by
    intro hh
    have hP := D.linear_plus_coordinates (jetMomentumBasis 0)
    rw [hh] at hP
    have h0 : D.A (jetMomentumBasis 0) = 0 := by
      apply Prod.ext
      · simpa using (congrArg Complex.re hP).symm
      · simpa [Complex.mul_im] using (congrArg Complex.im hP).symm
    have he := D.A.injective (h0.trans D.A.map_zero.symm)
    have he' := congrArg Prod.fst he
    norm_num [jetMomentumBasis] at he'
  have hscalar : criticalComplexPrefixScalar D j (q, z) = a := by
    rw [criticalComplexPrefixScalar, criticalComplexPrescribedScalar, sourceRGAction_localPart_mk]
    change (K.localReadout s).slope 0 0 / _ = _
    rw [ha, mul_div_cancel_right₀ _ hne]
  have hlin : linearDispersion D.shell w (P.chart (0, 1)) = (P.sqrtDisc : ℂ) := by
    rw [← nativeDispersion_eq_sampled]
    change P.dispersion (packet7C3Chirality (referenceLatticeOrientedFlavor D w)) (P.chart (0, 1)) = _
    rw [P.dispersion_chart]
    simp [w, referenceLatticeOrientedFlavor_involutive, packet7C3Chirality]
  have hb (p : ℝ × ℝ) :
      (p.1 : ℂ) * linearDispersion D.shell w (jetMomentumBasis 0) +
        (p.2 : ℂ) * linearDispersion D.shell w (jetMomentumBasis 1) =
        linearDispersion D.shell w p := by
    change (p.1 : ℂ) * _ + (p.2 : ℂ) * _ = D.shell.differential w p
    conv_rhs =>
      rw [show p = p.1 • jetMomentumBasis 0 + p.2 • jetMomentumBasis 1 by
        ext <;> simp [jetMomentumBasis]]
    simp only [map_add, map_smul, linearDispersion, Complex.real_smul]
  have ha' (v i : Fin 2) : (K.localReadout s).slope v i =
      a * linearDispersion D.shell v (jetMomentumBasis i) := ha v i
  rw [hscalar, show L = _ from rfl, JetKernel.localize_quadratic_symbol,
    JetKernel.localize_quadratic_symbol]
  simp [Fin.sum_univ_two, jetMomentumCoordinate, ha']
  rw [← hlin, ← hb]
  ring

/-- Once the untrimmed plane rows give the two sampled local symbols, their
undivided native kinetic contacts sum to `i` times the prescribed scalar.
Both sampled symbols use the actual canonical unrescaled pure prefix. -/
theorem planeKineticContact_hasSum_prefixScalar_of_localSymbols
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q z : Fin (j + 1) → ℂ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    {I : Type*} (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (hU : ∀ l (i k : Fin (deg l)), (U l).Integrable (fun x =>
      ((x (.inl k) - x (.inl i)).2 : ℂ)))
    (trim : ∀ l, NativePositionTrim (deg l) 0 (dirs l)) :
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    let s := infraredScale D.shell (j + 1)
    let w := referenceLatticeOrientedFlavor D 0
    let a := jetQuadraticLabels w
    let P := packet7C3Parameters D
    let L := JetKernel.localize D.shell.p s (K.localReadout s)
    let loc (p : ℝ × ℝ) (l : I) :=
      (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        planeLabelLoc D deg col dirs U 2 l a (fun _ => p)
    K.FiniteAt κ ρ s →
    K.ReferenceSymbolPhaseAt .quarterTurn D j →
    K.ReferenceSymbolPhaseAt .reflection D j →
    HasSum (loc (P.chart (0, 1))) (L.symbol 1 a (fun _ => P.chart (0, 1))) →
    HasSum (loc 0) (L.symbol 1 a (fun _ => 0)) →
    HasSum (fun l => nativePositionContactAmplitude (m := 0) (trim l)
      nativePositionTrimGeometryP (col l) 1 (U l) (nativePositionKineticLabel true 1))
      (Complex.I * criticalComplexPrefixScalar D j (q, z)) := by
  intro K s w a P L loc hfin hrot href h₁ h₀
  have hh := planeKineticContact_hasSum_of_localSymbols D w deg col dirs U hU trim _ _ h₁ h₀
  have hw : (planeColourOfLabel D (jetWhiteLabel w)).1 = true := by
    rw [planeColourOfLabel_white]
    simp [w, referenceLatticeOrientedFlavor_involutive, packet7C3Chirality]
  have he := criticalComplexPrefixScalar_mul_sqrtDisc_eq_of_symbolPhases D j q z hκ hρ
    hfin hrot href
  change _ * (P.sqrtDisc : ℂ) = L.symbol 1 a (fun _ => P.chart (0, 1)) -
    L.symbol 1 a (fun _ => 0) at he
  rw [hw, ← he] at hh
  have hΔ : (P.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne'
  have hf : (criticalComplexPrefixScalar D j (q, z) * (P.sqrtDisc : ℂ)) /
      (-(Complex.I * (P.sqrtDisc : ℂ))) = Complex.I * criticalComplexPrefixScalar D j (q, z) := by
    apply (div_eq_iff (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hΔ))).2
    linear_combination (criticalComplexPrefixScalar D j (q, z) * (P.sqrtDisc : ℂ)) * Complex.I_sq
  rw [hf] at hh
  exact hh

end TiltedIsing.Impl.Reference.Packet7R1
