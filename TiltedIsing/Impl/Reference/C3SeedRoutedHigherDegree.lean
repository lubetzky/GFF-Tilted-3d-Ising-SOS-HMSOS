-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedRoutedInput
import Mathlib.Tactic

/-! # Quartic reinsertion on higher-degree incoming C.3 words -/

public section

namespace TiltedIsing.Impl.Reference

open MeasureTheory TiltedIsing.Impl.RG

private theorem localSymbols_eq_of_quartic_eq
    {p : Fin 2 → ℝ × ℝ} {s : ℝ} {a b : JetLocalCoefficients}
    (h : a.quartic = b.quartic) (n : ℕ) (hn : n ≠ 0)
    (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ) :
    (JetKernel.localize p s a).symbol (n+1) α q =
      (JetKernel.localize p s b).symbol (n+1) α q := by
  have hValue (x : Fin (n+2) → ℤ × ℤ) (u : Fin (n+2) → JetLeg) :
      (JetKernel.localize p s a).value (n+2) u x =
        (JetKernel.localize p s b).value (n+2) u x := by
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      JetKernel.onsite, hn, h]
  simp only [JetKernel.symbol, hValue]

open Classical in
/-- On a conserving incoming word above degree two, the first sampled
shell uses the normalized bare symbol once the prescribed seed quartic
equals the normalized pretrim quartic. At degree four the local
subtraction and reinsertion cancel in every ordered label sector
(§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3FirstSampledInput_symbol_eq_normalized_of_seedQuartic
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (n : ℕ) (hn : n ≠ 0) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ)
    (hq : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0)
    (hzero : (∑ i, infraredPhysicalMomenta D.shell.p α q i) = 0) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let s := infraredScale D.shell 0
    let N := packet7C3OrdinaryPhysicalCoefficients D ν
    let J := o4PretrimEndpoint D N
    let ζ := 1 + z 0
    let K := J.normalize ζ
    let I := packet7C3SampledOrdinarySeed D ν ζ
    let H : JetKernelPrescribedHistory := ⟨fun j => ⟨0,0,l j⟩, fun j => 1 + z (j+1)⟩
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let A := JetKernel.localize D.shell.p s (H.localCoefficients 0)
    let V := A.add (jetFlowFromWithSampling G D.shell H I 0)
    J.ReferenceFlavorNeutral →
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N (n+1) b).variation) →
    (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N (n+1) b).variation, x 0 = 0) →
    K.FiniteAt κ ρ s → I.FiniteAt κ ρ s →
    l 0 = (K.localReadout s).quartic →
    V.symbol (n+1) α q =
      if Even (n+2) ∧ InfraredBalancedLabels α ∧ (∑ i, referenceFlavorCharge (α i)) = 0 then
        ζ⁻¹ ^ ((n+2)/2) * o4ContinuumEndpointSymbol N (n+1) α q
      else 0 := by
  intro _ s N J ζ K I H G A V hJ hfin hpin hK hI hQuartic
  have hLocal : A.symbol (n+1) α q =
      (JetKernel.localize D.shell.p s (K.localReadout s)).symbol (n+1) α q :=
    localSymbols_eq_of_quartic_eq hQuartic n hn α q
  rw [packet7C3FirstSampledInput_symbol_eq_of_physicalFourier
    D l z ν hκ hρ n α q hq hzero hJ hfin hpin hK hI]
  split
  · rw [hLocal]
    abel
  · rfl

end TiltedIsing.Impl.Reference
