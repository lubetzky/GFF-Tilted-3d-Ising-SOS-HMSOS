-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1DepthZero
import Mathlib.Tactic

/-! # The depth-zero label-sum invariant of `bulk` (B1), degree two reduced to the kinetic labels

At degree two the two kinetic labels `Sum.inr w` of the seed words contribute.  They match only
colour words of zero chirality charge, hence neutral jet words (`kineticLabelTerm_eq_zero_of_charged`);
on neutral words their sum is the premise `hKin`, which is the kinetic identity (Fourier inversion of
the plane kinetic density, the zero mass and the local kinetic identity of the normalized pretrim
readout).  Given it, the label sum represents the symbol of `bulk D ν g 0` at degree two, and
together with `planeLabelSum_bulkZero_higher` the full invariant `PlaneLeafSymbolInv` follows. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- The kinetic colour words have zero chirality charges. -/
theorem colourChiralityCharge_kinetic (w : ℤˣ) (ω : Bool) :
    colourChiralityCharge (nativeCenteredZeroColors (Sum.inr w : NativeCenteredZeroIndex)) ω = 0 := by
  unfold colourChiralityCharge
  change (∑ k : Fin 2, if (nativeCenteredZeroColors (Sum.inr w : NativeCenteredZeroIndex) k).1 = ω
    then (if (nativeCenteredZeroColors (Sum.inr w : NativeCenteredZeroIndex) k).2 then (1 : ℤ)
      else -1) else 0) = 0
  rw [Fin.sum_univ_two]
  by_cases h : decide (w = 1) = ω <;> simp [nativeCenteredZeroColors, h]

/-- A kinetic label contributes only on neutral jet words. -/
theorem kineticLabelTerm_eq_zero_of_charged (D : AdaptedInfraredCutoffData)
    (U : ∀ ℓ : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : ℤˣ) (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ)
    (h : (∑ i, referenceFlavorCharge (β i)) ≠ 0) :
    planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => []) U 2
      (Sum.inr w) β p = 0 := by
  classical
  rw [planeLabelTerm_eq_sum]
  refine Finset.sum_eq_zero fun π _ => ?_
  have hh : nativeCenteredZeroDegree (Sum.inr w : NativeCenteredZeroIndex) = 2 := rfl
  unfold planePermLeaf planeColourLeaf
  rw [dite_eq_left hh]
  have hnm : ¬ ∀ x : Fin (nativeCenteredZeroDegree (Sum.inr w : NativeCenteredZeroIndex)),
      planeColourOfLabel D (β (π (Fin.cast hh x))) =
        nativeCenteredZeroColors (Sum.inr w : NativeCenteredZeroIndex) x := by
    intro hm
    exact h (flavorCharge_eq_zero_of_colourMatch D β π _ (fun x => hm x)
      (colourChiralityCharge_kinetic w))
  rw [ite_eq_right hnm, mul_zero]

section DegreeTwo

variable (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g γ : ℂ)
  (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (kin : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)

open Classical in
/-- **B1 at degree two, given the kinetic identity.**  The premise `hKin` is the identity of the
sum of the two kinetic labels on neutral words with the difference of the local symbols of the
prescribed quartic and of the normalized pretrim readout. -/
theorem planeLabelSum_bulkZero_degTwo_of_kinetic
    (hfin : ∀ f (hf : 2 ≤ f) β,
      (∑' r : ℕ, (γ ^ (r + 1) • Uo f hf β (r + 1)).variation Set.univ) ≠ ⊤)
    (hν : ∀ f (hf : 2 ≤ f) β, ν g f β = (packet7C3SeedPhysicalFactor D f : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => γ ^ (r + 1) • Uo f hf β (r + 1)) (hfin f hf β))
    (hν0 : ∀ f (col : Fin f → Bool × Bool) (ω : Bool), colourChiralityCharge col ω ≠ 0 →
      ν g f col = 0)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell 0)
    (hcons : (∑ i, infraredPhysicalMomenta D.shell.p β p i) = 0) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let s := infraredScale D.shell 0
    let N := packet7C3OrdinaryPhysicalCoefficients D (ν g)
    let J := o4PretrimEndpoint D N
    let ζ := 1 + packet7C3SelectedNativeRatios D g 0
    let K := J.normalize ζ
    let I := packet7C3SampledOrdinarySeed D (ν g) ζ
    J.ReferenceFlavorNeutral →
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 1 b).variation) →
    (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N 1 b).variation, x 0 = 0) →
    K.FiniteAt κ ρ s → I.FiniteAt κ ρ s →
    (Even 2 ∧ InfraredBalancedLabels β ∧ (∑ i, referenceFlavorCharge (β i)) = 0 →
      ∑ w : ℤˣ, (packet7C3SeedPhysicalFactor D 2 : ℂ) * planeLabelTerm D
          nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) 2 (Sum.inr w) β p =
        (JetKernel.localize D.shell.p s
            (⟨0, 0, packet7C3ComplexQuartic D 0 g⟩ : JetLocalCoefficients)).symbol 1 β p -
          (JetKernel.localize D.shell.p s (K.localReadout s)).symbol 1 β p) →
    HasSum (fun ℓ : NativeCenteredZeroIndex =>
        (packet7C3SeedPhysicalFactor D 2 : ℂ) * planeLabelTerm D nativeCenteredZeroDegree
          nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) 2 ℓ β p)
      ((bulk D ν g 0).symbol 1 β p) := by
  intro _ s N J ζ K I hJ hfin' hpin hK hI hKin
  have hker := packet7C3FirstSampledInput_symbol_eq_of_physicalFourier D
    (fun j => packet7C3ComplexQuartic D j g) (packet7C3SelectedNativeRatios D g) (ν g) hκ hρ
    0 β p hp hcons hJ hfin' hpin hK hI
  have hker' := (congrArg (fun K : JetKernel D.shell.p => K.symbol 1 β p)
    (bulk_zero_eq D ν g)).trans hker
  have hos := planeOrdinarySector_hasSum D (nativeStepRatio D g 0) γ Uo kin
    (packet7C3SeedPhysicalFactor D) (ν g) hfin hν 0 β p
  let F : NativeCenteredZeroIndex → ℂ := fun ℓ =>
    (packet7C3SeedPhysicalFactor D 2 : ℂ) * planeLabelTerm D nativeCenteredZeroDegree
      nativeCenteredZeroColors (fun _ _ => [])
      (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) 2 ℓ β p
  have hsum := HasSum.sum (f := F) hos (hasSum_fintype (F ∘ Sum.inr))
  convert hsum using 1
  have hzr : packet7C3SelectedNativeRatios D g 0 = nativeStepRatio D g 0 := rfl
  have e : ∑ i, (F ∘ Sum.inr) i = ∑ w : ℤˣ, (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
        (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) 2 (Sum.inr w) β p := rfl
  rw [e]
  by_cases hcond : Even 2 ∧ InfraredBalancedLabels β ∧ (∑ i, referenceFlavorCharge (β i)) = 0
  · have h2 := hKin hcond
    rw [h2]
    rw [hker', ite_eq_left hcond]
    simp only [ζ, s, K, J, N, hzr, Nat.reduceAdd, Nat.reduceDiv, pow_one]
    ring
  · have hch : (∑ i, referenceFlavorCharge (β i)) ≠ 0 := by
      intro h0
      exact hcond ⟨⟨1, rfl⟩, infraredBalanced_of_flavorCharge_zero β h0, h0⟩
    have hE : o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D (ν g)) (0 + 1) β p
        = 0 :=
      endpointSymbol_physical_eq_zero_of_charged D (ν g) hν0 0 β p hch
    have hz : ∑ w : ℤˣ, (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) 2 (Sum.inr w) β p = 0 :=
      Finset.sum_eq_zero fun w _ => by
        rw [kineticLabelTerm_eq_zero_of_charged D _ w β p hch, mul_zero]
    rw [hz, hker', ite_eq_right hcond]
    simp only [hE, mul_zero, add_zero]

open Classical in
/-- **B1, given the kinetic identity and the analytic data.**  The depth-zero plane label-sum
invariant of `bulk D ν g 0` on the ordinary seed labels, from `planeLabelSum_bulkZero_higher`
(degrees `>= 3`) and `planeLabelSum_bulkZero_degTwo_of_kinetic` (degree two, premise `hKin`). -/
theorem planeLeafSymbolInv_bulkZero_of_kinetic
    (hfin : ∀ f (hf : 2 ≤ f) β,
      (∑' r : ℕ, (γ ^ (r + 1) • Uo f hf β (r + 1)).variation Set.univ) ≠ ⊤)
    (hν : ∀ f (hf : 2 ≤ f) β, ν g f β = (packet7C3SeedPhysicalFactor D f : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => γ ^ (r + 1) • Uo f hf β (r + 1)) (hfin f hf β))
    (hν0 : ∀ f (col : Fin f → Bool × Bool) (ω : Bool), colourChiralityCharge col ω ≠ 0 →
      ν g f col = 0)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hJ : (o4PretrimEndpoint D (packet7C3OrdinaryPhysicalCoefficients D (ν g))).ReferenceFlavorNeutral)
    (hmarks : ∀ n b, IsFiniteMeasure
        (referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients D (ν g)) n b).variation ∧
      ∀ᵐ x ∂(referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients D (ν g)) n b).variation,
        x 0 = 0)
    (hK : ((o4PretrimEndpoint D (packet7C3OrdinaryPhysicalCoefficients D (ν g))).normalize
      (1 + packet7C3SelectedNativeRatios D g 0)).FiniteAt κ ρ (infraredScale D.shell 0))
    (hI : (packet7C3SampledOrdinarySeed D (ν g)
      (1 + packet7C3SelectedNativeRatios D g 0)).FiniteAt κ ρ (infraredScale D.shell 0))
    (hQ : packet7C3ComplexQuartic D 0 g =
      (((o4PretrimEndpoint D (packet7C3OrdinaryPhysicalCoefficients D (ν g))).normalize
        (1 + packet7C3SelectedNativeRatios D g 0)).localReadout (infraredScale D.shell 0)).quartic)
    (hKin : ∀ (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ),
      (∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell 0) →
      (∑ i, infraredPhysicalMomenta D.shell.p β p i) = 0 →
      (Even 2 ∧ InfraredBalancedLabels β ∧ (∑ i, referenceFlavorCharge (β i)) = 0 →
        ∑ w : ℤˣ, (packet7C3SeedPhysicalFactor D 2 : ℂ) * planeLabelTerm D
            nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
            (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) 2 (Sum.inr w) β p =
          (JetKernel.localize D.shell.p (infraredScale D.shell 0)
              (⟨0, 0, packet7C3ComplexQuartic D 0 g⟩ : JetLocalCoefficients)).symbol 1 β p -
            (JetKernel.localize D.shell.p (infraredScale D.shell 0)
              (((o4PretrimEndpoint D (packet7C3OrdinaryPhysicalCoefficients D (ν g))).normalize
                (1 + packet7C3SelectedNativeRatios D g 0)).localReadout
                  (infraredScale D.shell 0))).symbol 1 β p)) :
    PlaneLeafSymbolInv D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
      (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) 0
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) (bulk D ν g 0) := by
  intro d β p hp hcons
  cases d with
  | zero =>
    exact planeLabelSum_bulkZero_degTwo_of_kinetic D ν g γ Uo kin hfin hν hν0 hκ hρ β p hp hcons
      hJ (fun b => (hmarks 1 b).1) (fun b => (hmarks 1 b).2) hK hI (hKin β p hp hcons)
  | succ d =>
    exact planeLabelSum_bulkZero_higher D ν g γ Uo kin hfin hν hν0 hκ hρ (d + 1) (Nat.succ_ne_zero d)
      β p hp hcons hJ (fun b => (hmarks (d + 1 + 1) b).1) (fun b => (hmarks (d + 1 + 1) b).2) hK hI hQ

end DegreeTwo

end TiltedIsing.Impl.Reference.Packet7R1
