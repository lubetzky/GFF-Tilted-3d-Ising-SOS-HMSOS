-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1OrdinarySector
public import TiltedIsing.Impl.Reference.W4B1Neutrality
public import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
public import TiltedIsing.Impl.Reference.C3SeedRoutedHigherDegree
import Mathlib.Tactic

/-! # The depth-zero label-sum invariant of `bulk` above degree two (B1, degrees `>= 3`)

For `d >= 1` the plane label sum of the seed words at degree `d + 2` represents the symbol of
`bulk D ν g 0` on the strict disc at conserved momenta.  The kinetic labels have degree two and do
not contribute; the ordinary labels sum to `(1 + z)⁻¹ ^ ((d + 2) / 2)` times the endpoint symbol
(`planeOrdinarySector_hasSum`); on the kernel side the symbol of `bulk` at shell zero is the same
quantity on neutral words and zero otherwise
(`packet7C3FirstSampledInput_symbol_eq_normalized_of_seedQuartic`, applied through
`bulk_zero_eq`), and the endpoint symbol vanishes off the neutral words
(`endpointSymbol_physical_eq_zero_of_charged`, `endpointSymbol_physical_eq_zero_of_odd`).  The
quartic needs no label of its own: it is carried by the degree-four orders of the endpoint. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

open Classical in
/-- The symbol of the physical bulk input at shell zero above degree two: the first sampled shell
uses the normalized bare symbol on neutral words, once the prescribed quartic is the quartic
readout of the normalized pretrim endpoint. -/
theorem packet7W4_bulkZero_symbol_of_seedQuartic
    (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (n : ℕ) (hn : n ≠ 0) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0)
    (hzero : (∑ i, infraredPhysicalMomenta D.shell.p α q i) = 0) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let s := infraredScale D.shell 0
    let N := packet7C3OrdinaryPhysicalCoefficients D (ν g)
    let J := o4PretrimEndpoint D N
    let ζ := 1 + packet7C3SelectedNativeRatios D g 0
    let K := J.normalize ζ
    let I := packet7C3SampledOrdinarySeed D (ν g) ζ
    J.ReferenceFlavorNeutral →
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N (n + 1) b).variation) →
    (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N (n + 1) b).variation, x 0 = 0) →
    K.FiniteAt κ ρ s → I.FiniteAt κ ρ s →
    packet7C3ComplexQuartic D 0 g = (K.localReadout s).quartic →
    (bulk D ν g 0).symbol (n + 1) α q =
      if Even (n + 2) ∧ InfraredBalancedLabels α ∧ (∑ i, referenceFlavorCharge (α i)) = 0 then
        ζ⁻¹ ^ ((n + 2) / 2) * o4ContinuumEndpointSymbol N (n + 1) α q
      else 0 := by
  intro _ s N J ζ K I hJ hfin hpin hK hI hQ
  have h := packet7C3FirstSampledInput_symbol_eq_normalized_of_seedQuartic D
    (fun j => packet7C3ComplexQuartic D j g) (packet7C3SelectedNativeRatios D g) (ν g) hκ hρ
    n hn α q hq hzero hJ hfin hpin hK hI hQ
  rw [bulk_zero_eq]
  exact h

section Higher

variable (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g γ : ℂ)
  (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (kin : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- **B1 above degree two.**  If the endpoint `ν g` is the sum of the orders `Uo` against the
powers of `γ` at the degree factor `packet7C3SeedPhysicalFactor`, vanishes on colour words of
nonzero chirality charge, and the analytic data of the first sampled shell hold at the retained
word, then the plane label sum of the seed words at degree `d + 2 >= 3` represents the symbol of
`bulk D ν g 0`. -/
theorem planeLabelSum_bulkZero_higher
    (hfin : ∀ f (hf : 2 ≤ f) β,
      (∑' r : ℕ, (γ ^ (r + 1) • Uo f hf β (r + 1)).variation Set.univ) ≠ ⊤)
    (hν : ∀ f (hf : 2 ≤ f) β, ν g f β = (packet7C3SeedPhysicalFactor D f : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => γ ^ (r + 1) • Uo f hf β (r + 1)) (hfin f hf β))
    (hν0 : ∀ f (col : Fin f → Bool × Bool) (ω : Bool), colourChiralityCharge col ω ≠ 0 →
      ν g f col = 0)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (d : ℕ) (hd : d ≠ 0) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ)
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
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N (d + 1) b).variation) →
    (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N (d + 1) b).variation, x 0 = 0) →
    K.FiniteAt κ ρ s → I.FiniteAt κ ρ s →
    packet7C3ComplexQuartic D 0 g = (K.localReadout s).quartic →
    HasSum (fun ℓ : NativeCenteredZeroIndex =>
        (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) * planeLabelTerm D nativeCenteredZeroDegree
          nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) (d + 2) ℓ β p)
      ((bulk D ν g 0).symbol (d + 1) β p) := by
  intro _ s N J ζ K I hJ hfin' hpin hK hI hQ
  have hker := packet7W4_bulkZero_symbol_of_seedQuartic D ν g hκ hρ d hd β p hp hcons hJ hfin'
    hpin hK hI hQ
  have hos := planeOrdinarySector_hasSum D (nativeStepRatio D g 0) γ Uo kin
    (packet7C3SeedPhysicalFactor D) (ν g) hfin hν d β p
  let F : NativeCenteredZeroIndex → ℂ := fun ℓ =>
    (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) * planeLabelTerm D nativeCenteredZeroDegree
      nativeCenteredZeroColors (fun _ _ => [])
      (nativeCenteredZeroMeasure (nativeStepRatio D g 0) γ Uo kin) (d + 2) ℓ β p
  have hkin : HasSum (F ∘ Sum.inr) 0 := by
    have hz : (F ∘ Sum.inr) = fun _ => 0 := by
      funext w
      have hne : nativeCenteredZeroDegree (Sum.inr w : NativeCenteredZeroIndex) ≠ d + 2 := by
        change 2 ≠ d + 2
        omega
      simp [F, planeLabelTerm, hne]
    rw [hz]
    exact hasSum_zero
  have hsum := HasSum.sum (f := F) hos hkin
  rw [add_zero] at hsum
  convert hsum using 1
  rw [hker]
  by_cases hcond : Even (d + 2) ∧ InfraredBalancedLabels β ∧ (∑ i, referenceFlavorCharge (β i)) = 0
  · rw [ite_eq_left hcond]
    rfl
  · rw [ite_eq_right hcond]
    have hE : o4ContinuumEndpointSymbol N (d + 1) β p = 0 := by
      by_cases hev : Even (d + 2)
      · have hch : (∑ i, referenceFlavorCharge (β i)) ≠ 0 := by
          intro h0
          exact hcond ⟨hev, infraredBalanced_of_flavorCharge_zero β h0, h0⟩
        exact endpointSymbol_physical_eq_zero_of_charged D (ν g) hν0 d β p hch
      · exact endpointSymbol_physical_eq_zero_of_odd D (ν g) d hev β p
    rw [hE, mul_zero]

end Higher

end TiltedIsing.Impl.Reference.Packet7R1
