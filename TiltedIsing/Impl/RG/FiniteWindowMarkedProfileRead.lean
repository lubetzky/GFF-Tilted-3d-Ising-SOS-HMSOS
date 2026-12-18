-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedTestModes
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient

public section

open Filter MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed zero-transfer reads of a fixed finite-window family can be summed against
the full ordered profile list. The finite mode sum carries one Fourier coefficient per
source and one common Haar area. -/
theorem packet9MarkedOccurrenceTest_hasSum_of_modeReads
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (hL : 0 < L)
    (A : Packet9MarkedOccurrence m → VM 0 m)
    (hA : ∀ o, IsFiniteMeasure (A o).variation)
    (S : (Fin m → Bool) → Fin m → Finset (ℤ × ℤ))
    (v : (Fin m → Bool) → (Fin m → ℤ × ℤ) → ℂ) :
    let T := packet7InitialRadius D / 2 * L
    let I (χ : Fin m → Bool) := (Fintype.piFinset (S χ)).filter (fun q => ∑ i, q i = 0)
    let C (χ : Fin m → Bool) (i : Fin m) :=
      packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i (χ i)))
    let phase (q : Fin m → ℤ × ℤ) (x : Pos 0 m) :=
      ∏ i, referenceUV_densityPhase T (-q i)
        (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i))
    (∀ χ i q, q ∉ S χ i → C χ i q = 0) →
    (∀ χ q, q ∈ I χ →
      HasSum (fun o =>
        if o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
          (T : ℂ)^2 * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; A o]
        else 0) (v χ q)) →
    HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; A o])
      (∑ χ, ∑ q ∈ I χ, (∏ i, C χ i (q i)) * v χ q) := by
  classical
  intro T I C phase hS hRead
  let coeff (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) := ∏ i, C χ i (q i)
  let read (o : Packet9MarkedOccurrence m) (q : Fin m → ℤ × ℤ) :=
    ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; A o]
  let row (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (o : Packet9MarkedOccurrence m) :=
    if o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1 then (T : ℂ)^2 * read o q else 0
  have hSum : HasSum (fun o => ∑ χ, ∑ q ∈ I χ, coeff χ q * row χ q o)
      (∑ χ, ∑ q ∈ I χ, coeff χ q * v χ q) :=
    hasSum_sum (fun χ _ => hasSum_sum (fun q hq => (hRead χ q hq).mul_left (coeff χ q)))
  apply hSum.congr_fun
  intro o
  by_cases h : o.2.1 = packet9MarkedChiralityColour ∘ o.1
  · have hr (χ : Fin m → Bool) :
        (∑ q ∈ I χ, coeff χ q * row χ q o) =
          if o.1 = χ then ∑ q ∈ I χ, coeff χ q * ((T : ℂ)^2 * read o q) else 0 := by
      by_cases hc : o.1 = χ <;> simp [row, h, hc]
    simp_rw [hr]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    letI : IsFiniteMeasure (A o).variation := hA o
    have hPhaseMeas (q : Fin m → ℤ × ℤ) : Measurable (phase q) := by
      refine Finset.measurable_prod _ fun i _ => (continuous_densityPhase T (-q i)).measurable.comp ?_
      exact (measurable_pi_apply (.inr i : Fin 0 ⊕ Fin m)).comp
        (referenceUV_relativeTorusPositions_measurable T (Sum.inr anchor : Fin 0 ⊕ Fin m))
    have hPhaseNorm (q : Fin m → ℤ × ℤ) (x : Pos 0 m) : ‖phase q x‖ = 1 := by
      simp [phase, norm_prod, referenceUV_densityPhase]
    have hInt (q : Fin m → ℤ × ℤ) :
        (A o).Integrable (fun x => (T : ℂ)^2 * coeff o.1 q * phase q x) := by
      change Integrable _ (A o).variation
      apply Integrable.of_bound ((measurable_const.mul (hPhaseMeas q)).aestronglyMeasurable)
        ‖(T : ℂ)^2 * coeff o.1 q‖
      exact .of_forall fun x => by simp [norm_mul, hPhaseNorm]
    have hEq (x : Pos 0 m) : packet9MarkedOccurrenceTest D anchor J L o x =
        ∑ q ∈ I o.1, (T : ℂ)^2 * coeff o.1 q * phase q x := by
      rw [packet9MarkedOccurrenceTest, ite_eq_left h,
        packet9MarkedPeriodTest_eq_zeroTransfer_sum D anchor J o.1 L hL (S o.1) (hS o.1) x]
      dsimp only [coeff, phase, I, C, T, referenceUV_relativeTorusPositions]
      simp only [Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]
    rw [funext hEq, VectorMeasure.integral_finsetSum (I o.1) (fun q _ => hInt q)]
    apply Finset.sum_congr rfl
    intro q _
    rw [referenceTorus_vectorIntegral_const_mul]
    change _ = _ * (_ * read o q)
    unfold read
    ring
  · simp [row, h, packet9MarkedOccurrenceTest]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
