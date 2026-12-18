-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementStationaryLog
import Mathlib.Tactic

/-! # Mean slopes of all three physical layers

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The mean of each integrable displacement is constant
over physical sites, and the two successive differences therefore
preserve the reference mean gradients.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Tetris
open scoped Classical

private noncomputable def interfaceHistoryGradient (j : Fin 3) (i : Fin 2)
    (h : InterfacePhysicalHistory) : ℝ :=
  ((interfacePhysicalHistoryHeight j h (physicalSlopeBaseStep i) -
    interfacePhysicalHistoryHeight j h 0 : ℤ) : ℝ)

/-- An integrable origin displacement gives the same expected
increment, zero, between any two physical locations. This preserves
the mean slopes from the reference through the two lower sorts. -/
theorem interfacePhysicalHistoryMeanSlopes_of_reference_and_stationary
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (θ₁ θ₂ : ℝ)
    (hstat : ∀ v, MeasurePreserving (interfacePhysicalHistoryShift v) (μ : Measure _) μ)
    (hGraphs : ∀ᵐ h ∂(μ : Measure _), InterfacePhysicalLowerGraphs h)
    (hMag : Integrable (fun h => (interfacePhysicalDisplacementMagnitude h 0 : ℝ)) (μ : Measure _))
    (hRef : ∀ i : Fin 2,
      Integrable (fun h : InterfacePhysicalHistory =>
        ((interfacePhysicalHistoryHeight 2 h (physicalSlopeBaseStep i) -
          interfacePhysicalHistoryHeight 2 h 0 : ℤ) : ℝ)) (μ : Measure _) ∧
      (∫ h : InterfacePhysicalHistory,
        ((interfacePhysicalHistoryHeight 2 h (physicalSlopeBaseStep i) -
          interfacePhysicalHistoryHeight 2 h 0 : ℤ) : ℝ) ∂(μ : Measure _)) =
        -(if i.val = 0 then θ₁ else θ₂)) :
    InterfacePhysicalHistoryMeanSlopes μ θ₁ θ₂ := by
  have hpoint (j : Fin 3) (z : ℤ × ℤ) : Measurable (fun h : InterfacePhysicalHistory =>
      interfacePhysicalHistoryHeight j h z) :=
    (measurable_pi_apply z).comp (measurable_interfacePhysicalHistoryHeight j)
  have hcast : Measurable (fun k : ℤ => (k : ℝ)) := measurable_of_countable _
  have hslope (j j' : Fin 3) (D : InterfacePhysicalHistory → (ℤ × ℤ → ℤ))
      (hD : ∀ h z, D h z = interfacePhysicalHistoryHeight j h z -
        interfacePhysicalHistoryHeight j' h z)
      (hcov : ∀ v, ∀ᵐ h ∂(μ : Measure _), D (interfacePhysicalHistoryShift v h) 0 = D h v)
      (hsize : ∀ h, (D h 0).natAbs ≤ interfacePhysicalDisplacementMagnitude h 0)
      (i : Fin 2) (hi : Integrable (interfaceHistoryGradient j' i) (μ : Measure _)) :
      Integrable (interfaceHistoryGradient j i) (μ : Measure _) ∧
        (∫ h, interfaceHistoryGradient j i h ∂(μ : Measure _)) =
          ∫ h, interfaceHistoryGradient j' i h ∂(μ : Measure _) := by
    let r (z : ℤ × ℤ) (h : InterfacePhysicalHistory) : ℝ := D h z
    have hr0 : Measurable (r 0) := by
      change Measurable (fun h : InterfacePhysicalHistory => ((D h 0 : ℤ) : ℝ))
      simp_rw [hD]
      exact hcast.comp ((hpoint j 0).sub (hpoint j' 0))
    have hI : Integrable (r 0) (μ : Measure _) := by
      apply hMag.mono' hr0.aestronglyMeasurable
      filter_upwards with h
      rw [Real.norm_eq_abs]
      have he : ((D h 0).natAbs : ℝ) = |(D h 0 : ℝ)| := by
        calc
          _ = (((D h 0).natAbs : ℤ) : ℝ) := by simp
          _ = ((|D h 0| : ℤ) : ℝ) :=
            congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs (D h 0))
          _ = _ := Int.cast_abs
      change |(D h 0 : ℝ)| ≤ (interfacePhysicalDisplacementMagnitude h 0 : ℝ)
      rw [← he]
      exact_mod_cast hsize h
    let v := physicalSlopeBaseStep i
    have hae : (fun h => r 0 (interfacePhysicalHistoryShift v h)) =ᵐ[(μ : Measure _)] r v := by
      filter_upwards [hcov v] with h hh
      exact congrArg (fun k : ℤ => (k : ℝ)) hh
    have hIv : Integrable (r v) (μ : Measure _) :=
      ((hstat v).integrable_comp_of_integrable hI).congr hae
    have hmean : (∫ h, r v h ∂(μ : Measure _)) = ∫ h, r 0 h ∂(μ : Measure _) := by
      rw [← integral_congr_ae hae, ← integral_map (hstat v).measurable.aemeasurable
        hr0.aestronglyMeasurable, (hstat v).map_eq]
    have heq : interfaceHistoryGradient j i = fun h => interfaceHistoryGradient j' i h + (r v h - r 0 h) := by
      funext h
      simp only [interfaceHistoryGradient, r, v, hD, Int.cast_sub]
      ring
    rw [heq]
    refine ⟨hi.add (hIv.sub hI), ?_⟩
    change (∫ h, interfaceHistoryGradient j' i h + (r v - r 0) h ∂(μ : Measure _)) = _
    rw [integral_add hi (hIv.sub hI)]
    change _ + (∫ h, r v h - r 0 h ∂(μ : Measure _)) = _
    rw [integral_sub hIv hI, hmean, sub_self, add_zero]
  intro j i
  have h₂ : Integrable (interfaceHistoryGradient 2 i) (μ : Measure _) := (hRef i).1
  obtain ⟨h₁, hm₁⟩ := hslope 1 2 interfacePhysicalDisplacementOne (fun _ _ => rfl)
    (fun v => hGraphs.mono fun h hh => by
      simpa using (interfacePhysicalDisplacements_shift_of_graphs h hh v 0).1)
    (fun _ => Nat.le_add_right _ _) i h₂
  obtain ⟨h₀, hm₀⟩ := hslope 0 1 interfacePhysicalDisplacementTwo (fun _ _ => rfl)
    (fun v => hGraphs.mono fun h hh => by
      simpa using (interfacePhysicalDisplacements_shift_of_graphs h hh v 0).2)
    (fun _ => Nat.le_add_left _ _) i h₁
  have hdata : Integrable (interfaceHistoryGradient j i) (μ : Measure _) ∧
      (∫ h, interfaceHistoryGradient j i h ∂(μ : Measure _)) =
        -(if i.val = 0 then θ₁ else θ₂) := by
    fin_cases j
    · exact ⟨h₀, hm₀.trans (hm₁.trans (hRef i).2)⟩
    · exact ⟨h₁, hm₁.trans (hRef i).2⟩
    · exact hRef i
  let f := interfacePhysicalHistoryHeight j
  let g := fun a : ℤ × ℤ → ℤ => ((a (physicalSlopeBaseStep i) - a 0 : ℤ) : ℝ)
  have hf : Measurable f := measurable_interfacePhysicalHistoryHeight j
  have hg : Measurable g := hcast.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  change Integrable g ((μ : Measure _).map f) ∧
    (∫ a, g a ∂((μ : Measure _).map f)) = _
  have hi : Integrable g ((μ : Measure _).map f) :=
    (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).2 hdata.1
  exact ⟨hi, (integral_map hf.aemeasurable hi.aestronglyMeasurable).trans hdata.2⟩

end TiltedIsing.Impl.Transfer
end
