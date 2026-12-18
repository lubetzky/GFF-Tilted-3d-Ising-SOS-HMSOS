-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectedJacobian
public import TiltedIsing.Impl.RG.ReferencePlanarWidthL1
import Mathlib.Tactic

/-! # Integrability in the adapted frame

The pinned Jacobian is a finite scalar multiple of the original pinned
measure, so fixed-width selected densities remain integrable. -/

public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Multiplying every unpinned site measure by the same finite positive scalar
multiplies the pinned product by one factor per unpinned site. -/
theorem referencePlanar_pinnedMeasure_site_smul {r q : ℕ}
    (a : Fin (2*r+q)) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun i : Fin (2*r+q) => if i = a then Measure.dirac (0 : ℝ × ℝ)
      else c • volume) = c ^ (2*r+q-1) • referencePlanar_barePinnedMeasure a := by
  classical
  let μ : Fin (2*r+q) → Measure (ℝ × ℝ) :=
    fun i => if i = a then Measure.dirac 0 else volume
  let ν : Fin (2*r+q) → Measure (ℝ × ℝ) :=
    fun i => if i = a then Measure.dirac 0 else c • volume
  have hσ (i : Fin (2*r+q)) : SigmaFinite (ν i) := by
    dsimp [ν]
    split
    · infer_instance
    · rw [← ENNReal.coe_toNNReal hc]
      exact SMul.sigmaFinite c.toNNReal
  letI : ∀ i, SigmaFinite (ν i) := hσ
  letI : ∀ i, SigmaFinite (μ i) := fun i => by
    dsimp [μ]
    split <;> infer_instance
  change Measure.pi ν = c ^ (2*r+q-1) • Measure.pi μ
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [smul_eq_mul]
  have hp : ∏ i : Fin (2*r+q), (if i = a then (1 : ℝ≥0∞) else c) =
      c ^ (2*r+q-1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin]
  rw [← hp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : i = a <;> simp [μ, ν, h, Measure.smul_apply]

/-- The fixed-width selected density is integrable against the explicit adapted
Jacobian product measure. -/
theorem referencePlanar_widthSelectedDensity_adapted_integrable {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (t : {t // t ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (D : AdaptedInfraredCutoffData) (s : ℝ) :
    Integrable (referencePlanar_widthSelectedDensity w χ t j h n)
      (Measure.pi (fun i => if i = referenceUV_bareOutputSite t j then Measure.dirac 0 else
        ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • volume)) := by
  rw [referencePlanar_pinnedMeasure_site_smul _ _ ENNReal.ofReal_ne_top]
  exact (referencePlanar_widthSelection_tendsto w hw M h n hM χ t j).1.smul_measure
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- The selected-coefficient adapted change of variables for the full Gaussian
at any positive fixed width. -/
theorem referencePlanar_widthSelectedMeasure_adapted {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (t : {t // t ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) :
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (fun x => referencePlanar_barePotential (fun z => referencePlanar_widthPotential w
        (D.A (s⁻¹ • z))) x * (referencePlanar_bareSelection χ t j).bandLogDensity
          (fun ω z => referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
      (fun x => referenceUV_reanchor j
        (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i)))) =
    ((Measure.pi (fun i => if i = referenceUV_bareOutputSite t j then Measure.dirac 0 else
        ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • volume)).withDensityᵥ
      (referencePlanar_widthSelectedDensity w χ t j h n)).map
      (fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite t i))) := by
  apply referencePlanar_selectedMeasure_adapted_of_integrable χ t j D s hs
  exact referencePlanar_widthSelectedDensity_adapted_integrable w hw M h n hh hM χ t j D s

end TiltedIsing.Impl.RG
