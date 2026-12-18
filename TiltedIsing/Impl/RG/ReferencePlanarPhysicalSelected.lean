-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGMT20Orientation
public import TiltedIsing.Impl.RG.ReferencePlanarPositionTransport
public import TiltedIsing.Impl.RG.ReferencePlanarTorusMultiplier
public import TiltedIsing.Impl.RG.ReferencePlanarWidthConnectedReadout
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedChiralMeasure
import Mathlib.Tactic

/-! # Selected coefficients in the dual position frame -/

public section
open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The pinned site's Dirac mass is fixed, and each other physical position
contributes the reciprocal momentum Jacobian. -/
theorem referencePlanar_dualPosition_pinnedMeasure {r q : ℕ}
    (a : Fin (2*r+q)) (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) :
    (referencePlanar_barePinnedMeasure a).map
      (fun x i => referencePlanar_dualPosition D s (x i)) =
    ENNReal.ofReal (|LinearMap.det D.A.toLinearEquiv.toLinearMap| / s^2) ^ (2*r+q-1) •
      referencePlanar_barePinnedMeasure a := by
  classical
  let B := referencePlanar_dualPositionLinear D s
  let J := ENNReal.ofReal (|LinearMap.det D.A.toLinearEquiv.toLinearMap| / s^2)
  let μ (i : Fin (2*r+q)) : Measure (ℝ × ℝ) := if i = a then Measure.dirac 0 else volume
  have hB : Measurable B := by
    change Measurable (referencePlanar_dualPosition D s)
    unfold referencePlanar_dualPosition momentumPairing
    fun_prop
  have hmap (i : Fin (2*r+q)) : (μ i).map B =
      if i = a then Measure.dirac 0 else J • volume := by
    by_cases hi : i = a
    · simp [μ, hi, Measure.map_dirac' hB]
    · simp only [μ, hi, if_false]
      exact referencePlanar_dualPositionJacobian D s hs
  have hμ (i : Fin (2*r+q)) : SigmaFinite (μ i) := by unfold μ; split <;> infer_instance
  have hν (i : Fin (2*r+q)) : SigmaFinite ((μ i).map B) := by
    rw [hmap]
    split
    · infer_instance
    · rw [← ENNReal.coe_toNNReal (show J ≠ ⊤ from ENNReal.ofReal_ne_top)]
      exact SMul.sigmaFinite J.toNNReal
  letI : ∀ i, SigmaFinite (μ i) := hμ
  letI : ∀ i, SigmaFinite ((μ i).map B) := hν
  change (Measure.pi μ).map (fun x i => B (x i)) = _
  rw [Measure.pi_map_pi (fun _ => hB.aemeasurable)]
  simp_rw [hmap]
  exact referencePlanar_pinnedMeasure_site_smul a J ENNReal.ofReal_ne_top

/-- The selected measure with the full normalized Gaussian and the physical
Fourier band transports to the width-frame selected measure. The vertex
normalization is paid once per Gaussian line and the Fourier normalization
once per contracted black row. -/
theorem referencePlanar_p115_physical_selectedMeasure {r q f : ℕ}
    [Nonempty (Fin (r+q))] (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) :
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let J := s^2 / Δ
    let w := s / Real.sqrt Δ
    let B := referencePlanar_dualPosition D s
    let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
    let K := fun ω x => ∑ k ∈ Finset.range n, (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ p, Complex.exp (Complex.I * (momentumPairing p (-x) : ℂ)) *
        ((referencePlanar_adaptedIntegerShellCutoff D (h + 1 + (k : ℤ)) p : ℂ) /
          linearDispersion D.shell (if ω then 0 else 1) p)
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (fun x => referencePlanar_barePotential (fun z => (J : ℂ) * referencePlanar_widthPotential w (B z)) x *
        (referencePlanar_bareSelection χ t j).bandLogDensity K x)).map
      (fun x => referenceUV_reanchor j (fun i => B (x (referenceUV_bareOutputSite t i)))) =
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) •
      ((J : ℂ)^r • ((Δ / s^2)^(2*r+q-1) •
        referencePlanar_widthSelectedLog w χ t j h n)) := by
  intro s Δ J w B c K
  let μ := referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)
  let b := ENNReal.ofReal (Δ / s^2) ^ (2*r+q-1)
  let T := referencePlanar_dualPositionLinear D s
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hΔ : 0 < Δ := abs_pos.mpr (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero
  have hw : 0 < w := div_pos hs (Real.sqrt_pos.2 hΔ)
  have hK : ∀ ω z, K ω z = c ω * referencePlanar_spatialBand h n ω (B z) := by
    intro ω z
    dsimp only [K, c, B]
    rw [referencePlanar_p115_physicalSpatialBand D hχ]
    simp only [Complex.real_smul, mul_assoc]
    rfl
  have hm : μ.map (fun x i => T (x i)) = b • μ :=
    referencePlanar_dualPosition_pinnedMeasure _ D s hs
  have hb : b ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hF := (referencePlanar_widthSelection_tendsto w hw M h n hM χ t j).1
  have hp (x : ReferenceUVBarePositions r q) :
      referencePlanar_barePotential (fun z => (J : ℂ) * referencePlanar_widthPotential w (B z)) x =
        (J : ℂ)^r * referencePlanar_barePotential (referencePlanar_widthPotential w ∘ B) x := by
    simp [referencePlanar_barePotential, Finset.prod_mul_distrib]
  have he := referencePlanar_selectedMeasure_linear_of_integrable χ t j T
    (referencePlanar_widthPotential w) (referencePlanar_spatialBand h n)
    (hm.symm ▸ hF.smul_measure hb)
  rw [show K = fun ω z => c ω * referencePlanar_spatialBand h n ω (B z) from
    funext fun ω => funext (hK ω)]
  rw [(referencePlanar_bareSelection χ t j).chiral_scaled_measure]
  simp_rw [hp, mul_assoc]
  change _ • (μ.withDensityᵥ ((J : ℂ)^r • (fun x =>
    referencePlanar_barePotential (referencePlanar_widthPotential w ∘ B) x *
      (referencePlanar_bareSelection χ t j).bandLogDensity
        (fun ω z => referencePlanar_spatialBand h n ω (B z)) x))).map _ = _
  rw [MeasureTheory.withDensityᵥ_smul, VectorMeasure.map_smul]
  have he' := he
  change _ = ((μ.map (fun x i => T (x i))).withDensityᵥ
    (referencePlanar_widthSelectedDensity w χ t j h n)).map _ at he'
  rw [hm, referencePlanar_withDensity_smul_measure _ _ _ hb hF, VectorMeasure.map_smul] at he'
  have hreal : b.toReal = (Δ / s^2)^(2*r+q-1) := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ Δ / s^2)]
  rw [hreal] at he'
  exact congrArg (fun v => (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) •
    ((J : ℂ)^r • v)) he'

end TiltedIsing.Impl.RG
