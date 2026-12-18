-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedChiralKineticRestart
public import TiltedIsing.Impl.Reference.C3SeedRoutedMassLimit
public import TiltedIsing.Impl.Reference.C3QuarticSeedTestPairing
import all TiltedIsing.Impl.Reference.C3SeedFourierSeries
import Mathlib.Tactic

/-! # Evaluation of the signed chiral Fourier series -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- The signed exterior chiral test commutes with the absolutely
evaluated coupling series on its pinned position carrier. -/
theorem packet7C3ChiralUVQuadraticTest_hasSum_of_orderMass
    (χ : Bool) (q : ℝ × ℝ) (β : Fin 2 → Bool × Bool)
    (c : ℕ → ℂ) (U : ℕ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU : ∀ r, IsFiniteMeasure (U r).variation)
    (hMass : (∑' r, (c r • U r).variation univ) ≠ ⊤) :
    HasSum (fun r => c r * packet7C3ChiralUVQuadraticTest χ q β (U r))
      (packet7C3ChiralUVQuadraticTest χ q β
        (referenceUV_sumCoefficients (fun r => c r • U r) hMass)) := by
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let D (x : X) := x (.inl 1) - x (.inl 0)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let V (r : ℕ) := c r • U r
  let W := referenceUV_sumCoefficients V hMass
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hFourier (p : ℝ × ℝ) :
      HasSum (fun r => c r * twoPointFourier ((U r).map D) p) (twoPointFourier (W.map D) p) := by
    let F (x : X) := twoPointFourierPhase p (D x)
    have hCont : Continuous (twoPointFourierPhase p) := by unfold twoPointFourierPhase dot; fun_prop
    have hF : Measurable F := hCont.measurable.comp hD
    have hNorm (x : X) : ‖F x‖ = 1 := by
      simp [F, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hEnorm (x : X) : ‖F x‖ₑ = 1 := by
      rw [← ofReal_norm, hNorm, ENNReal.ofReal_one]
    have hInt (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] : μ.Integrable F :=
      Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun x => (hNorm x).le)
    have hMap (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] :
        twoPointFourier (μ.map D) p = ∫ᵛ x, F x ∂[B; μ] :=
      VectorMeasure.integral_map hD hCont.aestronglyMeasurable (hInt μ)
    have hFiniteW : IsFiniteMeasure W.variation :=
      referencePlanar_endpointSeries_finite _ hMass
    rw [hMap W]
    have hSum := packet7C3Seed_test_hasSum V hMass F hF
      (by simpa only [hEnorm, lintegral_one] using hMass)
    refine hSum.congr_fun fun r => ?_
    let _ : IsFiniteMeasure (U r).variation := hU r
    rw [hMap (U r)]
    exact (seedPair_complex_smul (U r) F (hInt (U r)) (c r)).symm
  unfold packet7C3ChiralUVQuadraticTest
  split_ifs
  · exact hFourier q
  · refine (hFourier (-q)).neg.congr_fun fun r => ?_
    exact mul_neg _ _
  · simpa only [mul_zero] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)

open Classical in
/-- The evaluated fixed-period native quadratic probe is the sum of the
pinned chiral tests. The input series is the signed series of the actual
UV restart in `packet7C3Native_twoPoint_hasSum_of_pinnedLimits_on_compact`. -/
theorem packet7C3Native_twoPoint_eq_evaluated_of_chiralSeries
    (G : AdaptedInfraredCutoffData) (L : ℝ) (g : ℂ) (n : ℤ × ℤ) (ω : ℤˣ)
    (U : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU : ∀ β r, IsFiniteMeasure (U β r).variation) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let a (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) * ((s : ℂ) * (P.sqrtDisc : ℂ))
    let χ := decide (ω = 1)
    let q := adaptedMode (s*L) n
    let X := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
    ∀ hMass : ∀ β, (∑' r, (a r • U β r).variation univ) ≠ ⊤,
      HasSum (fun r => a r * ∑ β, packet7C3ChiralUVQuadraticTest χ q β (U β r))
        (twoPointKernel c L X n ω) →
      twoPointKernel c L X n ω = ∑ β, packet7C3ChiralUVQuadraticTest χ q β
        (referenceUV_sumCoefficients (fun r => a r • U β r) (hMass β)) := by
  intro s P c a χ q X hMass hNative
  have hSum := hasSum_sum (s := (Finset.univ : Finset (Fin 2 → Bool × Bool))) fun β _ =>
    packet7C3ChiralUVQuadraticTest_hasSum_of_orderMass χ q β a (U β) (hU β) (hMass β)
  simp only [← Finset.mul_sum] at hSum
  exact hNative.unique hSum

open Classical in
/-- On the actual C.3 restart, the signed quadratic Fourier series and
its evaluated volume limit give zero mass for the normalized sampled
pretrim. The four probes are those in the native local readout. -/
theorem packet7C3Pretrim_normalizedNu_eq_zero_of_evaluatedChiralOrders
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let s := c / 2
    ∃ γ > 0, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      let X := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
      let ζ := 1 + P.scalarRatio (limitLocalValues c X)
      let a (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) * ((s : ℂ) * (P.sqrtDisc : ℂ))
      ∀ (V : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (U : ℝ → (Fin 2 → Bool × Bool) → ℕ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (w : Fin 2) (hMass : ∀ L β, (∑' r, (a r • U L β r).variation univ) ≠ ⊤),
        let W L β := referenceUV_sumCoefficients (fun r => a r • U L β r) (hMass L β)
        let N := packet7C3OrdinaryPhysicalCoefficients G V
        let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G w)
        let χ := decide (referenceLatticeOrientedFlavor G w = 0)
        (∀ β, IsFiniteMeasure (V 2 β).variation) →
        (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 1 b).variation) →
        (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N 1 b).variation, x 0 = 0) →
        (∀ β, Tendsto (fun L => VectorMeasure.etvDist (V 2 β) (W L β)) atTop (𝓝 0)) →
        (∀ᶠ L in atTop, (∀ β r, IsFiniteMeasure (U L β r).variation) ∧
          ∀ n ∈ ({(0,0),(-1,0),(0,-1),(-1,-1)} : Finset (ℤ × ℤ)),
            HasSum (fun r => a r * ∑ β,
              packet7C3ChiralUVQuadraticTest χ (adaptedMode (s*L) n) β (U L β r))
              (twoPointKernel c L (X L) n ω)) →
        (((o4PretrimEndpoint G N).normalize ζ).localReadout (infraredScale G.shell 0)).nu w = 0 := by
  intro P c s
  obtain ⟨γ,hγ,H⟩ := packet7C3Pretrim_normalizedNu_eq_zero_of_twoPointLimits G
  refine ⟨γ,hγ,?_⟩
  intro g hg X ζ a V U w hMass W N ω χ hV hFin hPin hVar hSeries
  have hχ : decide (ω = 1) = χ := by
    change decide (packet7C3Chirality (referenceLatticeOrientedFlavor G w) = 1) =
      decide (referenceLatticeOrientedFlavor G w = 0)
    generalize referenceLatticeOrientedFlavor G w = v
    fin_cases v <;> norm_num [packet7C3Chirality]
  refine H g hg V w hFin hPin fun n hn => ?_
  apply packet7C3Native_twoPoint_tendsto_of_evaluatedChiralVolume G g w n V W hV
    (Eventually.of_forall fun L β => referencePlanar_endpointSeries_finite _ (hMass L β)) hVar
  filter_upwards [hSeries] with L hL
  have hRead := hL.2 n hn
  rw [← hχ] at hRead
  have h := packet7C3Native_twoPoint_eq_evaluated_of_chiralSeries G L g n ω (U L)
    hL.1 (hMass L) hRead
  rw [hχ] at h
  exact h

end TiltedIsing.Impl.Reference
