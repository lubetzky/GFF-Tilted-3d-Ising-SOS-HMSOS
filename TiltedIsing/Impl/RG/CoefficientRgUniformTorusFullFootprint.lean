-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatRooted
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingMassAssembly
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingOrdinaryReserves
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleThinRooted

import TiltedIsing.Impl.RG.TorusFirstTreesMarkedProfile

/-! # Compact-uniform finite-torus full-footprint rooted estimates -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped ENNReal Topology

/-- A compact class of moving covariances shares the finite rooted mass budget
used to pass its source coefficients to the planar limit. The size and spatial
reserves and source radius precede temperature, and the common mass at each
temperature precedes the weight, the torus, and the twist
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingFullFootprintRootedMass_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {C : FirstStepFamilyConstants} (F : W.weights → DressedDispersionSourceFastFamily)
    (K : ∀ i : W.weights,
      FirstStepFamilyData (DressedSourceParameter (F i).s₀.val (F i).bStar) C)
    (hweight : ∀ i, (K i).weights = i.val)
    (hsmall : ∀ i, 2 * C.scale < firstIntegrationBoundaryScale (K i).weights)
    (P₀ c : ℝ) (hP₀ : 0 < P₀) (hc : 0 ≤ c)
    (hpressure : ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w)
    (hmargin : c * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32) :
    ∃ s η ρ : ℝ, 0 < s ∧ 0 < η ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ (N : ℕ) (B : ℝ≥0∞), B ≠ ⊤ ∧
        ∀ (i : W.weights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (p : DressedSourceParameter (F i).s₀.val (F i).bStar),
          (∀ x, (K i).covariance.kernel p x = dressedSourceFastSpatialMatrixElement (F i) p x) →
          (sourceFastSetup (F i) p).mu = kasteleynSymbol (K i).weights →
          (∀ k, (K i).externalMultiplier p k =
            firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2*C.scale) k) →
        ∀ (J : Finset (RGTorusEdgeOrbit T)) (d : ℕ)
          (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (root : QuotientHexVertex (rgPeriodLattice T.basis)),
          let base (i : TorusFirstTreesInput T J) :=
            torusFirstTreesPatchInputSign (torusFirstTreesInputPattern i) *
              torusFirstTreesMovingInputActivity D β ξ hT i
          let vacuum (tuple : FirstTreeInputTupleIndex (TorusFirstTreesInput T J)) :=
            torusFirstTreesMovingSiteTupleCoefficient (K i).weights y
              (movingFastCovarianceSymbol (sourceFastSetup (F i) p)) ((K i).externalMultiplier p)
              (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) out tuple.2 base
              (fun _ => (ρ : ℂ)) ∅ / ((tuple.1+1).factorial : ℂ)
          torusFirstTreesMovingFullFootprintRootedMass (K i).weights y
            (movingFastCovarianceSymbol (sourceFastSetup (F i) p)) ((K i).externalMultiplier p)
            (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) s η ρ out base root ≤ B ∧
            Summable (fun i => ‖vacuum i‖) := by
  classical
  let η := P₀ / 32
  have hη : 0 < η := div_pos hP₀ (by norm_num)
  have hη₂ : η + η = P₀ / 16 := by dsimp [η]; ring
  obtain ⟨s, hs, hsrow, hsext, hsone, hsgeometry⟩ := coefficientRgMovingTorusSpatialReserve_of_pressure C P₀ hP₀
  let q := 2*s+s
  let rB := c / Real.sqrt C.scale
  let rW := c * Real.sqrt C.scale
  have hrB : 0 ≤ rB := by dsimp [rB]; positivity
  have hrW : 0 ≤ rW := by dsimp [rW]; positivity
  have hmargin' : c * Real.exp q * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32 := by
    refine le_trans ?_ hmargin
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [q]; linarith)) hc)
      C.externalMass_pos.le) (Real.sqrt_nonneg _)
  obtain ⟨u, ρfat, L, hu, hρfat, hL, hfat⟩ :=
    coefficientRgMovingSupportFatRootedSum_uniform_of_externalInputs family hparity hexistence
      W C P₀ c s q hP₀ hc hpressure hmargin' hsgeometry
  let P := max 1 (max
    (rW * (Real.exp q * C.externalMass) + max 1 (Real.sqrt (1 + u ^ 2)))
    (rB * (Real.exp q * C.externalMass) + max 1 (C.rowMass / u)))
  let free := P ^ 2 * Real.exp (12*s)
  let G := 24 * (Real.exp (2*s * Real.sqrt 2) * C.rowMass)
  obtain ⟨Mthin, hMthin, hthin⟩ := coefficientRgMovingSupportThinRootedSum_uniform family C u rB rW s q
    ρfat (P₀ / 16) hs.le hρfat.le (by rw [← hη₂]; positivity)

  let M := Mthin + 1
  have hM : 0 < M := by dsimp [M]; linarith
  obtain ⟨ρ, hρ, hρle, hρone, hreserve, hfit⟩ := coefficientRgMovingTorusOrdinaryReserve_of_pressure
    family P₀ M L G free η η ρfat hP₀ hM hL.le (by dsimp [G]; have := C.rowMass_pos; positivity)
      (by dsimp [free]; positivity) hη hρfat
  let b := ENNReal.ofReal (η / (16 * (G + 1)))
  let E := (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal free) *
    ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*η))
  let B := (b + 3*E) / (1 - 4 * (ENNReal.ofReal G * (b + 3*E) / ENNReal.ofReal η))
  have hE : E ≠ ⊤ := by
    dsimp only [E]
    repeat apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  have hB : B ≠ ⊤ := by
    refine ENNReal.div_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num) hE⟩) ?_
    apply ne_of_gt
    apply tsub_pos_of_lt
    exact hreserve.trans_lt (by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num)
  obtain ⟨H, hH, hpin⟩ := torusFirstTrees_pinProfile_uniform_row s hs
  refine ⟨s, η, ρ, hs, hη, hρ, hρone, ?_⟩
  filter_upwards [hfat, hthin, hfit] with β hfat hthin hfit
  intro D hβ
  obtain ⟨N, hfat⟩ := hfat hβ
  let Δt := ENNReal.ofReal (M * Real.exp (-family.c₀ * Real.rpow β (2/5)))
  let Δf := ENNReal.ofReal (L * Real.exp (-(3 * P₀ / 32) * D.fatSize β))
  obtain ⟨_, hδb⟩ := hfit hβ
  have hsum : Δt + Δf + 3*E ≤ b + 3*E := add_le_add_left hδb _
  have hrate : 4 * (ENNReal.ofReal G * (Δt + Δf + 3*E) / ENNReal.ofReal η) ≤
      ENNReal.ofReal (1/2) :=
    (show _ ≤ 4 * (ENNReal.ofReal G * (b + 3*E) / ENNReal.ofReal η) from by gcongr).trans hreserve
  refine ⟨N, B * (2*H), ENNReal.mul_ne_top hB (ENNReal.mul_ne_top (by norm_num) hH), ?_⟩
  intro i ξ hξ split T hT hN y hy₀ hy₁ hy₂ p hfast hmu hprofile J d out root
  obtain ⟨ch, hf⟩ := hfat i i.property ξ hξ split T hT hN
  let A : RGTorusEdgeOrbit T → ℂ := fun _ => (ρ : ℂ)
  have hA (j : RGTorusEdgeOrbit T) : ‖A j‖ ≤ ρfat := by
    simpa [A, Complex.norm_real, Real.norm_of_nonneg hρ.le] using hρle
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  obtain ⟨hdet, hfat⟩ := hf y hy₀ hy₁ hy₂ A hA
  have ht := hthin hβ i ξ hξ split T hT y hy A hA

  have ht' : ENNReal.ofReal (Mthin * Real.exp (-family.c₀ * Real.rpow β (2/5))) ≤ Δt := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (Real.exp_pos _).le
  rw [← hweight i] at hdet hfat ht
  have h := torusFirstTrees_movingFullFootprintRootedMass_le_of_splitRates (J := J) D β hβ ξ hξ hT split
    ch y hy₀ hy₁ hy₂ (F i) (K i) p hfast hmu (hsmall i) hprofile u rB rW s η η ρ hu hrB hrW hs hsrow hsext
    hη hη.le hρ.le hρone hdet out root Δt Δf H ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hH
    (by simpa only [hη₂] using fun x => (ht x).trans ht')
    (by simpa only [hη₂] using hfat) (hpin T root) hrate
  refine ⟨h.1.trans ?_, h.2.2.2⟩
  change (Δt + Δf + 3*E) /
    (1 - 4 * (ENNReal.ofReal G * (Δt + Δf + 3*E) / ENNReal.ofReal η)) * (2*H) ≤ B * (2*H)
  dsimp only [B]
  gcongr

end TiltedIsing.Impl.RG
