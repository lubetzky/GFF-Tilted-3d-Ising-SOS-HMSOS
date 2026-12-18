-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingMassAssembly
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReserves
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleFatRooted
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleThinRooted
import TiltedIsing.Impl.RG.TorusFirstTreesMarkedProfile

/-! # A common reserved mass for the moving torus ultraviolet series -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped ENNReal Topology

/-- At the moving cutoff, all pinned finite ultraviolet expansions share
positive spatial and input-size reserves and a common source radius.
At each sufficiently large temperature the mass bound is independent of
the torus, the twist, the parameter of the moving covariance, and the
choice of pinned output (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem torusFirstTrees_movingFullFootprintRootedMass_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (hsmall : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (c : ℝ) (hc : 0 ≤ c)
    (hmargin : c * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ freeDimerPressure K.weights / 32) :
    ∃ s η ρ : ℝ, 0 < s ∧ 0 < η ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ (N : ℕ) (B : ℝ≥0∞), B ≠ ⊤ ∧
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
          (∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x) →
          (sourceFastSetup F p).mu = kasteleynSymbol K.weights →
          (∀ k, K.externalMultiplier p k =
            firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k) →
        ∀ (J : Finset (RGTorusEdgeOrbit T)) (d : ℕ)
          (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (root : QuotientHexVertex (rgPeriodLattice T.basis)),
          let base (i : TorusFirstTreesInput T J) :=
            torusFirstTreesPatchInputSign (torusFirstTreesInputPattern i) *
              torusFirstTreesMovingInputActivity D β ξ hT i
          let vacuum (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T J)) :=
            torusFirstTreesMovingSiteTupleCoefficient K.weights y
              (movingFastCovarianceSymbol (sourceFastSetup F p)) (K.externalMultiplier p)
              (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) out i.2 base
              (fun _ => (ρ : ℂ)) ∅ / ((i.1+1).factorial : ℂ)
          torusFirstTreesMovingFullFootprintRootedMass K.weights y
            (movingFastCovarianceSymbol (sourceFastSetup F p)) (K.externalMultiplier p)
            (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) s η ρ out base root ≤ B ∧
            Summable (fun i => ‖vacuum i‖) := by
  classical
  let w := K.weights
  let η := freeDimerPressure w / 32
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos (fatPatternPositivePressure w).2 (by norm_num)
  have hη₂ : η + η = freeDimerPressure w / 16 := by dsimp [η]; ring
  obtain ⟨s, hs, hsrow, hsext, hsone, hsgeometry⟩ := torusFirstTrees_movingSpatialReserve_exists w C
  let q := 2*s+s
  let rB := c / Real.sqrt C.scale
  let rW := c * Real.sqrt C.scale
  have hrB : 0 ≤ rB := by dsimp [rB]; positivity
  have hrW : 0 ≤ rW := by dsimp [rW]; positivity
  have hmargin' : c * Real.exp q * C.externalMass * Real.sqrt C.scale ≤ freeDimerPressure w / 32 := by
    refine le_trans ?_ hmargin
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [q]; linarith)) hc)
      C.externalMass_pos.le) (Real.sqrt_nonneg _)
  obtain ⟨u, ρfat, L, hu, hρfat, hL, hfat⟩ :=
    torusFirstTrees_movingSupportFatRootedSum_le_of_externalInputs family hparity hexistence
      w C c s q hc hmargin' hsgeometry
  let P := max 1 (max
    (rW * (Real.exp q * C.externalMass) + max 1 (Real.sqrt (1 + u ^ 2)))
    (rB * (Real.exp q * C.externalMass) + max 1 (C.rowMass / u)))
  let free := P ^ 2 * Real.exp (12*s)
  let G := 24 * (Real.exp (2*s * Real.sqrt 2) * C.rowMass)
  obtain ⟨M, hM, hthin⟩ := torusFirstTrees_movingSupportThinRootedSum_le family w C u rB rW s q
    ρfat (freeDimerPressure w / 16) hs.le hρfat.le (by rw [← hη₂]; positivity)
  obtain ⟨ρ, hρ, hρle, hρone, hreserve⟩ := torusFirstTrees_movingCombinedReserve_of_rates
    family w M L G free η η ρfat hM.le hL.le (by dsimp [G]; have := C.rowMass_pos; positivity)
      (by dsimp [free]; positivity) hη hρfat
  obtain ⟨H, hH, hpin⟩ := torusFirstTrees_pinProfile_uniform_row s hs
  refine ⟨s, η, ρ, hs, hη, hρ, hρone, ?_⟩
  filter_upwards [hfat, hthin, hreserve] with β hfat hthin hreserve
  intro D hβ
  obtain ⟨N, hfat⟩ := hfat hβ
  let Δt := ENNReal.ofReal (M * Real.exp (-family.c₀ * Real.rpow β (2/5)))
  let Δf := ENNReal.ofReal (L * Real.exp (-(3 * freeDimerPressure w / 32) * D.fatSize β))
  let E := (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal free) *
    ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*η))
  let rate := 4 * (ENNReal.ofReal G * ((Δt + Δf) + 3*E) / ENNReal.ofReal η)
  have hr := hreserve hβ
  change rate ≤ ENNReal.ofReal (1/2) at hr
  let B := ((Δt + Δf) + 3*E) / (1 - rate) * (2*H)
  have hden : 1 - rate ≠ 0 := by
    apply ne_of_gt
    exact tsub_pos_of_lt (hr.trans_lt (by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num))
  have hB : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top ?_ hden) (ENNReal.mul_ne_top (by norm_num) hH)
    refine ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩,
        ENNReal.mul_ne_top (by norm_num) ?_⟩
    dsimp only [E]
    repeat apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  refine ⟨N, B, hB, ?_⟩
  intro ξ hξ split T hT hN y hy₀ hy₁ hy₂ p hfast hmu hprofile J d out root
  obtain ⟨ch, hf⟩ := hfat ξ hξ split T hT hN
  let A : RGTorusEdgeOrbit T → ℂ := fun _ => (ρ : ℂ)
  have hA (j : RGTorusEdgeOrbit T) : ‖A j‖ ≤ ρfat := by
    simpa [A, Complex.norm_real, Real.norm_of_nonneg hρ.le] using hρle
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  obtain ⟨hdet, hfat⟩ := hf y hy₀ hy₁ hy₂ A hA
  have ht := hthin hβ ξ hξ split T hT y hy A hA
  have h := torusFirstTrees_movingFullFootprintRootedMass_le_of_splitRates (J := J) D β hβ ξ hξ hT split
    ch y hy₀ hy₁ hy₂ F K p hfast hmu hsmall hprofile u rB rW s η η ρ hu hrB hrW hs hsrow hsext
    hη hη.le hρ.le hρone hdet out root Δt Δf H ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hH
    (by simpa only [hη₂] using ht) (by simpa only [hη₂] using hfat) (hpin T root) hr
  exact ⟨h.1, h.2.2.2⟩

end TiltedIsing.Impl.RG
