-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatRooted
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedClass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingOrdinaryReserves
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleThinRooted

/-! # Compact-uniform finite-torus initial source defect estimates -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped ENNReal Topology

/-- The finite one-edge derivative defect has one rooted output-mass bound across all
the moving classes with the common first-integration reserves (the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgTorusMovingSourceRootedDerivativeRate_uniform_of_externalInputs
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
    ∃ s η rate M₀ : ℝ, 0 < s ∧ 0 < η ∧ 0 < rate ∧ 0 < M₀ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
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
          (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (edge : RGTorusEdgeOrbit T),
          let base (i : TorusFirstTreesInput T J) :=
            torusFirstTreesPatchInputSign (torusFirstTreesInputPattern i) *
              torusFirstTreesMovingInputActivity D β ξ hT i
          torusFirstTreesMovingSourceRootedDerivativeMass (K i).weights y
            (movingFastCovarianceSymbol (sourceFastSetup (F i) p)) ((K i).externalMultiplier p)
            (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) s η out base edge ≤
            ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5))) := by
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
  let rate := min family.c₀ ((3 * P₀ / 32) * family.c₀)
  have hrate : 0 < rate := lt_min family.c₀_pos (mul_pos (by positivity) family.c₀_pos)
  let b := ENNReal.ofReal (η / (16 * (G + 1)))
  let E := (ENNReal.ofReal (Real.exp (2*η)) * ENNReal.ofReal free) *
    ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*η))
  let B := (b + 3*E) / (1 - 4 * (ENNReal.ofReal G * (b + 3*E) / ENNReal.ofReal η))
  have hG : 0 < G := by dsimp [G]; have := C.rowMass_pos; positivity
  have hbpos : 0 < b := ENNReal.ofReal_pos.mpr
    (div_pos hη (mul_pos (by norm_num) (by linarith)))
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
  let Q := B / b / ENNReal.ofReal ρ
  have hQ : Q ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.div_ne_top hB hbpos.ne')
    (ENNReal.ofReal_pos.mpr hρ).ne'
  let M₀ := Q.toReal * (M + L) + 1
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  refine ⟨s, η, rate, M₀, hs, hη, hrate, hM₀, ?_⟩
  filter_upwards [hfat, hthin, hfit, eventually_ge_atTop (1 : ℝ)] with β hfat hthin hfit hβone
  intro D hβ
  obtain ⟨N, hfat⟩ := hfat hβ
  let Δt := ENNReal.ofReal (M * Real.exp (-family.c₀ * Real.rpow β (2/5)))
  let Δf := ENNReal.ofReal (L * Real.exp (-(3 * P₀ / 32) * D.fatSize β))
  obtain ⟨hδ, hδb⟩ := hfit hβ
  refine ⟨N, ?_⟩
  intro i ξ hξ split T hT hN y hy₀ hy₁ hy₂ p hfast hmu hprofile J d out edge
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
  have h := torusFirstTrees_movingSourceRootedDerivative_le_of_splitRates (J := J) D β hβ ξ hξ hT split
    ch y hy₀ hy₁ hy₂ (F i) (K i) p hfast hmu (hsmall i) hprofile u rB rW s η η ρ hu hrB hrW hs hsrow hsext
    hη hη.le hρ hρone hdet out edge Δt Δf b hδ hδb ENNReal.ofReal_ne_top
    (by simpa only [hη₂] using fun x => (ht x).trans ht')
    (by simpa only [hη₂] using hfat) hreserve
  refine h.trans ?_
  change Q * (Δt + Δf) ≤ _
  have hdecay := (coefficientRgThinFatRate_le_of_pressure D family.c₀ family.c₀_pos
    (family.c₀_bound β hβ) P₀ hP₀ M L hM.le hL.le hβ hβone).2
  have hδsum : Δt + Δf ≤ ENNReal.ofReal ((M + L) * Real.exp (-rate * Real.rpow β (2/5))) := by
    dsimp only [Δt, Δf]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hdecay
  calc
    _ ≤ Q * ENNReal.ofReal ((M + L) * Real.exp (-rate * Real.rpow β (2/5))) :=
      mul_le_mul_of_nonneg_left hδsum bot_le
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal hQ, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [M₀]; linarith) (Real.exp_pos _).le


end TiltedIsing.Impl.RG
