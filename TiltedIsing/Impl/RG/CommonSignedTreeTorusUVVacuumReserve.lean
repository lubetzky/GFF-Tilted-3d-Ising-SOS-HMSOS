-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeVacuumMass
public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatRooted
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleThinRooted
import Mathlib.Tactic

/-! # Compact rooted smallness for both native vacuum covariances -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Lozenge
open scoped ENNReal Topology

private theorem nativeVacuumRate_tendsto_zero
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    {P B L : ℝ} (hP : 0 < P) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    let q := min family.c₀ ((3 * P / 32) * family.c₀)
    0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (family.slice β).betaRange,
      B * Real.exp (-family.c₀ * Real.rpow β (2/5)) +
        L * Real.exp (-(3 * P / 32) * (family.slice β).fatSize β) ≤
      (B+L) * Real.exp (-q * Real.rpow β (2/5)) := by
  intro q
  refine ⟨lt_min family.c₀_pos (by positivity [family.c₀_pos]), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ₁
  intro hβ
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hd : family.c₀ * Real.rpow β (2/5) ≤ (family.slice β).fatSize β := by
    have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow family.c₀_pos.le).trans
      ((mul_le_mul_of_nonneg_right (family.c₀_bound β hβ) (Real.sqrt_nonneg β)).trans
        ((family.slice β).fatSize_lower β hβ))
  rw [add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg hβ₀ _)
  · apply mul_le_mul_of_nonneg_left _ hL
    apply Real.exp_le_exp.mpr
    have hq : q * Real.rpow β (2/5) ≤ (3 * P / 32) * (family.slice β).fatSize β :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hβ₀ _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd (by positivity))
    simpa only [neg_mul] using neg_le_neg hq

/-- The same rooted thin and selected-fat activities give one
temperature threshold and one source radius for the native vacuum.
The larger row cost is allowed to depend on the selected positive
UV scale but is fixed before temperature, weight, and torus. §5.4.2 [`sec:critical-flow`]. -/
theorem physicalTorusUVBareSiteConnected_uniform_of_nativeBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) (C : FirstStepFamilyConstants)
    (P₀ M G : ℝ) (hP₀ : 0 < P₀) (hM : 0 < M) (hG : 0 ≤ G)
    (hpressure : ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w) :
    ∃ R q B Ksrc : ℝ, 0 < R ∧ 0 < q ∧ 0 < B ∧ 0 < Ksrc ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (w : LiquidHoneycombWeights) (hw : w ∈ W.weights)
          (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (F : DressedDispersionSourceFastFamily)
          (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
          (p : DressedSourceParameter F.s₀.val F.bStar)
          (O : AdaptedInfraredCutoffData) (I E₀ : ℝ),
          K.weights = w → (∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x) →
          (sourceFastSetup F p).mu = kasteleynSymbol w →
          2 * C.scale < firstIntegrationBoundaryScale w →
          (∀ k, K.externalMultiplier p k =
            firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) →
          S2PhysicalChart F p O → 0 < I → 0 ≤ E₀ → ‖O.A.symm.toContinuousLinearMap‖ ≤ I →
          (∀ k, ‖iteratedFDeriv ℝ 2 O.shell.D k‖ ≤ E₀) →
          E₀ * (2*I)^2 * O.shell.dStar.val ≤ 1/8 →
          (1+4*I) * O.shell.dStar.val ≤ 1/16 →
        ∀ j : Fin 2,
          let mf := physicalTorusUVNativeFastSymbol (sourceFastSetup F p) O j
          (∀ k, ‖mf k‖ ≤ M) →
          (∀ x, (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
            (torusFirstTreesMovingPhysicalFastRow T y mf) x z) ≤ ENNReal.ofReal G) →
        ∀ (cut : TorusFirstStepCutoff), cut.cutoff.weights = w →
        ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ),
          0 ≤ ρ → ρ ≤ R → (∀ e, ‖A e‖ ≤ ρ) →
          let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
            (gaussianCovarianceFunctional (torusFirstTreesMovingSiteCovariance T y mf))
            (physicalTorusUVBareSiteInsertion D β ξ hT cut y J A))
          Summable (fun m => ‖c m‖) ∧ (∑' m, ‖c m‖) ≤
            B * Real.exp (-q * Real.rpow β (2/5)) *
              Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) + Ksrc * ρ * J.card := by
  classical
  let C' := { C with rowMass := M, rowMass_pos := hM }
  let v := P₀/16
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨u, r, L, hu, hr, hL, hf⟩ :=
    coefficientRgMovingSupportFatRootedSum_uniform_of_externalInputs family hparity hexistence
      W C' P₀ 0 0 0 hP₀ le_rfl hpressure (by simp; positivity) (by linarith)
  obtain ⟨B, hB, ht⟩ := coefficientRgMovingSupportThinRootedSum_uniform family C'
    u 0 0 0 0 r v le_rfl hr.le hv.le
  let q := min family.c₀ ((3 * P₀ / 32) * family.c₀)
  obtain ⟨hq, hrate⟩ := nativeVacuumRate_tendsto_zero family hP₀ hB.le hL.le
  let L₀ := max 1 (max (max 1 (Real.sqrt (1 + u ^ 2))) (max 1 (M/u)))
  let K₀ := L₀^2 * 2 * Real.exp (2*v)
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  let b := v / (16*(G+1))
  have hb : 0 < b := by dsimp [b]; positivity
  let R := min r (min 1 (b/(3*K₀)))
  have hR : 0 < R := lt_min hr (lt_min one_pos (by positivity))
  let rate (β : ℝ) := (B+L) * Real.exp (-q * Real.rpow β (2/5))
  have hdec : Tendsto rate atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hq))
    simpa only [Function.comp_def, mul_zero, rate, Real.rpow_eq_pow, q] using h.const_mul (B+L)
  refine ⟨R,q,2*(B+L),4*K₀,hR,hq,by positivity,by positivity,?_⟩
  filter_upwards [hf, ht, hrate, (tendsto_order.1 hdec).2 b hb] with β hf ht hrate hdecβ
  intro D hβ
  obtain ⟨N, hf⟩ := hf hβ
  refine ⟨N, ?_⟩
  intro w hw ξ hξ split T hT hN y hy₀ hy₁ hy₂ F K p O I E₀ hK hfast hmu hsmall hprofile
    hO hI hE₀ hmap hderiv hcapD hcapJ j mf hm hrow cut hcut d out J A ρ hρ hρR hA c
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hρr : ρ ≤ r := hρR.trans (min_le_left _ _)
  have hρ₁ : ρ ≤ 1 := hρR.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨fat, hf⟩ := hf w hw ξ hξ split T hT hN
  obtain ⟨hd, hfat⟩ := hf y hy₀ hy₁ hy₂ A (fun e => (hA e).trans hρr)
  have hthin := ht hβ w ξ hξ split T hT y hy A (fun e => (hA e).trans hρr)
  let δt := B * Real.exp (-family.c₀ * Real.rpow β (2/5))
  let δf := L * Real.exp (-(3 * P₀ / 32) * D.fatSize β)
  let δ := δt + δf
  have hδ : 0 ≤ δ := by dsimp [δ,δt,δf]; positivity
  have hδr : δ ≤ rate β := hrate hβ
  have hcharge : 3*K₀*ρ ≤ b := by
    have h := (le_div_iff₀ (by positivity : 0 < 3*K₀)).mp
      (hρR.trans ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [mul_comm ρ (3*K₀)] using h
  have hrateg : 4 * (G * (δ + 3*(K₀*ρ)) / v) ≤ 1/2 := by
    calc
      _ ≤ 4 * (G * (2*b) / v) := by
        gcongr
        linarith [hδr.trans hdecβ.le]
      _ = G / (2*(G+1)) := by dsimp [b]; field_simp <;> ring
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  have hE : ENNReal.ofReal (L₀^2) * ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v)) =
      ENNReal.ofReal (K₀*ρ) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [K₀]
    ring
  have hrateg' := ENNReal.ofReal_le_ofReal hrateg
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hv,
    ENNReal.ofReal_mul hG, ENNReal.ofReal_add hδ (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] at hrateg'
  have hn := physicalTorusUVBareSiteConnected_le_of_nativeRootMass D β hβ ξ hξ hT split
    fat y hy₀ hy₁ hy₂ F K p hfast (by rw [hK]; exact hmu) O hO I E₀ hI hE₀ hmap hderiv hcapD hcapJ
    j M hM hm (by rwa [hK]) (by simpa only [hK] using hprofile)
    cut (hcut.trans hK.symm) out J A u v ρ hu hv hρ hρ₁ (fun e _ => hA e) (ENNReal.ofReal G)
    (ENNReal.ofReal δ) ENNReal.ofReal_ne_top (by simpa only [hK] using hd)
  have hrateg'' :
      4 * (ENNReal.ofReal G * (ENNReal.ofReal δ + 3 * (ENNReal.ofReal (L₀^2) *
        ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v)))) / ENNReal.ofReal v) ≤ 1/2 := by
    rw [hE]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] at hrateg'
    simpa only [ENNReal.ofReal_ofNat] using hrateg'
  have hh := hn hrow (by
    intro x
    rw [ENNReal.ofReal_add (show 0 ≤ δt by dsimp [δt]; positivity) (show 0 ≤ δf by dsimp [δf]; positivity)]
    simp only [hK]
    simp_rw [add_mul]
    have hsplit (P : RGTorusPattern T) (a b : ℝ≥0∞) :
        (if x ∈ rgTorusPatternSupport P then a + b else 0) =
          (if x ∈ rgTorusPatternSupport P then a else 0) +
          (if x ∈ rgTorusPatternSupport P then b else 0) := by split_ifs <;> simp
    simp_rw [hsplit]
    rw [ENNReal.tsum_add]
    exact add_le_add (by simpa [δt] using hthin x) (by simpa [δf, v] using hfat x)) hrateg''
  refine ⟨hh.1, hh.2.trans ?_⟩
  change (2 * ((Fintype.card _ : ℝ≥0∞) * ENNReal.ofReal δ +
    (J.card : ℝ≥0∞) * (2 * (ENNReal.ofReal (L₀^2) * ENNReal.ofReal (2*ρ) *
      ENNReal.ofReal (Real.exp (2*v)))))).toReal ≤ _
  rw [hE, ENNReal.toReal_mul, ENNReal.toReal_add]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal (mul_nonneg hK₀.le hρ)]
    have h := mul_le_mul_of_nonneg_right hδr (Nat.cast_nonneg (α := ℝ) (Fintype.card
      (QuotientHexVertex (rgPeriodLattice T.basis))))
    dsimp only [rate] at h
    nlinarith only [h]
  · exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)

end TiltedIsing.Impl.RG.Packet3

