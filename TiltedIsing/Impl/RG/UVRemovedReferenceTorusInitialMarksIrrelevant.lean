-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTwistedMarkRow
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTrimmedMarks
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
import Mathlib.Tactic

/-! # The integrated reference ultraviolet kernels as irrelevant initial marks

Smooth-potential remainders and the integrated reference ultraviolet kernels are initial
marks (§5.7.3 [`sec:height-gaussianity`]), with `I₀ = 𝓡₀ 𝖭 V₀`.

The actual ultraviolet-limit source-free reference family (the limit of
`referenceUV_torusCoefficient` at reference scale `0`, identified by its
limit clause) is sampled on the finite quotient with leg-dependent twists
and the factorial normalization `(n + 2)! W`. Its
fundamental-domain lift is trimmed by the actual trimming map at
scale `0`. The resulting marks are `JetKernel.IsIrrelevant` and their
norm at scale `s_0` is bounded uniformly in the side length, the
quotient and the twists, with the absolute constants bound first.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Degree sum of the normalized leg-twisted kernel of a general
pinned source-free family; no factorial is discarded. -/
theorem referenceTorus_twistedMarkKernel_degreeSum_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ₁ κ : ℝ, 0 ≤ κ₁ → κ₁ ≤ κ →
      κ₁ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      ∀ (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
      (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
      (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
        ∃ γ : Γ, δ = rgIntegerDisplacement γ.val) →
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) →
      ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) →
      ∀ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ f α, IsFiniteMeasure (ν f α).variation) →
      (∀ (n : ℕ) α, Even (n + 2) → ∀ᵐ x ∂(ν (n + 2) α).variation, x (Sum.inl 0) = 0) →
      ∀ κ' ρ s : ℝ, 0 ≤ κ' → 0 ≤ ρ → 0 < s → κ' * Real.sqrt s ≤ 2 * κ₁ →
      finiteVolumeJetRowNorm Γ (referenceTorus_twistedMarkKernel L Γ χ
          (shellInverseFourierInterpolation (renormalizedExternalCutoff D h))
          (referenceTorus_uvLimitMarkMeasure ν)) κ' ρ s ≤
        ENNReal.ofReal (s ^ (-2 : ℝ)) * ∑' f : ℕ, (ENNReal.ofReal (ρ * Real.sqrt s) * B) ^ f *
          ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(ν f α).variation := by
  classical
  obtain ⟨C, c, hC, hc, hrow⟩ := referenceTorus_twistedMarkKernel_rowNorm_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ₁ κ hκ₁ hκκ hκc B L _ Γ _ hΓ hper hvol χ hχ ν hfin hpin κ' ρ s hκ' hρ hs hκs
  let μ := referenceTorus_uvLimitMarkMeasure ν
  let φ := fun m => referenceTorus_dropSources m
  have hφ (m : ℕ) : Measurable (φ m) := referenceTorus_dropSources_measurable m
  have hfinμ (n : ℕ) (α : Fin (n + 2) → Fin 4) : IsFiniteMeasure (μ n α).variation := by
    change IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation
    unfold referenceTorus_uvLimitMarkMeasure
    split_ifs
    · have := hfin (n + 2) (referenceTorus_jetToLabel ∘ α)
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    · rw [VectorMeasure.variation_zero]
      infer_instance
  have hpinμ (n : ℕ) (α : Fin (n + 2) → Fin 4) : ∀ᵐ z ∂(μ n α).variation, z 0 = 0 := by
    change ∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0
    unfold referenceTorus_uvLimitMarkMeasure
    split_ifs with he
    · have h1 : ∀ᵐ z ∂((ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation.map (φ (n + 2))),
          z 0 = 0 := by
        rw [ae_map_iff (hφ _).aemeasurable
          (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
        exact hpin n _ he
      exact ae_mono VectorMeasure.variation_map_le h1
    · rw [VectorMeasure.variation_zero]
      exact ae_zero.symm ▸ Filter.eventually_bot
  have hint (n : ℕ) (α : Fin (n + 2) → Fin 4) :
      (∫⁻ z, referenceUV_torusSteinerWeight L κ₁ z ∂(μ n α).variation) ≤
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x
          ∂(ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation := by
    change (∫⁻ z, referenceUV_torusSteinerWeight L κ₁ z
      ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation) ≤ _
    unfold referenceTorus_uvLimitMarkMeasure
    split_ifs
    · calc _ ≤ ∫⁻ z, referenceUV_torusSteinerWeight L κ₁ z
            ∂((ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation.map (φ (n + 2))) :=
            lintegral_mono' VectorMeasure.variation_map_le le_rfl
        _ = ∫⁻ x, referenceUV_torusSteinerWeight L κ₁ (φ (n + 2) x)
            ∂(ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation :=
          lintegral_map (referenceUV_torusSteinerWeight_measurable L κ₁) (hφ _)
        _ ≤ _ := lintegral_mono fun x => by
          rw [referenceTorus_torusSteinerWeight_dropSources]
          exact referenceTorus_torusSteinerWeight_mono L hκκ x
    · rw [VectorMeasure.variation_zero, lintegral_zero_measure]
      exact bot_le
  have H := hrow D h hd κ₁ hκ₁ hκc L Γ hΓ hper hvol χ hχ μ hfinμ hpinμ κ' ρ s hκ' hs.le hκs
  refine H.trans ?_
  let G : ∀ f : ℕ, ℝ≥0∞ := fun f => (ENNReal.ofReal (ρ * Real.sqrt s) * B) ^ f *
    ∑ α : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(ν f α).variation
  have hterm (n : ℕ) :
      ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ∑ α : Fin (n + 2) → Fin 4,
          B ^ (n + 2) * ∫⁻ z, referenceUV_torusSteinerWeight L κ₁ z ∂(μ n α).variation ≤
        ENNReal.ofReal (s ^ (-2 : ℝ)) * G (n + 2) := by
    let e : (Fin (n + 2) → Fin 4) ≃ (Fin (n + 2) → Bool × Bool) :=
      Equiv.arrowCongr (Equiv.refl _) referenceTorus_labelEquiv.symm
    have hsum : (∑ α : Fin (n + 2) → Fin 4, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation) =
        ∑ α : Fin (n + 2) → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(ν (n + 2) α).variation :=
      Fintype.sum_equiv e _ _ fun α => rfl
    rw [referenceTorus_rowNorm_prefactor ρ s hρ hs n, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ENNReal.ofReal (ρ * Real.sqrt s) ^ (n + 2) * ∑ α : Fin (n + 2) → Fin 4,
          B ^ (n + 2) * ∫⁻ x, referenceUV_torusSteinerWeight L κ x
            ∂(ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => mul_le_mul' le_rfl (hint n α))
      _ = G (n + 2) := by
        rw [← Finset.mul_sum, hsum]
        simp only [G, mul_pow]
        ring
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (s ^ (-2 : ℝ)) * G (n + 2) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (s ^ (-2 : ℝ)) * ∑' n : ℕ, G (n + 2) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (s ^ (-2 : ℝ)) * ∑' f : ℕ, G f :=
      mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 2) G)

/-- The actual ultraviolet-limit family: normalized, leg-twisted
quotient row norm of its initial kernels at coupling `g`, under the
scale-`0` reference-bound hypotheses. The constants `C, c` are bound first. -/
theorem referenceTorus_twistedMarkKernel_rowNorm_le_endpoint :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ₁ κ : ℝ, 0 ≤ κ₁ → κ₁ ≤ κ →
      κ₁ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ), Continuous v →
      ∀ (ε ρ : ℝ), 0 < ε → 0 < ρ → ∀ (γ Bt : ℝ≥0∞), γ ≠ 0 → γ ≠ ⊤ → Bt ≠ ⊤ →
      (∀ N : ℕ, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
        (referenceUV_sourceFugacity ρ 0)
        (referenceUV_torusSteinerInputMass L hL v N 0 N κ (referenceUV_fermionFugacity ε 0)) ≤
          Bt) →
      (∀ N : ℕ, referenceUV_torusNormalizedCutoffDifference L hL (N+1) 0 (N+1) N v κ ε ρ γ ≤
        2*Bt*(3/4 : ℝ≥0∞)^N) →
      ∀ (g : ℂ), ‖g‖ₑ*γ⁻¹ < 1 →
      ∀ κ' ρ' s : ℝ, 0 ≤ κ' → 0 ≤ ρ' → 0 < s → κ' * Real.sqrt s ≤ 2 * κ₁ →
      4 * (ENNReal.ofReal (ρ' * Real.sqrt s) * B) * ENNReal.ofReal ε < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referenceUV_torusCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) α
            N 0 N j
          (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(μ f α r-W).variation) ≤
            (2*Bt*((ENNReal.ofReal ε)^f*(γ⁻¹)^(r+1)))*(3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
            (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
          (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
          (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
            ∃ γ' : Γ, δ = rgIntegerDisplacement γ'.val) →
          (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤
            Fintype.card ((ℤ × ℤ) ⧸ Γ) →
          ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) →
          finiteVolumeJetRowNorm Γ (referenceTorus_twistedMarkKernel L Γ χ
              (shellInverseFourierInterpolation (renormalizedExternalCutoff D h))
              (referenceTorus_uvLimitMarkMeasure fun f α =>
                referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))) κ' ρ' s ≤
            ENNReal.ofReal (s ^ (-2 : ℝ)) *
              ((Bt+2*Bt*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*γ⁻¹) * (1-‖g‖ₑ*γ⁻¹)⁻¹ *
                (1-4*(ENNReal.ofReal (ρ' * Real.sqrt s) * B)*ENNReal.ofReal ε)⁻¹) := by
  obtain ⟨C, c, hC, hc, hgen⟩ := referenceTorus_twistedMarkKernel_degreeSum_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ₁ κ hκ₁ hκκ hκc B L _ hL v hv ε ρ hε hρ γ Bt hγ hγt hBt hAbs hΔ g hg
    κ' ρ' s hκ' hρ' hs hκs ha
  have hκ : 0 ≤ κ := hκ₁.trans hκκ
  obtain ⟨μ, hlim, hsum, hbound⟩ := referenceUV_torusEndpoint_evaluate_sourceFree L hL v κ ε ρ
    hκ hε hρ γ Bt hγ hγt hBt hAbs hΔ g (ENNReal.ofReal (ρ' * Real.sqrt s) * B) hg ha
  refine ⟨μ, hlim, hsum, ?_⟩
  intro Γ _ hΓ hper hvol χ hχ
  let ν := fun f (α : Fin f → Bool × Bool) =>
    referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hsum f α)
  have hfin (f : ℕ) (α : Fin f → Bool × Bool) : IsFiniteMeasure (ν f α).variation := by
    have : IsFiniteMeasure (Measure.sum fun r => (g^(r+1) • μ f α r).variation) :=
      ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]; exact lt_top_iff_ne_top.mpr (hsum f α)⟩
    exact isFiniteMeasure_of_le _ (referenceUV_sumCoefficients_variation_le _ (hsum f α))
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hi : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hθ))
  have hγi : γ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hγ
  have hpin (n : ℕ) (α : Fin (n + 2) → Bool × Bool) (he : Even (n + 2)) :
      ∀ᵐ x ∂(ν (n + 2) α).variation, x (Sum.inl 0) = 0 := by
    refine referenceTorus_sumCoefficients_ae _ (fun r => g^(r+1)) (hsum (n+2) α) _ fun r => ?_
    refine referenceTorus_uvLimit_pinned L hL v hv κ hκ
      (2*Bt*((ENNReal.ofReal ε)^(n+2)*(γ⁻¹)^(r+1))*(1-3/4 : ℝ≥0∞)⁻¹) (3/4) (by finiteness) hθ
      n α r _ fun N => ?_
    have H := hlim (n+2) ⟨by omega, he⟩ α r N
    exact H.trans_eq (by ring)
  have H := hgen D h hd κ₁ κ hκ₁ hκκ hκc L Γ hΓ hper hvol χ hχ ν hfin hpin κ' ρ' s hκ' hρ' hs hκs
  exact H.trans (mul_le_mul' le_rfl hbound)

variable [JetSamplingKernel]

/-- **The integrated reference ultraviolet kernels are irrelevant initial
marks.** There are absolute constants:
`cS ≥ 1`, `cT > 0` of the initial trim and `C, c > 0` of the
sampler, bound before everything else. For a small fermion fugacity `ε`,
with `κ` fixed, every potential satisfying `ReferenceUVTorusPotentialBounds`,
every side `L ≥ 1` and every coupling `‖g‖ < γ₀`, the ultraviolet-limit
family `μ` exists (first clause), and for every commensurate quotient,
every leg-twist family `χ` of unit modulus and every Fermi datum `p`, the
initial mark — the trim at scale `0` of the fundamental-domain lift of
the normalized, leg-twisted quotient kernel — is irrelevant and has
norm at scale `s_0` at most
`3 cS (2 + 48/κr⁴) s_0⁻² A t (1-t)⁻¹ (1-4aε)⁻¹`, with `t = ‖g‖/γ₀`,
`a = 2 ρr √s_0 B`. Uniform in `L`, the quotient, `χ` and `p`. -/
theorem referenceTorus_initialMarks_irrelevant_uniform :
    ∃ cS cT : ℝ, 1 ≤ cS ∧ 0 < cT ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ κ : ℝ, 0 < κ ∧ ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
      ∃ γ₀ > 0, ∃ Bt : ℝ≥0∞, Bt ≠ ⊤ ∧
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
      ∀ κ₁ : ℝ, 0 ≤ κ₁ → κ₁ ≤ κ → κ₁ ≤ c * Real.sqrt (infraredScale D 0) / 4 →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt s / 2) ^ 4) * C)
      ∀ κr ρr : ℝ, 0 < κr → κr ≤ cT → 0 ≤ ρr → 4 * κr * Real.sqrt s ≤ 2 * κ₁ →
      4 * (ENNReal.ofReal (2 * ρr * Real.sqrt s) * B) * ENNReal.ofReal ε < 1 →
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (v : ReferenceUVSquareTorus L → ℂ),
      ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v →
      ∀ (g : ℂ), ‖g‖ₑ * (ENNReal.ofReal γ₀)⁻¹ < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referenceUV_torusCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) α
            N 0 N j
          (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(μ f α r-W).variation) ≤
            (2*Bt*((ENNReal.ofReal ε)^f*((ENNReal.ofReal γ₀)⁻¹)^(r+1)))*(3/4 : ℝ≥0∞)^N*
              (1-3/4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
            (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
          (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
          (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
            ∃ γ' : Γ, δ = rgIntegerDisplacement γ'.val) →
          (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤
            Fintype.card ((ℤ × ℤ) ⧸ Γ) →
          ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) → ∀ (p : Fin 2 → ℝ × ℝ),
          let K := referenceTorus_twistedMarkKernel L Γ χ
            (shellInverseFourierInterpolation (renormalizedExternalCutoff D 0))
            (referenceTorus_uvLimitMarkMeasure fun f α =>
              referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
          (finiteVolumeInitialMark D p Γ K).IsIrrelevant ∧
          (finiteVolumeInitialMark D p Γ K).normAt κr ρr s ≤
            ENNReal.ofReal (3 * cS) * (ENNReal.ofReal (2 + 48 / κr ^ 4) *
              (ENNReal.ofReal (s ^ (-2 : ℝ)) *
                ((Bt+2*Bt*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹) *
                  (1-‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹)⁻¹ *
                  (1-4*(ENNReal.ofReal (2 * ρr * Real.sqrt s) * B)*ENNReal.ofReal ε)⁻¹))) := by
  obtain ⟨cS, cT, hcS, hcT, htrim⟩ := finiteVolumeInitialMark_normAt_le
  obtain ⟨C, c, hC, hc, hend⟩ := referenceTorus_twistedMarkKernel_rowNorm_le_endpoint
  refine ⟨cS, cT, hcS, hcT, C, c, hC, hc, ?_⟩
  intro ε hε hsmall
  obtain ⟨κ, hκ, ρ, hρ, C₀, hC₀, E, hE, hEdge, hBubble, H⟩ :=
    referenceUV_torusUniformComparison ε hε hsmall
  refine ⟨κ, hκ, ?_⟩
  intro vInf v₁ v₂ hInf h₁ h₂
  obtain ⟨γ₀, hγ₀, K, hK, d, hd, -, hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  refine ⟨γ₀, hγ₀, ENNReal.ofReal (K + d), ENNReal.ofReal_ne_top, ?_⟩
  intro D hD hd0 κ₁ hκ₁ hκ₁κ hκc s B κr ρr hκr hκrc hρr hκs ha L _ hL hL₁ v hv g hg
  have h34 : ENNReal.ofReal (3 / 4) = (3 / 4 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hAbs (N : ℕ) := ((hcmp L hL hL₁ N v hv γ₀ hγ₀.le le_rfl).1 0 N le_rfl
    (by simp)).2
  have hΔ (N : ℕ) : referenceUV_torusNormalizedCutoffDifference L hL (N+1) 0 (N+1) N v κ ε ρ
      (ENNReal.ofReal γ₀) ≤ 2 * ENNReal.ofReal (K + d) * (3/4 : ℝ≥0∞) ^ N := by
    have H := (hcmp L hL hL₁ (N + 1) v hv γ₀ hγ₀.le le_rfl).2 0 N 1 le_rfl (by push_cast; omega)
    refine H.trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num [show 0 ≤ K + d by linarith]),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), h34]
    simp
  have hs0 : 0 < s := div_pos D.dStar.property (by positivity)
  have hκ' : 4 * κr * Real.sqrt s ≤ 2 * κ₁ := hκs
  obtain ⟨μ, hlim, hsum, hbound⟩ := hend D 0 hd0 κ₁ κ hκ₁ hκ₁κ hκc L hL v hv.continuous ε ρ hε hρ
    (ENNReal.ofReal γ₀) (ENNReal.ofReal (K + d)) (ENNReal.ofReal_pos.mpr hγ₀).ne'
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hAbs hΔ g hg (4 * κr) (2 * ρr) s
    (by positivity) (by positivity) hs0 hκ' ha
  refine ⟨μ, hlim, hsum, ?_⟩
  intro Γ _ hΓ hper hvol χ hχ p Kq
  refine ⟨finiteVolumeInitialMark_isIrrelevant D p Γ Kq, ?_⟩
  exact (htrim κr hκr hκrc D hD ρr hρr p Γ Kq).trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hbound Γ hΓ hper hvol χ hχ)))

/-! ## Statement (the integrated reference UV kernels are initial marks)

* Source: §5.7.3 [`sec:height-gaussianity`] (compare, in the smooth reference model, "the nonlocal potential and the integrated ultraviolet remainders have joint anchored norm `O(δ)` after their starting jets are absorbed, by `lem:gaussian-uv-input`"), with `I₀ = 𝓡₀ 𝖭 V₀`.
* Lean: `referenceTorus_initialMarks_irrelevant_uniform`.
* Quantifier order (C4): `∃ cS cT C c` (absolute: trim and sampler
 constants) `∀ ε` `∃ κ` `∀ vInf v₁ v₂` `∃ γ₀ Bt` `∀ D κ₁ κr ρr L v g`
 `∃ μ` `∀ Γ χ p`. No constant depends on `L`, `Γ`, `χ` or `p`.
* Object: `K` is the normalized (`(n + 2)! W`)
 quotient kernel of root-pinned rows sampled with leg twists `χ(label)`
; the mark is `JetKernel.trim D 0` of its fundamental-domain lift
 (`finiteVolumeInitialMark`), hence `JetKernel.IsIrrelevant`.
* Premises: smallness of `ε`; `ReferenceUVTorusPotentialBounds` for the potential;
 `L ≥ 1`; `‖g‖ < γ₀`; validity of the trim sampler at scale `0` and
 `2 s_0 ≤ 1` for the sampling of the reference rows; the decay and degree
 compatibility conditions `4 κr √s_0 ≤ 2 κ₁`, `κ₁ ≤ min κ (c √s_0 / 4)`,
 `κr ≤ cT`, `4 (2 ρr √s_0 B) ε < 1` (choices of parameters, always
 satisfiable by decreasing `κr`, `ρr`); the quotient hypotheses (integer
 periods exactly `Γ`, `vol ≤ #classes`; true for `Γ = Lℤ²`, `L ∈ ℕ`).
 All reference-bound hypotheses at scale `0` (`hAbs`, `hΔ`) are discharged inside
 from `referenceUV_torusUniformComparison`.
* NOT proved here: (C3) the coefficient family is at reference scale `0`,
 whose retained momenta reach radius `2`, while the sampler is exact only
 for `‖q‖ ≤ 2 s_0 ≤ 1`, and `D` is not tied to the reference dispersion;
 (C5) that the periodization of the lift reproduces the quotient action
 (antisymmetry and covariance of the quotient kernel); the local part
 `L₀ V₀` (O4(iii)); the smooth-potential remainders.
-/

end TiltedIsing.Impl.RG
