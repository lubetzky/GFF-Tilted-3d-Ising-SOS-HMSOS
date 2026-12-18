-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkRowNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointEvaluation
public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointSupport
import Mathlib.Tactic

/-! # The degree sum of the initial marks in the quotient row norm

A family of source-free lifted coefficient measures, one for each
fermion degree `f` and reference word, pinned at the first fermion slot,
gives initial-mark measures: the empty source block of the chart
is dropped, the reference word of a label word is its preimage,
and odd degrees are `0` (the reference action is even). The quotient
row norm of the derivative-free kernel of root-pinned rows is then at
most `s⁻²` times the degree sum, with fugacity `a = ρ √s B` per field,
of the Steiner-weighted variations. For the actual ultraviolet-limit
family this degree sum is the one bounded by
`referenceUV_torusEndpoint_evaluate_sourceFree`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Drop the empty source block of a source-free chart. -/
@[expose] def referenceTorus_dropSources (f : ℕ) (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
    Fin f → ℝ × ℝ :=
  fun i => x (Sum.inl i)

theorem referenceTorus_dropSources_measurable (f : ℕ) :
    Measurable (referenceTorus_dropSources f) :=
  Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)

/-- Dropping the empty source block does not change the Steiner weight. -/
theorem referenceTorus_torusSteinerWeight_dropSources (L : ℝ) [Fact (0 < L)] (κ : ℝ) (f : ℕ)
    (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (referenceTorus_dropSources f x) =
      referenceUV_torusSteinerWeight L κ x := by
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  congr 2
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, referenceTorus_dropSources]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  · rintro ⟨j, rfl⟩
    rcases j with i | e
    · exact ⟨i, rfl⟩
    · exact e.elim0

/-- The torus Steiner weight increases with the decay constant. -/
theorem referenceTorus_torusSteinerWeight_mono {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] {κ₁ κ : ℝ} (hκ : κ₁ ≤ κ) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ₁ x ≤ referenceUV_torusSteinerWeight L κ x := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  have hS := referenceUV_steinerLength_nonneg
    (Finset.univ.image fun i => referenceUV_toSquareTorus L (x i))
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Classical.arbitrary I))⟩
  gcongr

/-- The initial-mark measures of a source-free family: the 
preimage word, the source block dropped, and `0` in odd degree. -/
@[expose] noncomputable def referenceTorus_uvLimitMarkMeasure
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) : VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ := by
  classical
  exact if Even (n + 2) then
    (ν (n + 2) (referenceTorus_jetToLabel ∘ α)).map (referenceTorus_dropSources (n + 2))
  else 0

/-- The prefactor of degree `n + 2` of the quotient row norm. -/
theorem referenceTorus_rowNorm_prefactor (ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) (n : ℕ) :
    ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) =
      ENNReal.ofReal (s ^ (-2 : ℝ)) * ENNReal.ofReal (ρ * Real.sqrt s) ^ (n + 2) := by
  have h1 : s ^ ((n + 2 : ℝ) / 2 - 2) = s ^ (-2 : ℝ) * Real.sqrt s ^ (n + 2) := by
    rw [sub_eq_add_neg, Real.rpow_add hs, mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le]
    congr 2
    push_cast
    ring
  rw [h1, ← ENNReal.ofReal_pow (mul_nonneg hρ (Real.sqrt_nonneg s)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  congr 1
  rw [mul_pow]
  ring

/-- Degree sum of the initial marks in the quotient row norm, for a
general pinned source-free family. -/
theorem referenceTorus_uvLimitMarkKernel_rowNorm_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ₁ κ : ℝ, 0 ≤ κ₁ → κ₁ ≤ κ →
      κ₁ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      ∀ (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
      (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
      (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
        ∃ γ : Γ, δ = rgIntegerDisplacement γ.val) →
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) →
      ∀ (τ : Γ → ℂ), (∀ b, ‖τ b‖ = 1) →
      ∀ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ f α, IsFiniteMeasure (ν f α).variation) →
      (∀ (n : ℕ) α, Even (n + 2) → ∀ᵐ x ∂(ν (n + 2) α).variation, x (Sum.inl 0) = 0) →
      ∀ κ' ρ s : ℝ, 0 ≤ κ' → 0 ≤ ρ → 0 < s → κ' * Real.sqrt s ≤ 2 * κ₁ →
      finiteVolumeJetRowNorm Γ (referenceTorus_initialMarkKernel L Γ τ
          (shellInverseFourierInterpolation (renormalizedExternalCutoff D h))
          (referenceTorus_uvLimitMarkMeasure ν)) κ' ρ s ≤
        ENNReal.ofReal (s ^ (-2 : ℝ)) * ∑' f : ℕ, (ENNReal.ofReal (ρ * Real.sqrt s) * B) ^ f *
          ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(ν f α).variation := by
  classical
  obtain ⟨C, c, hC, hc, hrow⟩ := referenceTorus_initialMarkKernel_rowNorm_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ₁ κ hκ₁ hκκ hκc B L _ Γ _ hΓ hper hvol τ hτ ν hfin hpin κ' ρ s hκ' hρ hs hκs
  let μ := referenceTorus_uvLimitMarkMeasure ν
  let φ := fun m => referenceTorus_dropSources m
  have hφ (m : ℕ) : Measurable (φ m) := referenceTorus_dropSources_measurable m
  -- the measures are finite and pinned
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
  -- the Steiner integrals of the measures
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
  have H := hrow D h hd κ₁ hκ₁ hκc L Γ hΓ hper hvol τ hτ μ hfinμ hpinμ κ' ρ s hκ' hs.le hκs
  refine H.trans ?_
  let G : ∀ f : ℕ, ℝ≥0∞ := fun f => (ENNReal.ofReal (ρ * Real.sqrt s) * B) ^ f *
    ∑ α : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(ν f α).variation
  have hterm (n : ℕ) :
      ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 2) : ℝ≥0∞)⁻¹ * ∑ α : Fin (n + 2) → Fin 4,
          B ^ (n + 2) * ∫⁻ z, referenceUV_torusSteinerWeight L κ₁ z ∂(μ n α).variation) ≤
        ENNReal.ofReal (s ^ (-2 : ℝ)) * G (n + 2) := by
    have hfac : (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
    let e : (Fin (n + 2) → Fin 4) ≃ (Fin (n + 2) → Bool × Bool) :=
      Equiv.arrowCongr (Equiv.refl _) referenceTorus_labelEquiv.symm
    have hsum : (∑ α : Fin (n + 2) → Fin 4, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation) =
        ∑ α : Fin (n + 2) → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(ν (n + 2) α).variation :=
      Fintype.sum_equiv e _ _ fun α => rfl
    rw [referenceTorus_rowNorm_prefactor ρ s hρ hs n, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ENNReal.ofReal (ρ * Real.sqrt s) ^ (n + 2) * (1 * ∑ α : Fin (n + 2) → Fin 4,
          B ^ (n + 2) * ∫⁻ x, referenceUV_torusSteinerWeight L κ x
            ∂(ν (n + 2) (referenceTorus_jetToLabel ∘ α)).variation) :=
          mul_le_mul' le_rfl (mul_le_mul' hfac
            (Finset.sum_le_sum fun α _ => mul_le_mul' le_rfl (hint n α)))
      _ = G (n + 2) := by
        rw [one_mul, ← Finset.mul_sum, hsum]
        simp only [G, mul_pow]
        ring
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (s ^ (-2 : ℝ)) * G (n + 2) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (s ^ (-2 : ℝ)) * ∑' n : ℕ, G (n + 2) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (s ^ (-2 : ℝ)) * ∑' f : ℕ, G f :=
      mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 2) G)

/-- The UV-limit coefficients are pinned at their root slot. -/
theorem referenceTorus_uvLimit_pinned
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ : ℝ) (hκ : 0 ≤ κ) (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1) (n : ℕ)
    (α : Fin (n + 2) → Bool × Bool) (r : ℕ) (μ : VectorMeasure ((Fin (n + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hΔ : ∀ N : ℕ, (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(μ - referenceUV_torusCoefficient (r := r + 1) L hL v (Fin.elim0 : Fin 0 → Bool) α N 0 N
        (finSumFinEquiv.symm ⟨0, by omega⟩)).variation) ≤ A * θ ^ N) :
    ∀ᵐ x ∂μ.variation, x (Sum.inl 0) = 0 := by
  have : Nonempty (Fin (r + 1 + 0)) := ⟨⟨0, by omega⟩⟩
  have hj : (finSumFinEquiv.symm ⟨0, by omega⟩ : Fin (n + 2) ⊕ Fin 0) = Sum.inl 0 := by
    rw [show (⟨0, by omega⟩ : Fin (n + 2 + 0)) = Fin.castAdd 0 (0 : Fin (n + 2)) from rfl,
      finSumFinEquiv_symm_apply_castAdd]
  have H := referenceUV_torusEndpointLimit_anchor_eq_zero_ae (r := r + 1) L hL v hv κ hκ A θ
    hA hθ (Fin.elim0 : Fin 0 → Bool) α _ μ hΔ
  rw [hj] at H
  exact H

/-- A summed coefficient series is pinned when every term is. -/
theorem referenceTorus_sumCoefficients_ae {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (c : ℕ → ℂ)
    (hcμ : (∑' n, (c n • μ n).variation Set.univ) ≠ ⊤)
    (p : X → Prop) (hp : ∀ n, ∀ᵐ x ∂(μ n).variation, p x) :
    ∀ᵐ x ∂(referenceUV_sumCoefficients (fun n => c n • μ n) hcμ).variation, p x := by
  have h1 : ∀ᵐ x ∂(Measure.sum fun n => (c n • μ n).variation), p x := by
    rw [Measure.ae_sum_iff]
    intro n
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (hp n) _
  exact ae_mono (referenceUV_sumCoefficients_variation_le _ hcμ) h1

/-- Initial marks of the actual ultraviolet-limit reference family in the
quotient row norm. Under the hypotheses of
`referenceUV_torusEndpoint_evaluate_sourceFree` (the reference-bound hypotheses at
scale `0`), the limiting family `μ` exists, and for every commensurate
torus quotient and unit twist the derivative-free kernel of its
root-pinned rows at coupling `g` has quotient row norm at most
`s⁻² A t (1-t)⁻¹ (1-b)⁻¹`, with `t = ‖g‖/γ`, `b = 4 a ε`, `a = ρ' √s B`. -/
theorem referenceTorus_uvLimitMarkKernel_rowNorm_le_endpoint :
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
          ∀ (τ : Γ → ℂ), (∀ b, ‖τ b‖ = 1) →
          finiteVolumeJetRowNorm Γ (referenceTorus_initialMarkKernel L Γ τ
              (shellInverseFourierInterpolation (renormalizedExternalCutoff D h))
              (referenceTorus_uvLimitMarkMeasure fun f α =>
                referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))) κ' ρ' s ≤
            ENNReal.ofReal (s ^ (-2 : ℝ)) *
              ((Bt+2*Bt*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*γ⁻¹) * (1-‖g‖ₑ*γ⁻¹)⁻¹ *
                (1-4*(ENNReal.ofReal (ρ' * Real.sqrt s) * B)*ENNReal.ofReal ε)⁻¹) := by
  obtain ⟨C, c, hC, hc, hgen⟩ := referenceTorus_uvLimitMarkKernel_rowNorm_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ₁ κ hκ₁ hκκ hκc B L _ hL v hv ε ρ hε hρ γ Bt hγ hγt hBt hAbs hΔ g hg
    κ' ρ' s hκ' hρ' hs hκs ha
  have hκ : 0 ≤ κ := hκ₁.trans hκκ
  obtain ⟨μ, hlim, hsum, hbound⟩ := referenceUV_torusEndpoint_evaluate_sourceFree L hL v κ ε ρ
    hκ hε hρ γ Bt hγ hγt hBt hAbs hΔ g (ENNReal.ofReal (ρ' * Real.sqrt s) * B) hg ha
  refine ⟨μ, hlim, hsum, ?_⟩
  intro Γ _ hΓ hper hvol τ hτ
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
  have H := hgen D h hd κ₁ κ hκ₁ hκκ hκc L Γ hΓ hper hvol τ hτ ν hfin hpin κ' ρ' s hκ' hρ' hs hκs
  exact H.trans (mul_le_mul' le_rfl hbound)

/-! ## Statement (helpers, not a source node)

* `referenceTorus_uvLimitMarkMeasure`: the initial-mark measures of a
 source-free family `ν f α` (chart, root slot `Sum.inl 0`): 
 preimage word, empty source block dropped, `0` in odd degree.
* `referenceTorus_uvLimitMarkKernel_rowNorm_le` (general family): the
 quotient row norm of the derivative-free kernel is at most
 `s⁻² Σ_f (ρ √s B)^f Σ_α ∫⁻ Steiner_κ d|ν f α|`, for `κ₁ ≤ κ`,
 `κ₁ ≤ c √s_h / 4` and `κ' √s ≤ 2 κ₁`.
* `referenceTorus_uvLimitMarkKernel_rowNorm_le_endpoint` (actual family):
 under the hypotheses of `referenceUV_torusEndpoint_evaluate_sourceFree`
 (the scale-`0` reference-bound hypotheses `hAbs`, `hΔ`), with `4 a ε < 1`,
 `a = ρ' √s B`: the UV-limit family exists and its initial marks at
 coupling `g` have quotient row norm at most
 `s⁻² A t (1-t)⁻¹ (1-4aε)⁻¹`, `t = ‖g‖/γ`. Uniform in `L`, `Γ`, the twist.
* NOT proved here: the discharge of `hAbs`, `hΔ` from
 `referenceUV_theoremOne_item1`/`item4` at `h = 0` (not attempted in this
 file); the torus local part ( item 1).
-/

end TiltedIsing.Impl.RG
