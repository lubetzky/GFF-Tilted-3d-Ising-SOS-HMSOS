-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkRowNorm
import Mathlib.Tactic

/-! # Leg-dependent twists and the factorial normalization

C7. The finite-volume periodization twists each leg by a character
depending on its label: `τ_ω⁻¹` on black and `τ_ω` on white legs
(`finiteVolumeBBFPhysicalInput_hasSum_at_pivot`). The root-pinned row
below samples leg `i` with its own twist `τ i`; the kernel takes the twist
of a leg from its colour/flavour label through an arbitrary family
`χ : Fin 4 → Γ → ℂ` of unit-modulus functions, which contains the
choice.

C2. The semantics of a kernel is `(n!)⁻¹ Σ K ∏ φ`
(`jetCoefficientLowForm`), while the reference coefficient
`referenceUV_torusCoefficient` is the signed permutation average `W` of
`V = Σ ∫ W ψ ⋯ ψ`. The kernel of the reference action is therefore
`(n + 2)! W`; the kernel below carries this factor, and its quotient row
norm is bounded without discarding any factorial.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The root-pinned finite-quotient row with a separate twist on every
leg (root leg `0`). -/
@[expose] noncomputable def referenceTorus_twistedMarkRow
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (τ : Fin (n + 1) → Γ → ℂ)
    (k : ℝ × ℝ → ℂ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (a : Fin n → (ℤ × ℤ) ⧸ Γ) : ℂ :=
  ∫ᵛ z, referenceUV_torusTwistedSamplingRow Γ (τ 0) k (referenceUV_squareCellLift L z.1) 0 *
      ∏ i : Fin n, referenceUV_torusTwistedSamplingRow Γ (τ i.succ) k
        (referenceUV_squareCellLift L z.1 + z.2 i.succ) (a i)
    ∂[ContinuousLinearMap.mul ℝ ℂ;
      ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ
        (ContinuousLinearMap.mul ℝ ℂ)]

/-- The weighted quotient mass of a leg-twisted row: the planar row
constant per non-root leg, one root integral, and the Steiner-weighted
variation of the pinned measure. Uniform in the twists. -/
theorem referenceTorus_twistedMarkRow_weighted_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (hΓ : ∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0)
    (n : ℕ) (τ : Fin (n + 1) → Γ → ℂ) (hτ : ∀ i b, ‖τ i b‖ = 1)
    (k : ℝ × ℝ → ℂ) (hk : Measurable k) (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ z ∂μ.variation, z 0 = 0) :
    let p := referenceTorus_quotientSite L Γ
    (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ,
      ENNReal.ofReal (letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _
        referenceUV_steinerTupleWeight κ (Fin.cons (p 0) (p ∘ a))) *
        ‖referenceTorus_twistedMarkRow L Γ τ k μ a‖ₑ) ≤
      C ^ n * ((∫⁻ t, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ t (p 0)) *
          referenceTorus_rowMajorant Γ k (referenceUV_squareCellLift L t) 0) *
        ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation) := by
  classical
  intro p
  let D := ReferenceUVSquareTorus L
  let Q := referenceUV_toSquareTorus L
  let ℓ := referenceUV_squareCellLift L
  let R (i : Fin (n + 1)) := referenceUV_torusTwistedSamplingRow Γ (τ i) k
  let M := referenceTorus_rowMajorant Γ k
  let e (x y : D) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x y)
  let K (a : Fin n → (ℤ × ℤ) ⧸ Γ) (z : D × (Fin (n + 1) → ℝ × ℝ)) :=
    R 0 (ℓ z.1) 0 * ∏ i : Fin n, R i.succ (ℓ z.1 + z.2 i.succ) (a i)
  let w' (u : Fin (n + 1) → ℝ × ℝ) := referenceUV_torusSteinerWeight L κ (Fin.cons 0 (u ∘ Fin.succ))
  let W (a : Fin n → (ℤ × ℤ) ⧸ Γ) := ENNReal.ofReal
    (letI : DecidableEq D := Classical.decEq _;
      referenceUV_steinerTupleWeight κ (Fin.cons (p 0) (p ∘ a) : Fin (n + 1) → D))
  let root (t : D) := e t (p 0) * M (ℓ t) 0
  let b (i : Fin n) (z : D × (Fin (n + 1) → ℝ × ℝ)) (c : (ℤ × ℤ) ⧸ Γ) :=
    e (Q (ℓ z.1 + z.2 i.succ)) (p c) * M (ℓ z.1 + z.2 i.succ) c
  have hed (u : D) : Measurable (fun t => e t u) := by
    unfold e referenceUV_steinerEdgeWeight
    fun_prop
  have hℓ : Measurable ℓ := referenceUV_squareCellLift_measurable L
  have hw' : Measurable w' := (referenceUV_torusSteinerWeight_measurable L κ).comp
    (Measurable.of_eval fun i => Fin.cases (by simpa only [Fin.cons_zero] using measurable_const)
      (fun j => by
        simpa only [Fin.cons_succ, Function.comp_apply] using (measurable_pi_apply j.succ)) i)
  have hroot : Measurable root :=
    (hed (p 0)).mul ((referenceTorus_rowMajorant_measurable Γ k hk 0).comp hℓ)
  have hpos (i : Fin n) : Measurable (fun z : D × (Fin (n + 1) → ℝ × ℝ) => ℓ z.1 + z.2 i.succ) :=
    (hℓ.comp measurable_fst).add ((measurable_pi_apply i.succ).comp measurable_snd)
  have hb (i : Fin n) (c : (ℤ × ℤ) ⧸ Γ) : Measurable (fun z => b i z c) :=
    ((hed (p c)).comp ((referenceUV_toSquareTorus_measurable L).comp (hpos i))).mul
      ((referenceTorus_rowMajorant_measurable Γ k hk c).comp (hpos i))
  have hmass (i : Fin n) (z : D × (Fin (n + 1) → ℝ × ℝ)) : ∑ c, b i z c ≤ C :=
    referenceTorus_rowMajorant_mass_le L κ hκ Γ hΓ k _ C (hrow _)
  have hglue (a : Fin n → (ℤ × ℤ) ⧸ Γ) (z : D × (Fin (n + 1) → ℝ × ℝ)) :
      W a * ‖K a z‖ₑ ≤ (root z.1 * w' z.2) * ∏ i, b i z (a i) := by
    let X : Fin (n + 1) → D := Fin.cons z.1 (fun i => Q (ℓ z.1 + z.2 i.succ))
    let Y : Fin (n + 1) → D := Fin.cons (p 0) (p ∘ a)
    have h := ENNReal.ofReal_le_ofReal (referenceUV_steinerTupleWeight_reconstruction_le κ hκ X Y)
    rw [ENNReal.ofReal_mul (by
        unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => by
        unfold referenceUV_steinerEdgeWeight; positivity)] at h
    have hX := referenceTorus_restoredPositions_weight n L κ z.1 z.2
    have hWX : W a ≤ w' z.2 * ∏ j, e (X j) (Y j) :=
      h.trans_eq (congrArg (· * ∏ j, e (X j) (Y j)) hX)
    have hK : ‖K a z‖ₑ ≤ M (ℓ z.1) 0 * ∏ i : Fin n, M (ℓ z.1 + z.2 i.succ) (a i) := by
      unfold K
      rw [enorm_mul]
      apply mul_le_mul' (referenceTorus_twistedRow_enorm_le Γ (τ 0) (hτ 0) k _ 0)
      rw [show ‖∏ i : Fin n, R i.succ (ℓ z.1 + z.2 i.succ) (a i)‖ₑ =
          ∏ i : Fin n, ‖R i.succ (ℓ z.1 + z.2 i.succ) (a i)‖ₑ by
        simp only [← ofReal_norm, norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]]
      exact Finset.prod_le_prod fun i _ =>
        referenceTorus_twistedRow_enorm_le Γ (τ i.succ) (hτ i.succ) k _ (a i)
    refine (mul_le_mul' hWX hK).trans_eq ?_
    simp only [Fin.prod_univ_succ, X, Y, Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
      root, b, Finset.prod_mul_distrib]
    ring
  have H := referenceUV_rootedEndpoint_sampling_bound_of_gluing n
    (volume : Measure D) μ K w' W root b (fun _ => C) hw' hroot hb hglue hmass
  have he : (∫⁻ z, w' z ∂μ.variation) =
      ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation := by
    apply lintegral_congr_ae
    filter_upwards [hpin] with z hz
    have hz' : (Fin.cons 0 (z ∘ Fin.succ) : Fin (n + 1) → ℝ × ℝ) = z := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simpa only [Fin.cons_zero] using hz.symm
    unfold w'
    rw [hz']
  rw [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at H
  exact H

/-- The leg-twisted row with the actual sampler: constant
`B ^ (n + 1)`, uniform in the side length, the quotient, the twists and
the degree. -/
theorem referenceTorus_twistedMarkRow_sampler_weighted_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ : ℝ, 0 ≤ κ →
      κ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      ∀ (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
      (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
      (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
        ∃ γ : Γ, δ = rgIntegerDisplacement γ.val) →
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) →
      ∀ (n : ℕ) (τ : Fin (n + 1) → Γ → ℂ), (∀ i b, ‖τ i b‖ = 1) →
      ∀ (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation],
      (∀ᵐ z ∂μ.variation, z 0 = 0) →
      let p := referenceTorus_quotientSite L Γ
      (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ,
        ENNReal.ofReal (letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _;
          referenceUV_steinerTupleWeight κ (Fin.cons 0 (p ∘ a))) *
          ‖referenceTorus_twistedMarkRow L Γ τ
            (shellInverseFourierInterpolation (renormalizedExternalCutoff D h)) μ a‖ₑ) ≤
        B ^ (n + 1) * ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation := by
  obtain ⟨C, c, hC, hc, hrow⟩ := referenceTorus_sampler_steinerRow_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ hκ hκc B L _ Γ _ hΓ hper hvol n τ hτ μ _ hpin p
  have hr := hrow D h hd κ hκ hκc
  have hk := (jetSampling_continuous D h).measurable
  have H := referenceTorus_twistedMarkRow_weighted_le L κ hκ Γ hΓ n τ hτ _ hk B hr μ hpin
  have hR := referenceTorus_initialMark_rootIntegral_le L κ hκ Γ hΓ hper hvol _ hk B hr
  have hp0 : referenceTorus_quotientSite L Γ 0 = 0 := referenceTorus_quotientSite_zero L Γ hΓ
  have H2 := H.trans (mul_le_mul' le_rfl (mul_le_mul' hR le_rfl))
  rw [hp0] at H2
  refine H2.trans_eq ?_
  rw [pow_succ, mul_assoc]

/-- The kernel of a pinned coefficient family: on
derivative-free words, `(n + 2)!` times the leg-twisted row, the twist of
each leg read off its colour/flavour label; zero on words with a jet. -/
@[expose] noncomputable def referenceTorus_twistedMarkKernel
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) (χ : Fin 4 → Γ → ℂ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 2) → Fin 4) → VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) : ℂ := by
  classical
  exact if ∀ i, (a i).2 = JetMultiIndex.zero then
    ((n + 2).factorial : ℂ) * referenceTorus_twistedMarkRow L Γ (n := n + 1)
      (fun i => χ (a i).1) k (μ n fun i => (a i).1) q
  else 0

/-- The quotient row norm of the normalized leg-twisted kernel,
with no factorial discarded: the factor `(n + 2)!` of the kernel cancels
the `((n + 2)!)⁻¹` of the norm. -/
theorem referenceTorus_twistedMarkKernel_rowNorm_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ : ℝ, 0 ≤ κ →
      κ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      ∀ (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
      (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
      (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
        ∃ γ : Γ, δ = rgIntegerDisplacement γ.val) →
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) →
      ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) →
      ∀ (μ : (n : ℕ) → (Fin (n + 2) → Fin 4) → VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ),
      (∀ n α, IsFiniteMeasure (μ n α).variation) →
      (∀ n α, ∀ᵐ z ∂(μ n α).variation, z 0 = 0) →
      ∀ κ' ρ s : ℝ, 0 ≤ κ' → 0 ≤ s → κ' * Real.sqrt s ≤ 2 * κ →
      finiteVolumeJetRowNorm Γ (referenceTorus_twistedMarkKernel L Γ χ
          (shellInverseFourierInterpolation (renormalizedExternalCutoff D h)) μ) κ' ρ s ≤
        ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          ∑ α : Fin (n + 2) → Fin 4,
            B ^ (n + 2) * ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂(μ n α).variation := by
  classical
  obtain ⟨C, c, hC, hc, hrow⟩ := referenceTorus_twistedMarkRow_sampler_weighted_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ hκ hκc B L _ Γ _ hΓ hper hvol χ hχ μ hfin hpin κ' ρ s hκ' hs hκs
  let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
  let K := referenceTorus_twistedMarkKernel L Γ χ k μ
  unfold finiteVolumeJetRowNorm
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl ?_
  let f : (Fin (n + 2) → JetLeg) → ℝ≥0∞ := fun a => ENNReal.ofReal
    (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ, (s ^ jetWordOrder a *
      Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) * ‖K n a q‖)
  let g := fun α : Fin (n + 2) → Fin 4 => fun i => ((α i, JetMultiIndex.zero) : JetLeg)
  have hsupp : Function.support f ⊆ Set.range g := by
    intro a ha
    by_contra hna
    apply ha
    have hz : ¬ ∀ i, (a i).2 = JetMultiIndex.zero := by
      intro hall
      exact hna ⟨fun i => (a i).1, funext fun i => Prod.ext rfl (hall i).symm⟩
    have hK (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) : K n a q = 0 := by
      change referenceTorus_twistedMarkKernel L Γ χ k μ n a q = 0
      unfold referenceTorus_twistedMarkKernel
      exact ite_eq_right_of_eq_false _ _ (eq_false hz)
    simp only [f, hK, norm_zero, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero]
  have hfac0 : ((Nat.factorial (n + 2) : ℝ≥0∞)) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hfact : ((Nat.factorial (n + 2) : ℝ≥0∞)) ≠ ⊤ := by simp
  have hterm (α : Fin (n + 2) → Fin 4) :
      f (g α) ≤ (Nat.factorial (n + 2) : ℝ≥0∞) *
        (B ^ (n + 2) * ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂(μ n α).variation) := by
    have hord : jetWordOrder (g α) = 0 := by
      unfold jetWordOrder
      refine Finset.sum_eq_zero fun i _ => ?_
      rfl
    have hKα (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
        K n (g α) q = ((n + 2).factorial : ℂ) * referenceTorus_twistedMarkRow L Γ (n := n + 1)
          (fun i => χ (α i)) k (μ n α) q := by
      change referenceTorus_twistedMarkKernel L Γ χ k μ n (g α) q = _
      unfold referenceTorus_twistedMarkKernel
      exact ite_eq_left_of_eq_true _ _ (eq_true fun i => rfl)
    have := hfin n α
    have H := hrow D h hd κ hκ hκc L Γ hΓ hper hvol (n + 1) (fun i => χ (α i))
      (fun i b => hχ _ b) (μ n α) (hpin n α)
    rw [show B ^ (n + 2) = B ^ (n + 1 + 1) from rfl]
    refine le_trans ?_ (mul_le_mul' le_rfl H)
    change ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ, (s ^ jetWordOrder (g α) *
        Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) *
          ‖K n (g α) q‖) ≤ _
    rw [hord, ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity), Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hn : ‖((n + 2).factorial : ℂ)‖ₑ = ((n + 2).factorial : ℝ≥0∞) := by
      rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    rw [hKα, pow_zero, one_mul, norm_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, hn, mul_left_comm]
    exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (referenceTorus_jetRowWeight_le L Γ hΓ hper q κ κ' s hκ' hs hκs)) le_rfl)
  change (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹ * (∑' a, f a) ≤ _
  rw [← (referenceTorus_zeroJetWord_injective (n + 2)).tsum_eq hsupp, tsum_fintype]
  calc (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹ * ∑ α, f (g α)
      ≤ (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹ * ∑ α : Fin (n + 2) → Fin 4,
          (Nat.factorial (n + 2) : ℝ≥0∞) *
            (B ^ (n + 2) * ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂(μ n α).variation) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => hterm α)
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc, ENNReal.inv_mul_cancel hfac0 hfact, one_mul]

end TiltedIsing.Impl.RG
