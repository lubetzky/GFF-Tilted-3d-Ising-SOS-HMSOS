-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusLatticeEndpoint
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarksIrrelevant
public import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import Mathlib.Tactic

/-! # The integrated reference ultraviolet kernels as initial marks, scale tied

§5.7.3 [`sec:height-gaussianity`] (scale tie and sampler range), on
top of C1, C2, C4, C7 (`UVRemovedReferenceTorusInitialMarksIrrelevant`).

The reference model is fixed in adapted units (side `L ≥ 1`, its
scale-`0` cutoff retains momenta of norm `< 2`; the reference bounds apply
there). On the lattice it is the model stretched by `λ = 2^t`: side `λ L`,
potential `referenceUV_latticePotential L hL t v`, reference scale `-t`
(§5.7.3 [`sec:height-gaussianity`], where the lattice and reference source kernels are compared, with the fixed initial scalar, the
ultraviolet shells and the initial remainders estimated at the starting scale). For
`1 ≤ 2^t s_0` every momentum the lattice-unit coefficients retain lies in
the plateau of the sampler at scale `0`
(`referenceTorus_scaleTie_samplerExact`), and such `t` exists with
`2^t s_0 ≤ 2` (`referenceTorus_scaleTie_exists`). The marks are the
trims at scale `0` of the lifted, normalized, leg-twisted quotient
kernels of these lattice-unit coefficients; they are irrelevant and
bounded uniformly in `L`, the quotient, the twists and the Fermi datum.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- **Sampler range.** If `1 ≤ 2^t s_0`, every momentum mode that the
lattice-unit reference cutoff at reference scale `-t` retains (cutoff value
`≠ 0`) lies in the plateau `‖q‖ ≤ 2 s_0` of the sampler at scale `0`,
where the sampler's cutoff is identically one. -/
theorem referenceTorus_scaleTie_samplerExact (D : InfraredShellData) (t : ℕ)
    (htie : 1 ≤ (2 : ℝ) ^ t * infraredScale D 0) (L : ℝ) (k : ℤ × ℤ)
    (hk : referenceDensityScaleCutoff ((2 : ℝ) ^ t * L) (-(t : ℤ)) k ≠ 0) :
    ‖referenceDensityPhysicalModeMomentum ((2 : ℝ) ^ t * L) k‖ ≤ 2 * infraredScale D 0 ∧
      renormalizedExternalCutoff D 0 (referenceDensityPhysicalModeMomentum ((2 : ℝ) ^ t * L) k) =
        1 := by
  set q := referenceDensityPhysicalModeMomentum ((2 : ℝ) ^ t * L) k
  have h2 : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hm : momentumNorm ((2 : ℝ) ^ t • q) < 2 := by
    by_contra hc
    apply hk
    unfold referenceDensityScaleCutoff referenceDensityShellMomentum
    rw [neg_neg, zpow_natCast]
    exact honeycombShellCutoff_zero _ (not_lt.mp hc)
  have hn : (2 : ℝ) ^ t * ‖q‖ < 2 := by
    have h1 := honeycomb_productNorm_le_momentumNorm ((2 : ℝ) ^ t • q)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2] at h1
    linarith
  have hq : ‖q‖ ≤ 2 * infraredScale D 0 := by
    have hs : 0 < infraredScale D 0 := div_pos D.dStar.property (by positivity)
    have : (2 : ℝ) ^ t * ‖q‖ ≤ (2 : ℝ) ^ t * (2 * infraredScale D 0) := by
      nlinarith [norm_nonneg q]
    exact le_of_mul_le_mul_left this h2
  exact ⟨hq, renormalizedExternalCutoff_one D 0 q hq⟩

/-- A scale tie exists: with `2 s_0 ≤ 1` there is `t` with `1 ≤ 2^t s_0 ≤ 2`. -/
theorem referenceTorus_scaleTie_exists (D : InfraredShellData)
    (hd : 2 * infraredScale D 0 ≤ 1) :
    ∃ t : ℕ, 1 ≤ (2 : ℝ) ^ t * infraredScale D 0 ∧ (2 : ℝ) ^ t * infraredScale D 0 ≤ 2 := by
  have hs : 0 < infraredScale D 0 := div_pos D.dStar.property (by positivity)
  have hx : 1 ≤ (infraredScale D 0)⁻¹ := by
    rw [one_le_inv₀ hs]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · rw [pow_succ] at hn2
    have h := (mul_lt_mul_iff_of_pos_right hs).mpr hn2
    rw [inv_mul_cancel₀ hs.ne'] at h
    exact h.le
  · have h := (mul_le_mul_iff_of_pos_right hs).mpr hn1
    rw [inv_mul_cancel₀ hs.ne'] at h
    rw [pow_succ]
    nlinarith

/-- The lattice-unit ultraviolet-limit family: normalized, leg-twisted
quotient row norm on the torus of side `2^t L`, under the scale-`0`
reference-bound hypotheses in adapted units (side `L`). -/
theorem referenceTorus_latticeMarkKernel_rowNorm_le_endpoint :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ (t : ℕ) (κ₁ κ : ℝ), 0 ≤ κ₁ →
      κ₁ ≤ κ / Real.sqrt ((2 : ℝ) ^ t) →
      κ₁ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      let sq := ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ t))
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) [Fact (0 < (2 : ℝ) ^ t * L)]
        (hL' : 0 < (2 : ℝ) ^ t * L) (v : ReferenceUVSquareTorus L → ℂ), Continuous v →
      ∀ Bv : ℝ, (∀ z, ‖v z‖ ≤ Bv) →
      ∀ (ε ρ : ℝ), 0 < ε → 0 < ρ → ∀ (γ Bt : ℝ≥0∞), γ ≠ 0 → γ ≠ ⊤ → Bt ≠ ⊤ →
      (∀ N : ℕ, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
        (referenceUV_sourceFugacity ρ 0)
        (referenceUV_torusSteinerInputMass L hL v N 0 N κ (referenceUV_fermionFugacity ε 0)) ≤
          Bt) →
      (∀ N : ℕ, referenceUV_torusNormalizedCutoffDifference L hL (N+1) 0 (N+1) N v κ ε ρ γ ≤
        2*Bt*(3/4 : ℝ≥0∞)^N) →
      ∀ (g : ℂ), ‖g‖ₑ*γ⁻¹ < 1 →
      ∀ κ' ρ' s : ℝ, 0 ≤ κ' → 0 ≤ ρ' → 0 < s → κ' * Real.sqrt s ≤ 2 * κ₁ →
      4 * ((ENNReal.ofReal (ρ' * Real.sqrt s) * B) * sq) * ENNReal.ofReal ε < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
            (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
          (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t)) x
              ∂(μ f α r-W).variation) ≤
            sq^f*((2*Bt*((ENNReal.ofReal ε)^f*(γ⁻¹)^(r+1)))*(3/4 : ℝ≥0∞)^N*
              (1-3/4 : ℝ≥0∞)⁻¹)) ∧
        ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
            (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
          (∀ b : Γ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) (rgIntegerDisplacement b.val) = 0) →
          (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) δ = 0 →
            ∃ γ' : Γ, δ = rgIntegerDisplacement γ'.val) →
          (volume : Measure (ReferenceUVSquareTorus ((2 : ℝ) ^ t * L))) Set.univ ≤
            Fintype.card ((ℤ × ℤ) ⧸ Γ) →
          ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) →
          finiteVolumeJetRowNorm Γ (referenceTorus_twistedMarkKernel ((2 : ℝ) ^ t * L) Γ χ
              (shellInverseFourierInterpolation (renormalizedExternalCutoff D h))
              (referenceTorus_uvLimitMarkMeasure fun f α =>
                referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))) κ' ρ' s ≤
            ENNReal.ofReal (s ^ (-2 : ℝ)) *
              ((Bt+2*Bt*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*γ⁻¹) * (1-‖g‖ₑ*γ⁻¹)⁻¹ *
                (1-4*((ENNReal.ofReal (ρ' * Real.sqrt s) * B) * sq)*ENNReal.ofReal ε)⁻¹) := by
  obtain ⟨C, c, hC, hc, hgen⟩ := referenceTorus_twistedMarkKernel_degreeSum_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd t κ₁ κ hκ₁ hκκ hκc B sq L _ hL _ hL' v hv Bv hBv ε ρ hε hρ γ Bt hγ hγt hBt hAbs
    hΔ g hg κ' ρ' s hκ' hρ' hs hκs ha
  have hsq : 0 < Real.sqrt ((2 : ℝ) ^ t) := Real.sqrt_pos.mpr (by positivity)
  have hκ : 0 ≤ κ := by
    have := hκ₁.trans hκκ
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hsq))
  obtain ⟨μ, hlim, hpinμ, hsum, hbound⟩ := referenceTorus_latticeEndpoint_evaluate L hL t hL' v hv
    Bv hBv κ ε ρ hκ hε hρ γ Bt hγ hγt hBt hAbs hΔ g (ENNReal.ofReal (ρ' * Real.sqrt s) * B) hg ha
  refine ⟨μ, hlim, hsum, ?_⟩
  intro Γ _ hΓ hper hvol χ hχ
  let ν := fun f (α : Fin f → Bool × Bool) =>
    referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hsum f α)
  have hfin (f : ℕ) (α : Fin f → Bool × Bool) : IsFiniteMeasure (ν f α).variation := by
    have : IsFiniteMeasure (Measure.sum fun r => (g^(r+1) • μ f α r).variation) :=
      ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]; exact lt_top_iff_ne_top.mpr (hsum f α)⟩
    exact isFiniteMeasure_of_le _ (referenceUV_sumCoefficients_variation_le _ (hsum f α))
  have hpin (n : ℕ) (α : Fin (n + 2) → Bool × Bool) (he : Even (n + 2)) :
      ∀ᵐ x ∂(ν (n + 2) α).variation, x (Sum.inl 0) = 0 :=
    referenceTorus_sumCoefficients_ae _ (fun r => g^(r+1)) (hsum (n+2) α) _
      fun r => hpinμ n α r he
  have H := hgen D h hd κ₁ (κ / Real.sqrt ((2 : ℝ) ^ t)) hκ₁ hκκ hκc ((2 : ℝ) ^ t * L) Γ hΓ hper
    hvol χ hχ ν hfin hpin κ' ρ' s hκ' hρ' hs hκs
  exact H.trans (mul_le_mul' le_rfl hbound)

variable [JetSamplingKernel]

/-- **The integrated reference ultraviolet kernels are irrelevant initial
marks, at the faithful scale.** As
`referenceTorus_initialMarks_irrelevant_uniform`, but the sampled family
is the reference model in lattice units: side `2^t L`, potential
`referenceUV_latticePotential L hL t v`, reference scale `-t`. For
`1 ≤ 2^t s_0` the retained momenta lie in the sampler plateau
(`referenceTorus_scaleTie_samplerExact`). Every constant is uniform in the
adapted side `L ≥ 1`, the quotient, the twists and the Fermi datum; the
lattice parameters enter only through `s_0` and `√(2^t)`. -/
theorem referenceTorus_initialMarks_irrelevant_uniform_lattice :
    ∃ cS cT : ℝ, 1 ≤ cS ∧ 0 < cT ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ κ : ℝ, 0 < κ ∧ ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
      ∃ γ₀ > 0, ∃ Bt : ℝ≥0∞, Bt ≠ ⊤ ∧
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
      ∀ (t : ℕ) (κ₁ : ℝ), 0 ≤ κ₁ → κ₁ ≤ κ / Real.sqrt ((2 : ℝ) ^ t) →
      κ₁ ≤ c * Real.sqrt (infraredScale D 0) / 4 →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt s / 2) ^ 4) * C)
      let sq := ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ t))
      ∀ κr ρr : ℝ, 0 < κr → κr ≤ cT → 0 ≤ ρr → 4 * κr * Real.sqrt s ≤ 2 * κ₁ →
      4 * ((ENNReal.ofReal (2 * ρr * Real.sqrt s) * B) * sq) * ENNReal.ofReal ε < 1 →
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ [Fact (0 < (2 : ℝ) ^ t * L)]
        (hL' : 0 < (2 : ℝ) ^ t * L) (v : ReferenceUVSquareTorus L → ℂ),
      ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v →
      ∀ (g : ℂ), ‖g‖ₑ * (ENNReal.ofReal γ₀)⁻¹ < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
            (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
          (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t)) x
              ∂(μ f α r-W).variation) ≤
            sq^f*((2*Bt*((ENNReal.ofReal ε)^f*((ENNReal.ofReal γ₀)⁻¹)^(r+1)))*
              (3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹)) ∧
        ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
            (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
          (∀ b : Γ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) (rgIntegerDisplacement b.val) = 0) →
          (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) δ = 0 →
            ∃ γ' : Γ, δ = rgIntegerDisplacement γ'.val) →
          (volume : Measure (ReferenceUVSquareTorus ((2 : ℝ) ^ t * L))) Set.univ ≤
            Fintype.card ((ℤ × ℤ) ⧸ Γ) →
          ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) → ∀ (p : Fin 2 → ℝ × ℝ),
          let K := referenceTorus_twistedMarkKernel ((2 : ℝ) ^ t * L) Γ χ
            (shellInverseFourierInterpolation (renormalizedExternalCutoff D 0))
            (referenceTorus_uvLimitMarkMeasure fun f α =>
              referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
          (finiteVolumeInitialMark D p Γ K).IsIrrelevant ∧
          (finiteVolumeInitialMark D p Γ K).normAt κr ρr s ≤
            ENNReal.ofReal (3 * cS) * (ENNReal.ofReal (2 + 48 / κr ^ 4) *
              (ENNReal.ofReal (s ^ (-2 : ℝ)) *
                ((Bt+2*Bt*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹) *
                  (1-‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹)⁻¹ *
                  (1-4*((ENNReal.ofReal (2 * ρr * Real.sqrt s) * B) * sq)*
                    ENNReal.ofReal ε)⁻¹))) := by
  obtain ⟨cS, cT, hcS, hcT, htrim⟩ := finiteVolumeInitialMark_normAt_le
  obtain ⟨C, c, hC, hc, hend⟩ := referenceTorus_latticeMarkKernel_rowNorm_le_endpoint
  refine ⟨cS, cT, hcS, hcT, C, c, hC, hc, ?_⟩
  intro ε hε hsmall
  obtain ⟨κ, hκ, ρ, hρ, C₀, hC₀, E, hE, hEdge, hBubble, H⟩ :=
    referenceUV_torusUniformComparison ε hε hsmall
  refine ⟨κ, hκ, ?_⟩
  intro vInf v₁ v₂ hInf h₁ h₂
  obtain ⟨γ₀, hγ₀, K, hK, d, hd, -, hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  refine ⟨γ₀, hγ₀, ENNReal.ofReal (K + d), ENNReal.ofReal_ne_top, ?_⟩
  intro D hD hd0 t κ₁ hκ₁ hκ₁κ hκc s B sq κr ρr hκr hκrc hρr hκs ha L _ hL hL₁ _ hL' v hv g hg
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
  obtain ⟨μ, hlim, hsum, hbound⟩ := hend D 0 hd0 t κ₁ κ hκ₁ hκ₁κ hκc L hL hL' v hv.continuous
    vInf hv.supNorm ε ρ hε hρ (ENNReal.ofReal γ₀) (ENNReal.ofReal (K + d))
    (ENNReal.ofReal_pos.mpr hγ₀).ne' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hAbs hΔ g hg
    (4 * κr) (2 * ρr) s (by positivity) (by positivity) hs0 hκs ha
  refine ⟨μ, hlim, hsum, ?_⟩
  intro Γ _ hΓ hper hvol χ hχ p Kq
  refine ⟨finiteVolumeInitialMark_isIrrelevant D p Γ Kq, ?_⟩
  exact (htrim κr hκr hκrc D hD ρr hρr p Γ Kq).trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hbound Γ hΓ hper hvol χ hχ)))

/-! ## Statement

* Source: §5.7.3 [`sec:height-gaussianity`] (the comparison of the lattice and reference source kernels, with the fixed initial scalar,
 the ultraviolet shells and the initial remainders estimated at the starting scale), Lemma 5.19 [`lem:all-order-reference-sampling`] (adapted cutoff `χ(Aq/s_0)`, here `A = id`).
* Lean: `referenceTorus_initialMarks_irrelevant_uniform_lattice`.
* Object: the reference model in lattice units (side `2^t L`, potential
 `referenceUV_latticePotential L hL t v = 2^{-2t} v(2^{-t}·)`, reference
 scale `-t`, upper cutoffs `N → ∞`), identified through its limit clause;
 its quotient kernel (factorial `(n+2)!`, leg twists `χ (label)`) is
 lifted and trimmed by `JetKernel.trim D 0`.
* Scale tie: `referenceTorus_scaleTie_samplerExact` — for
 `1 ≤ 2^t s_0` every momentum retained at reference scale `-t` lies in
 the plateau `‖q‖ ≤ 2 s_0` of the sampler, where its cutoff is `1`;
 `referenceTorus_scaleTie_exists` gives such `t` with `2^t s_0 ≤ 2`. The
 bound itself holds for every `t` (the tie is not used in the estimate).
* Quantifier order (C4): `∃ cS cT C c ∀ ε ∃ κ ∀ vInf v₁ v₂ ∃ γ₀ Bt
 ∀ D t κ₁ κr ρr L v g ∃ μ ∀ Γ χ p`. No constant depends on `L`, `Γ`,
 `χ`, `p`; `D` and `t` enter only through `s_0` and `√(2^t)` (the
 compatibility conditions on `κ₁`, `κr`, `ρr`).
* Premises: smallness of `ε`; `ReferenceUVTorusPotentialBounds` for `v` in adapted
 units at the `κ` (discharged for the source's Gaussian in
 `referenceTorus_initialMarks_irrelevant_gaussian`); `L ≥ 1`;
 `‖g‖ < γ₀`; validity of the trim sampler at scale `0`; `2 s_0 ≤ 1`; the
 parameter compatibilities `κ₁ ≤ κ/√(2^t)`, `κ₁ ≤ c√s_0/4`,
 `4κr√s_0 ≤ 2κ₁`, `κr ≤ cT`, `4·(2ρr√s_0·B·√(2^t))·ε < 1`; the
 quotient hypotheses on the side `2^t L`. All reference-bound hypotheses (`hAbs`,
 `hΔ`) are discharged inside from `referenceUV_torusUniformComparison`.
* NOT proved here: C5 (the periodized lift reproduces the quotient
 action; antisymmetry and balance of the quotient kernel); O4(iii) (the
 local part); the anisotropic adapted change of coordinates `A ≠ id`
 of a general dispersion (the Lean reference model has `A = id`).
-/

end TiltedIsing.Impl.RG
