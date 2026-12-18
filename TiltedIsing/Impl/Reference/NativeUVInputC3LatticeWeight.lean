-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTwistedMarkRow
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import TiltedIsing.Impl.Reference.GMT20UVGaussianTransfer
import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusFourier
import Mathlib.Tactic

/-! # The compact C.3 norm pays the legwise lattice sampling cost -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Each spanning tree on the observed positions is an admissible
Steiner tree. -/
theorem referenceUV_steinerLength_le_nativeUVTreeLength
    {X : Type*} [PseudoMetricSpace X] (S : Finset X) (hS : S.Nonempty) :
    referenceUV_steinerLength S ≤ nativeUVTreeLength S := by
  classical
  letI : Nonempty {x // x ∈ S} := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  obtain ⟨T,_,hT⟩ := (SimpleGraph.connected_top (V := {x // x ∈ S})).exists_isTree_le
  unfold nativeUVTreeLength
  have hn : {a : ℝ | ∃ G : SimpleGraph {x // x ∈ S},
    G.IsTree ∧ a = referenceUV_steinerTreeCost S G}.Nonempty := ⟨_,T,hT,rfl⟩
  apply le_csInf hn
  rintro _ ⟨G,hG,rfl⟩
  exact csInf_le (steinerCosts_bddBelow S) ⟨S,Finset.Subset.refl S,G,hG,rfl⟩

private theorem steinerTupleWeight_le_nativeUVWeight
    {I X : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → X) :
    ENNReal.ofReal (by classical exact referenceUV_steinerTupleWeight κ x) ≤
      nativeUVWeight (2*κ) x := by
  classical
  unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight nativeUVWeight
  apply ENNReal.ofReal_le_ofReal
  let S := Finset.univ.image x
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  change (1 + Metric.diam (S : Set X))^2 *
      Real.exp (2*κ*referenceUV_steinerLength S) ≤
    (1 + Metric.diam (S : Set X))^2 *
      Real.exp (2*κ*nativeUVTreeLength S)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left
      (referenceUV_steinerLength_le_nativeUVTreeLength S hS)
      (by positivity))) (by positivity)

/-- A Steiner row at exponent `κ` is paid by the compact C.3 weight
at exponent `2 * κ`. Both norms keep the two diameter moments. -/
theorem referenceUV_torusSteinerWeight_le_nativeUVWeight
    {I : Type*} [Fintype I] [Nonempty I] (L : ℝ) [Fact (0 < L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ x ≤
      nativeUVWeight (2*κ) (referenceUV_toSquareTorus L ∘ x) := by
  unfold referenceUV_torusSteinerWeight
  have h := steinerTupleWeight_le_nativeUVWeight κ hκ (referenceUV_toSquareTorus L ∘ x)
  have hdec : Classical.decEq (ReferenceUVSquareTorus L) =
      (inferInstance : DecidableEq (ReferenceUVSquareTorus L)) := Subsingleton.elim _ _
  change ENNReal.ofReal (@referenceUV_steinerTupleWeight _ _ _ _
    (Classical.decEq (ReferenceUVSquareTorus L)) κ (referenceUV_toSquareTorus L ∘ x)) ≤ _ at h
  rwa [hdec] at h

/-- For a pinned coefficient measure the actual sampling row
with unit-modulus leg twists is bounded by the compact C.3 norm. -/
theorem nativeUVC3_twistedLatticeRow_weighted_le :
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
        B ^ (n + 1) * ∫⁻ z, nativeUVWeight (2*κ) (referenceUV_toSquareTorus L ∘ z) ∂μ.variation := by
  obtain ⟨C,c,hC,hc,H⟩ := referenceTorus_twistedMarkRow_sampler_weighted_le
  refine ⟨C,c,hC,hc,?_⟩
  intro D h hs κ hκ hcκ B L _ Γ _ hΓ hper hvol n τ hτ μ _ hpin
  exact (H D h hs κ hκ hcκ L Γ hΓ hper hvol n τ hτ μ hpin).trans
    (mul_le_mul' le_rfl (lintegral_mono (referenceUV_torusSteinerWeight_le_nativeUVWeight L κ hκ)))

private theorem twistedRow_integrable
    (D : InfraredShellData) (h : ℕ) (hd : 2 * infraredScale D h ≤ 1)
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (τ : Fin (n+1) → Γ → ℂ) (hτ : ∀ i b, ‖τ i b‖ = 1)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (a : Fin n → (ℤ × ℤ) ⧸ Γ) (c : ℂ) :
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
    (((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ
        (ContinuousLinearMap.mul ℝ ℂ)).Integrable fun z =>
      (referenceUV_torusTwistedSamplingRow Γ (τ 0) k (referenceUV_squareCellLift L z.1) 0 *
        ∏ i : Fin n, referenceUV_torusTwistedSamplingRow Γ (τ i.succ) k
          (referenceUV_squareCellLift L z.1 + z.2 i.succ) (a i)) * c := by
  intro k
  obtain ⟨C,hC,hrow⟩ := referenceTorus_sampler_absRow_le
  let ν := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)
  have hν : ν.variation = volume := by
    rw [Measure.variation_withDensityᵥ (integrable_const 1)]
    simp
  have : IsFiniteMeasure ν.variation := hν ▸ inferInstance
  let R (i : Fin (n+1)) := referenceUV_torusTwistedSamplingRow Γ (τ i) k
  have hR i (p : (ℤ × ℤ) ⧸ Γ) : Measurable fun x => R i x p :=
    referenceTorus_twistedRow_measurable Γ (τ i) (hτ i) k (jetSampling_continuous D h).measurable
      (referenceTorus_sampler_summable D h) p
  have hRb i (x : ℝ × ℝ) (p : (ℤ × ℤ) ⧸ Γ) : ‖R i x p‖ ≤ C :=
    referenceTorus_twistedRow_norm_le Γ (τ i) (hτ i) k x p C hC.le (hrow D h hd x)
  have hℓ := referenceUV_squareCellLift_measurable L
  have hpos (i : Fin n) : Measurable fun z : ReferenceUVSquareTorus L ×
      (Fin (n+1) → ℝ × ℝ) => referenceUV_squareCellLift L z.1 + z.2 i.succ :=
    (hℓ.comp measurable_fst).add ((measurable_pi_apply i.succ).comp measurable_snd)
  have hmeas : Measurable fun z : ReferenceUVSquareTorus L × (Fin (n+1) → ℝ × ℝ) =>
      (R 0 (referenceUV_squareCellLift L z.1) 0 *
        ∏ i : Fin n, R i.succ (referenceUV_squareCellLift L z.1 + z.2 i.succ) (a i)) * c :=
    (((hR 0 0).comp (hℓ.comp measurable_fst)).mul
      (Finset.measurable_prod _ fun i _ => (hR i.succ (a i)).comp (hpos i))).mul measurable_const
  apply Integrable.prod_vectorMeasure
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * C^n * ‖c‖)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_mul, norm_prod]
  gcongr
  · exact hRb _ _ _
  · calc
      _ ≤ ∏ _i : Fin n, C :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hRb i.succ _ _)
      _ = C^n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The separately twisted lattice row reproduces all non-root
plane waves on their plateaux. The formula tests the full measure,
so it also holds for contact terms. Periodic sources have the
trivial period character in the corresponding labelled slots. -/
theorem nativeUVC3_twistedLatticeRow_planeWave
    (D : InfraredShellData) (h : ℕ) (hd : 2 * infraredScale D h ≤ 1)
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {n : ℕ} (τ : Fin (n+1) → Γ → ℂ) (hτ : ∀ i b, ‖τ i b‖ = 1)
    (q : Fin n → ℝ × ℝ) (hπ : ∀ i, ‖q i‖ ≤ Real.pi)
    (hq : ∀ i, ‖q i‖ ≤ 2*infraredScale D h)
    (hτq : ∀ i b, τ i.succ b = referenceUV_samplingCharacter (q i) b.val)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
    (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, referenceTorus_twistedMarkRow L Γ τ k μ a *
        ∏ i, referenceUV_samplingCharacter (q i) (infraredTorusImageEquiv Γ (a i, 0))) =
      ∫ᵛ z, referenceUV_torusTwistedSamplingRow Γ (τ 0) k (referenceUV_squareCellLift L z.1) 0 *
        ∏ i : Fin n, Complex.exp (Complex.I * (momentumPairing (q i)
          (referenceUV_squareCellLift L z.1 + z.2 i.succ) : ℂ))
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ
          (ContinuousLinearMap.mul ℝ ℂ)] := by
  intro k
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ν := ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ B
  let R (i : Fin (n+1)) := referenceUV_torusTwistedSamplingRow Γ (τ i) k
  let ℓ := referenceUV_squareCellLift L
  let χ (i : Fin n) (p : (ℤ × ℤ) ⧸ Γ) :=
    referenceUV_samplingCharacter (q i) (infraredTorusImageEquiv Γ (p, 0))
  let F (a : Fin n → (ℤ × ℤ) ⧸ Γ) (z : ReferenceUVSquareTorus L × (Fin (n+1) → ℝ × ℝ)) :=
    (R 0 (ℓ z.1) 0 * ∏ i : Fin n, R i.succ (ℓ z.1 + z.2 i.succ) (a i)) * ∏ i, χ i (a i)
  have hint (a : Fin n → (ℤ × ℤ) ⧸ Γ) : ν.Integrable (F a) :=
    twistedRow_integrable D h hd L Γ τ hτ μ a _
  have hrow (a : Fin n → (ℤ × ℤ) ⧸ Γ) :
      referenceTorus_twistedMarkRow L Γ τ k μ a * ∏ i, χ i (a i) = ∫ᵛ z, F a z ∂[B; ν] := by
    rw [mul_comm]
    unfold referenceTorus_twistedMarkRow
    rw [← referenceTorus_vectorIntegral_const_mul]
    exact congrArg (fun f => ∫ᵛ z, f z ∂[B; ν]) (funext fun z => mul_comm _ _)
  have hleg (i : Fin n) (x : ℝ × ℝ) :
      (∑ p, R i.succ x p * χ i p) = Complex.exp (Complex.I * (momentumPairing (q i) x : ℂ)) := by
    have h := referenceUV_torusSampling_planeWave Γ D h x (q i) (hπ i) (hq i)
    simp only at h
    rw [← funext (hτq i)] at h
    exact h
  calc
    _ = ∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, ∫ᵛ z, F a z ∂[B; ν] :=
      Finset.sum_congr rfl fun a _ => hrow a
    _ = ∫ᵛ z, ∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, F a z ∂[B; ν] :=
      (VectorMeasure.integral_finsetSum _ fun a _ => hint a).symm
    _ = _ := by
      congr 1
      funext z
      have hz : (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, F a z) =
          R 0 (ℓ z.1) 0 * ∏ i : Fin n, ∑ p, R i.succ (ℓ z.1 + z.2 i.succ) p * χ i p := by
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [F, Finset.prod_mul_distrib, mul_assoc]
      rw [hz]
      simp only [hleg]
      rfl

/-- Multiplying the length unit by `w` sends the original unit-width
Gaussian to width `w`. Each periodic interaction label has exactly
the same Fourier weight on the rescaled torus. -/
theorem nativeUVC3_widthGaussian_transfer_dilate (L w : ℝ) (hL : 0 < L) (hw : 0 < w)
    (p : ℤ × ℤ) :
    gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) (w*L) p =
      gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian 1 zero_lt_one) L p := by
  letI period : Fact (0 < w*L) := ⟨mul_pos hw hL⟩
  letI periodUnit : Fact (0 < 1*L) := ⟨mul_pos one_pos hL⟩
  have hwF := (gmt20NativeUVWidthGaussian_transfer_eq_torus nativeUVC3Parameters w L hw hL p).trans
    (referencePlanar_widthTorusPotential_fourier L w hL hw p)
  have h₁F := (gmt20NativeUVWidthGaussian_transfer_eq_torus nativeUVC3Parameters 1 L one_pos hL p).trans
    (referencePlanar_widthTorusPotential_fourier L 1 hL one_pos p)
  exact hwF.trans (by simpa only [one_mul] using h₁F.symm)

end TiltedIsing.Impl.Reference
