-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkBounds
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBulkLift
import Mathlib.Tactic

/-! # Bound for the planar marks, from a planar weighted variation bound

The bound transferred to the
planar marks. The chain is that of the torus marks
(`finiteVolumeInitialMark_normAt_le`, `referenceTorus_twistedMarkKernel_rowNorm_le`)
with the quotient replaced by the plane:

* the trimming estimate at the initial scale (`JetKernel.trim_initialMomentNorm_le`),
 reused verbatim;
* the moment comparison for any `JetKernel.ofRelative` kernel
 (`referencePlanar_ofRelative_initialMomentMass_le`, the proof of
 `finiteVolumeBulkLift_initialMomentMass_le` with the coefficients left
 arbitrary);
* the comparison of the diameter weight with the planar Steiner weight
 (`referencePlanar_jetPositionWeight_le_steiner`);
* the planar weighted row (`referencePlanar_sampledValue_weighted_le`) with
 the sampler's row constant (`referenceTorus_sampler_steinerRow_le`,
 reused verbatim: it is a planar statement).

The one input that is NOT transferred is the coefficient bound: the torus
 uses the torus reference bound on the Steiner-weighted variation of the
torus coefficient measures; here the corresponding planar quantity
`∫ W_κ d|μ n ℓ|` appears on the right-hand side. The theorem below is
therefore a statement about an arbitrary pinned planar family; it becomes
 for the planar reference marks once that weighted variation is bounded
for the planar reference family.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The initial moment mass of a kernel restored from relative
coefficients is controlled by their relative mass with twice the decay
constant. -/
theorem referencePlanar_ofRelative_initialMomentMass_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (hκ : 0 < κ) (hs : 0 ≤ s) (n : ℕ) :
    (JetKernel.ofRelative p f).initialMomentMass κ s n ≤
      ENNReal.ofReal (2 + 48 / κ ^ 4) * jetRelativeMass f (2 * κ) s (n + 1) := by
  have hC : 0 ≤ 2 + 48 / κ ^ 4 := by positivity
  have H := JetKernel.ofRelative_mass_le p f (2 * κ) s (n + 1)
  refine le_trans ?_ (mul_le_mul' le_rfl H)
  unfold JetKernel.initialMomentMass
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hw := jetInitialMomentWeight_le_positionWeight κ s hκ hs z.val
  have hp : 0 ≤ s ^ jetWordOrder a := pow_nonneg hs _
  nlinarith

/-- The initial moment norm of a restored kernel, degree by degree. -/
theorem referencePlanar_ofRelative_initialMomentNorm_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ ρ s : ℝ) (hκ : 0 < κ) (hs : 0 ≤ s) :
    (JetKernel.ofRelative p f).initialMomentNorm κ ρ s ≤
      ENNReal.ofReal (2 + 48 / κ ^ 4) * ∑' n : ℕ,
        ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          ((Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ * jetRelativeMass f (2 * κ) s (n + 1)) := by
  unfold JetKernel.initialMomentNorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ * (JetKernel.ofRelative p f).initialMomentMass κ s n)
      ≤ ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 + 48 / κ ^ 4) *
          jetRelativeMass f (2 * κ) s (n + 1))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (referencePlanar_ofRelative_initialMomentMass_le p f κ s hκ hs n))
    _ = _ := by ring

/-- The diameter weight of a lattice tuple is at most the planar
Steiner weight of its sites, when `κ' √s ≤ 2 κ`. -/
theorem referencePlanar_jetPositionWeight_le_steiner {n : ℕ} (y : Fin (n + 1) → ℤ × ℤ)
    (κ κ' s : ℝ) (hκ' : 0 ≤ κ') (hs : 0 ≤ s) (hκs : κ' * Real.sqrt s ≤ 2 * κ) :
    letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
    jetPositionWeight κ' s y ≤
      referenceUV_steinerTupleWeight κ (fun i => rgIntegerDisplacement (y i)) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  let P : Fin (n + 1) → ℝ × ℝ := fun i => rgIntegerDisplacement (y i)
  let X : Finset (ℝ × ℝ) := Finset.univ.image P
  let S := referenceUV_steinerLength X
  have hX : X.Nonempty := ⟨P 0, Finset.mem_image_of_mem P (Finset.mem_univ 0)⟩
  have hS : 0 ≤ S := referenceUV_steinerLength_nonneg X hX
  have hd : (jetPositionDiameter y : ℝ) ≤ S ^ 2 := by
    have hle : jetPositionDiameter y ≤ (S ^ 2).toNNReal := Finset.sup_le fun ij _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
      have h := referenceUV_sqrt_dist_le_steinerLength
        (Finset.mem_image_of_mem P (Finset.mem_univ ij.1))
        (Finset.mem_image_of_mem P (Finset.mem_univ ij.2))
      have hZ : rgIntegerDisplacement (y ij.1 - y ij.2) = P ij.1 - P ij.2 := by
        ext <;> simp [P, rgIntegerDisplacement]
      rw [hZ, ← dist_eq_norm]
      calc dist (P ij.1) (P ij.2) = Real.sqrt (dist (P ij.1) (P ij.2)) ^ 2 :=
            (Real.sq_sqrt dist_nonneg).symm
        _ ≤ S ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal _ (by positivity))
  have hsq : Real.sqrt (s * jetPositionDiameter y) ≤ Real.sqrt s * S := by
    rw [Real.sqrt_mul hs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt (jetPositionDiameter y) ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hd
      _ = S := Real.sqrt_sq hS
  have hexp : κ' * Real.sqrt (s * jetPositionDiameter y) ≤ 2 * κ * S :=
    calc κ' * Real.sqrt (s * jetPositionDiameter y) ≤ κ' * (Real.sqrt s * S) :=
          mul_le_mul_of_nonneg_left hsq hκ'
      _ = (κ' * Real.sqrt s) * S := by ring
      _ ≤ 2 * κ * S := mul_le_mul_of_nonneg_right hκs hS
  unfold jetPositionWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  have hdiam : 1 ≤ (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 := by
    have := Metric.diam_nonneg (s := (X : Set (ℝ × ℝ)))
    nlinarith
  calc Real.exp (κ' * Real.sqrt (s * jetPositionDiameter y)) ≤ Real.exp (2 * κ * S) :=
        Real.exp_le_exp.mpr hexp
    _ ≤ (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 * Real.exp (2 * κ * S) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hdiam

/-- The relative mass of the planar mark coefficients at degree `n + 2` is
at most `(n + 2)!` times the Steiner-weighted sampled rows of the measures
of the derivative-free words. -/
theorem referencePlanar_markRelative_mass_le (κ κ' s : ℝ) (hκ' : 0 ≤ κ') (hs : 0 ≤ s)
    (hκs : κ' * Real.sqrt s ≤ 2 * κ) (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) (n : ℕ) :
    letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
    jetRelativeMass (referencePlanar_markRelative p k μ) κ' s (n + 1) ≤
      (Nat.factorial (n + 2) : ℝ≥0∞) * ∑ ℓ : Fin (n + 2) → Fin 4,
        ∑' y : RGAnchoredPositionTuple (n + 1),
          ENNReal.ofReal (referenceUV_steinerTupleWeight κ
            (fun i => rgIntegerDisplacement (y.val i))) *
          ‖referencePlanar_sampledValue k (μ (n + 1) ℓ) y.val‖ₑ := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  let f := referencePlanar_markRelative p k μ
  let F : (Fin (n + 2) → JetLeg) → ℝ≥0∞ := fun a => ∑' z : RGAnchoredPositionTuple (n + 1),
    ‖f (n + 1) a z‖ₑ * ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ' s z.val)
  let g := fun ℓ : Fin (n + 2) → Fin 4 => fun i => ((ℓ i, JetMultiIndex.zero) : JetLeg)
  have hg : Function.Injective g := fun _ _ h => funext fun i => congrArg Prod.fst (congrFun h i)
  have hsupp : Function.support F ⊆ Set.range g := by
    intro a ha
    by_contra hna
    apply ha
    have hz : ¬ ∀ i, (a i).2 = JetMultiIndex.zero := by
      intro hall
      exact hna ⟨fun i => (a i).1, funext fun i => Prod.ext rfl (hall i).symm⟩
    have hf (z : RGAnchoredPositionTuple (n + 1)) : f (n + 1) a z = 0 := by
      change referencePlanar_markRelative p k μ (n + 1) a z = 0
      unfold referencePlanar_markRelative
      exact ite_eq_right_of_eq_false _ _ (eq_false hz)
    simp only [F, hf, enorm_zero, zero_mul, tsum_zero]
  change (∑' a, F a) ≤ _
  rw [← hg.tsum_eq hsupp, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  change (∑' z : RGAnchoredPositionTuple (n + 1), ‖f (n + 1) (g ℓ) z‖ₑ *
    ENNReal.ofReal (s ^ jetWordOrder (g ℓ) * jetPositionWeight κ' s z.val)) ≤ _
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have hord : jetWordOrder (g ℓ) = 0 := Finset.sum_eq_zero fun i _ => rfl
  have hfz : f (n + 1) (g ℓ) z = ((n + 1 + 1).factorial : ℂ) *
      referencePlanar_sampledValue k (μ (n + 1) ℓ) z.val *
        ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (ℓ i)) (z.val i) := by
    change referencePlanar_markRelative p k μ (n + 1) (g ℓ) z = _
    unfold referencePlanar_markRelative
    exact ite_eq_left_of_eq_true _ _ (eq_true fun i => rfl)
  have hphase : ‖∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (ℓ i))
      (z.val i)‖ₑ = 1 := by
    rw [← ofReal_norm, norm_prod]
    simp
  have hn : ‖((n + 1 + 1).factorial : ℂ)‖ₑ = ((n + 2).factorial : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  rw [hfz, hord, pow_zero, one_mul, enorm_mul, enorm_mul, hphase, mul_one, hn, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [mul_comm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (referencePlanar_jetPositionWeight_le_steiner z.val κ κ' s hκ' hs hκs)) le_rfl

variable [JetSamplingKernel]

/-- **Bound for the planar marks, from a planar weighted variation bound.**
There are constants `cS ≥ 1`, `c > 0` (the trimming estimate at the initial scale) and
`C, c₀ > 0` (the sampler's row constant) such that, for every shell
datum valid at scale `0` with `2 s₀ ≤ 1`, every Steiner decay `κ` with
`0 ≤ κ ≤ c₀ √s₀ / 4`, every norm parameter `0 < κr ≤ c`, `ρr ≥ 0`
with `2 κr √s₀ ≤ 2 κ`, every Fermi datum `p` and every pinned planar
family `μ` of finite variation, the planar initial mark is irrelevant and
its norm at scale `s₀` is at most
`3 cS (2 + 48/κr⁴) Σₙ (2ρr)^{n+2} s₀^{(n+2)/2-2} Σ_ℓ B^{n+2} ∫ W_κ d|μ (n+1) ℓ|`,
with `B` the sampler's row constant. -/
theorem referencePlanar_initialMark_normAt_le_of_variation :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p : Fin 2 → ℝ × ℝ)
      (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ),
      (∀ n ℓ, IsFiniteMeasure (μ n ℓ).variation) →
      (∀ n ℓ, ∀ᵐ u ∂(μ n ℓ).variation, u 0 = 0) →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2) ^ 4) * C)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      (referencePlanar_initialMark D p k μ).IsIrrelevant ∧
      (referencePlanar_initialMark D p k μ).normAt κr ρr s ≤
        ENNReal.ofReal (3 * cS) * (ENNReal.ofReal (2 + 48 / κr ^ 4) *
          ∑' n : ℕ, ENNReal.ofReal ((2 * ρr) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
            ∑ ℓ : Fin (n + 2) → Fin 4, B ^ (n + 2) *
              ∫⁻ u, ENNReal.ofReal (letI : DecidableEq (ℝ × ℝ) := Classical.decEq _;
                referenceUV_steinerTupleWeight κ u) ∂(μ (n + 1) ℓ).variation) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  obtain ⟨cS, c, hcS, hc, htrim⟩ := JetKernel.trim_initialMomentNorm_le
  obtain ⟨C, c₀, hC, hc₀, hrow⟩ := referenceTorus_sampler_steinerRow_le
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p μ hfin hpin s B k
  refine ⟨referencePlanar_initialMark_isIrrelevant D p k μ, ?_⟩
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hk : Measurable k := (jetSampling_continuous D 0).measurable
  have hr := hrow D 0 hd κ hκ hκc
  let f := referencePlanar_markRelative p k μ
  have hT := htrim κr hκr.le hκrc D 0 hD ρr p (referencePlanar_sampledKernel p k μ)
  have hM := referencePlanar_ofRelative_initialMomentNorm_le p f κr ρr s hκr hs.le
  refine hT.trans (mul_le_mul' le_rfl (hM.trans (mul_le_mul' le_rfl ?_)))
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hR := referencePlanar_markRelative_mass_le κ (2 * κr) s (by positivity) hs.le hκs p k μ n
  have hrows (ℓ : Fin (n + 2) → Fin 4) := by
    haveI := hfin (n + 1) ℓ
    exact referencePlanar_sampledValue_weighted_le κ hκ k hk B hr (n + 1) (μ (n + 1) ℓ)
      (hpin (n + 1) ℓ)
  have hW := finiteVolume_degreeWeight_factorial_le ρr s hρr hs n
  have hfac0 : ((Nat.factorial (n + 2) : ℝ≥0∞)) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hfact : ((Nat.factorial (n + 2) : ℝ≥0∞)) ≠ ⊤ := by simp
  calc ENNReal.ofReal (ρr ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ * jetRelativeMass f (2 * κr) s (n + 1))
      = (ENNReal.ofReal (ρr ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          (Nat.factorial (n + 1) : ℝ≥0∞)⁻¹) * jetRelativeMass f (2 * κr) s (n + 1) := by ring
    _ ≤ (ENNReal.ofReal ((2 * ρr) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹) *
        ((Nat.factorial (n + 2) : ℝ≥0∞) * ∑ ℓ : Fin (n + 2) → Fin 4,
          B ^ (n + 1 + 1) * ∫⁻ u, ENNReal.ofReal (referenceUV_steinerTupleWeight κ u)
            ∂(μ (n + 1) ℓ).variation) :=
        mul_le_mul' hW (hR.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun ℓ _ => hrows ℓ)))
    _ = _ := by
      rw [mul_assoc, ← mul_assoc (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹,
        ENNReal.inv_mul_cancel hfac0 hfact, one_mul]

/-- **Wiring to the bulk consumer.** The planar mark, as a one-element
initial family, meets the hypotheses `hK₀` (irrelevance) and `hinit` (the
initial norm sum) of `jetKernelTreeInitialMarkedFamily_sum_normAt_le_tangent`
as soon as its norm at scale `s₀` is at most `3 cS δ`. On the torus
the same mark enters through `referencePlanar_periodize` (C5 file). -/
theorem referencePlanar_initialMark_consumerInputs (D : InfraredShellData)
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (κ ρ cS δ : ℝ)
    (hb : (referencePlanar_initialMark D p k μ).normAt κ ρ (infraredScale D 0) ≤
      ENNReal.ofReal (3 * cS * δ)) :
    let K₀ : Unit → JetKernel p := fun _ => referencePlanar_initialMark D p k μ
    (∀ i, (K₀ i).IsIrrelevant) ∧
      (∑' i, (K₀ i).normAt κ ρ (infraredScale D 0)) ≤ ENNReal.ofReal (3 * cS * δ) := by
  intro K₀
  refine ⟨fun _ => referencePlanar_initialMark_isIrrelevant D p k μ, ?_⟩
  rw [tsum_eq_single () (fun b hb => absurd (Subsingleton.elim b ()) hb)]
  exact hb

/-! ## Statement

* Source: (§5.7.3 [`sec:height-gaussianity`]); the bound mirrors
 `referenceTorus_initialMarks_irrelevant_uniform_lattice` without the
 coefficient input.
* Lean: `referencePlanar_initialMark_normAt_le_of_variation` (conditional in
 the sense of `_of_`: the planar weighted variation is an explicit
 right-hand side, not a hypothesis on a source statement); helpers
 `referencePlanar_ofRelative_initialMomentMass_le`,
 `referencePlanar_ofRelative_initialMomentNorm_le`,
 `referencePlanar_jetPositionWeight_le_steiner`,
 `referencePlanar_markRelative_mass_le`.
* Quantifier order: `∃ cS c C c₀ ∀ D κ κr ρr p μ`; the constants are those
 of the trimming estimate and of the sampler, fixed before the datum, the degree, the
 Fermi datum and the family.
* Premises: validity of `D` at scale `0` and `2 s₀ ≤ 1` (the trimming estimate and the
 sampler); the ranges of `κ, κr, ρr`; finiteness and root pinning of the
 measures. No smallness and no property of the reference model.
* What is NOT proved here: a bound on `∫ W_κ d|μ n ℓ|` for the planar
 reference family (the planar analogue of the torus reference bound).
-/

end TiltedIsing.Impl.RG
