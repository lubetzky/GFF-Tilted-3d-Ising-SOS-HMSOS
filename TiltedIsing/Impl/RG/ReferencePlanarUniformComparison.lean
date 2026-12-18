-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
import TiltedIsing.Impl.RG.ReferenceUVTorusLatticeCoefficient
import Mathlib.Tactic

/-! # The planar reference bounds: the uniform bounds pass to the planar reference family

By Fatou's lemma the planar coefficients satisfy the bounds
of items 1, 3, 4 with the same constants. This file proves the two bounds that the
ultraviolet limit and the marks consume, for the planar reference family
`referencePlanar_coefficient` (planar Gaussian potential, planar band of `n` shells above
`h`), with the constants of the torus statement `referenceUV_torusUniformComparison`:

* item 1 (the irrelevant and the full joint norm at every scale `h ≥ 0`);
* item 4 (the normalized cutoff difference `≤ 2 (K + d) (3/4)^n`).

The route is the source's: at fixed order, word and cutoff the torus coefficients at the
sides `L_k = k + 1` converge to the planar coefficient in total variation
(`referencePlanar_coefficient_tendsto`), the planar Steiner weight is dominated by the
torus one on balls (`referencePlanar_steinerWeight_eventually_le`), hence each weighted
variation is at most the `liminf` of the torus ones
(`referencePlanar_coefficient_steinerWeight_le_liminf`); Fatou's lemma for series
(`referencePlanar_tsum_liminf_le`) then passes the summed torus bounds, valid for every
`L ≥ 1`, to the plane. The torus bounds are applied to the periodized Gaussian
(`referenceUV_gaussianTorusPotential_bounds`).
-/

public section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-! ### Fatou's lemma in the forms used here -/

/-- **Weighted bounds pass to total-variation limits, `liminf` form.** Under the
hypotheses of `referencePlanar_lintegral_variation_le_of_tendsto`, the weighted variation
of the limit is at most the `liminf` of the weighted variations. -/
theorem referencePlanar_lintegral_variation_le_liminf {Y : Type*} [MeasurableSpace Y]
    (μ : ℕ → VectorMeasure Y ℂ) (ν : VectorMeasure Y ℂ)
    (hconv : Tendsto (fun k => (ν - μ k).variation univ) atTop (𝓝 0))
    (W : Y → ℝ≥0∞) (hW : Measurable W) (Wk : ℕ → Y → ℝ≥0∞)
    (E : ℕ → Set Y) (hE : ∀ R, MeasurableSet (E R)) (hmono : Monotone E)
    (hcover : ⋃ R, E R = univ)
    (hbdd : ∀ R, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ y ∈ E R, W y ≤ K)
    (hcmp : ∀ R, ∀ᶠ k in atTop, ∀ y ∈ E R, W y ≤ Wk k y) :
    ∫⁻ y, W y ∂ν.variation ≤ liminf (fun k => ∫⁻ y, Wk k y ∂(μ k).variation) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨φ, hφ, hφb⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hb)
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  exact referencePlanar_lintegral_variation_le_of_tendsto (fun k => μ (φ k)) ν
    (hconv.comp hφt) W hW (fun k => Wk (φ k)) E hE hmono hcover hbdd
    (fun R => hφt.eventually (hcmp R)) b (Eventually.of_forall fun k => (hφb k).le)

/-- **Fatou's lemma for series** in `ℝ≥0∞` (counting measure). -/
theorem referencePlanar_tsum_liminf_le {ι : Type*} (u : ℕ → ι → ℝ≥0∞) :
    ∑' i, liminf (fun k => u k i) atTop ≤ liminf (fun k => ∑' i, u k i) atTop := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  simpa only [lintegral_count] using
    lintegral_liminf_le (μ := Measure.count) (f := u) (u := atTop) fun _ => measurable_from_top

theorem referencePlanar_fintypeSum_liminf_le {ι : Type*} [Fintype ι] (u : ℕ → ι → ℝ≥0∞) :
    ∑ i, liminf (fun k => u k i) atTop ≤ liminf (fun k => ∑ i, u k i) atTop := by
  simpa only [tsum_fintype] using referencePlanar_tsum_liminf_le u

/-- The joint mass is lower semicontinuous under pointwise `liminf`. -/
theorem referencePlanar_uvJointMass_le_liminf (γ ζ : ℝ≥0∞) (hγ : γ ≠ ⊤) (hζ : ζ ≠ ⊤)
    (m : ℕ → ℕ → ℕ → ℝ≥0∞) (mk : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞)
    (hm : ∀ r q f, m r q f ≤ liminf (fun k => mk k r q f) atTop) :
    referenceUV_uvJointMass γ ζ m ≤
      liminf (fun k => referenceUV_uvJointMass γ ζ (mk k)) atTop := by
  unfold referenceUV_uvJointMass
  calc ∑' r, ∑' q, ∑' f, γ ^ r * ζ ^ q * m r q f
      ≤ ∑' r, ∑' q, ∑' f, liminf (fun k => γ ^ r * ζ ^ q * mk k r q f) atTop :=
        ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun f => by
          rw [ENNReal.liminf_const_mul_of_ne_top
            (ENNReal.mul_ne_top (ENNReal.pow_ne_top hγ) (ENNReal.pow_ne_top hζ))]
          exact mul_le_mul' le_rfl (hm r q f)
    _ ≤ ∑' r, ∑' q, liminf (fun k => ∑' f, γ ^ r * ζ ^ q * mk k r q f) atTop :=
        ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
          referencePlanar_tsum_liminf_le _
    _ ≤ ∑' r, liminf (fun k => ∑' q, ∑' f, γ ^ r * ζ ^ q * mk k r q f) atTop :=
        ENNReal.tsum_le_tsum fun r => referencePlanar_tsum_liminf_le _
    _ ≤ _ := referencePlanar_tsum_liminf_le _

theorem referencePlanar_uvIrrelevantJointMass_le_liminf (γ ζ : ℝ≥0∞) (hγ : γ ≠ ⊤)
    (hζ : ζ ≠ ⊤) (m : ℕ → ℕ → ℕ → ℝ≥0∞) (mk : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞)
    (hm : ∀ r q f, m r q f ≤ liminf (fun k => mk k r q f) atTop) :
    referenceUV_uvIrrelevantJointMass γ ζ m ≤
      liminf (fun k => referenceUV_uvIrrelevantJointMass γ ζ (mk k)) atTop :=
  referencePlanar_uvJointMass_le_liminf γ ζ hγ hζ _
    (fun k r q f => if referenceUV_uvIrrelevantPair q f then mk k r q f else 0)
    (fun r q f => by
      by_cases hp : referenceUV_uvIrrelevantPair q f
      · simp only [hp, ↓reduceIte]; exact hm r q f
      · simp only [hp, ↓reduceIte]; exact zero_le)

/-! ### One coefficient: the planar weighted variation is at most the `liminf` -/

private theorem boxes_measurableSet {ι : Type*} [Fintype ι] (R : ℕ) :
    MeasurableSet (Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℝ × ℝ) R) :=
  MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

private theorem boxes_mono {ι : Type*} :
    Monotone (fun R : ℕ => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℝ × ℝ) R) :=
  fun _ _ hRR' => Set.pi_mono fun _ _ =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hRR')

private theorem boxes_cover {ι : Type*} [Fintype ι] :
    ⋃ R : ℕ, (Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℝ × ℝ) R) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, ‖y i‖)
  refine ⟨R, fun i _ => mem_closedBall_zero_iff.mpr ?_⟩
  exact (Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ i)).trans hR

/-- **Statement (one coefficient, B(5) by Fatou).**
* Argument: by Fatou's lemma the planar coefficients satisfy the bounds.
* Lean: at cutoff data `0 ≤ h`, `h + n ≤ M`, the Steiner-weighted variation of the planar
 coefficient is at most the `liminf` over the sides `L_k = k + 1` of the Steiner-weighted
 variations of the torus coefficients at the periodized Gaussian.
* Premises: `0 ≤ κ`; `r + q ≥ 1` (the order-zero case is
 `referencePlanar_coefficient_zeroOrder`). -/
theorem referencePlanar_coefficient_steinerWeight_le_liminf {r q f : ℕ}
    [Nonempty (Fin (r+q))] (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∫⁻ y, referencePlanar_steinerWeight κ y
        ∂(referencePlanar_coefficient (r := r) χ α h n j).variation ≤
      liminf (fun k => ∫⁻ y, referencePlanar_torusSteinerWeight k κ y
        ∂(referenceUV_torusCoefficient (r := r) (referencePlanar_side k)
          (referencePlanar_side_pos k)
          (referenceUV_gaussianTorusPotential (referencePlanar_side k)) χ α M h n j).variation)
        atTop := by
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referencePlanar_lintegral_variation_le_liminf _ _
    (referencePlanar_coefficient_tendsto M h n hh hM χ α j) _
    (referencePlanar_steinerWeight_measurable κ) _ _ boxes_measurableSet boxes_mono boxes_cover
    (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hκ)

/-- Total-variation convergence of the cutoff differences. -/
theorem referencePlanar_coefficient_sub_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (M : ℕ) (h : ℤ) (n n' : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (hM' : h + (n' : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    Tendsto (fun k => ((referencePlanar_coefficient (r := r) χ α h n j -
        referencePlanar_coefficient (r := r) χ α h n' j) -
      (referenceUV_torusCoefficient (r := r) (referencePlanar_side k)
          (referencePlanar_side_pos k)
          (referenceUV_gaussianTorusPotential (referencePlanar_side k)) χ α M h n j -
        referenceUV_torusCoefficient (r := r) (referencePlanar_side k)
          (referencePlanar_side_pos k)
          (referenceUV_gaussianTorusPotential (referencePlanar_side k)) χ α M h n' j)).variation
        univ) atTop (𝓝 0) := by
  have h1 := referencePlanar_coefficient_tendsto (r := r) M h n hh hM χ α j
  have h2 := referencePlanar_coefficient_tendsto (r := r) M h n' hh hM' χ α j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ => zero_le) (fun k => ?_)
  rw [sub_sub_sub_comm]
  exact (VectorMeasure.variation_sub_le) univ

/-- The same `liminf` bound for the difference of two cutoffs, formed before variation. -/
theorem referencePlanar_coefficient_sub_steinerWeight_le_liminf {r q f : ℕ}
    [Nonempty (Fin (r+q))] (M : ℕ) (h : ℤ) (n n' : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (hM' : h + (n' : ℤ) ≤ M) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∫⁻ y, referencePlanar_steinerWeight κ y
        ∂(referencePlanar_coefficient (r := r) χ α h n j -
          referencePlanar_coefficient (r := r) χ α h n' j).variation ≤
      liminf (fun k => ∫⁻ y, referencePlanar_torusSteinerWeight k κ y
        ∂(referenceUV_torusCoefficient (r := r) (referencePlanar_side k)
            (referencePlanar_side_pos k)
            (referenceUV_gaussianTorusPotential (referencePlanar_side k)) χ α M h n j -
          referenceUV_torusCoefficient (r := r) (referencePlanar_side k)
            (referencePlanar_side_pos k)
            (referenceUV_gaussianTorusPotential (referencePlanar_side k)) χ α M h n' j).variation)
        atTop := by
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referencePlanar_lintegral_variation_le_liminf _ _
    (referencePlanar_coefficient_sub_tendsto (r := r) M h n n' hh hM hM' χ α j) _
    (referencePlanar_steinerWeight_measurable κ) _ _ boxes_measurableSet boxes_mono boxes_cover
    (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hκ)

/-- With no coupling vertex and no source there is no planar coefficient with a fermion
leg (the planar copy of `referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources`). -/
theorem referencePlanar_coefficient_zeroOrder {f : ℕ} (χ : Fin 0 → Bool)
    (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin 0) :
    referencePlanar_coefficient (r := 0) χ α h n j = 0 := by
  have hf : 0 < f := by
    rcases j with i | i
    · exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact Fin.elim0 i
  have : IsEmpty {s // s ∈ referenceUV_bareSelections 0 0 f} := by
    have he := referenceUV_bareSelections_eq_empty (r := 0) (q := 0) (f := f) (by omega)
    exact ⟨fun s => Finset.notMem_empty s.1 (he ▸ s.2)⟩
  simp [referencePlanar_coefficient, referenceUV_symmetrizeCoefficient,
    referencePlanar_orderedCoefficient]

/-! ### The planar input masses -/

/-- The planar copy of `referenceUV_torusSteinerInputMass`: the Steiner-weighted variations
of the planar coefficients at positive even fermion degree, anchored at the first fermion
slot, with the fermion fugacity `A`. -/
@[expose] noncomputable def referencePlanar_steinerInputMass (h : ℤ) (n : ℕ) (δ A : ℝ)
    (r q f : ℕ) : ℝ≥0∞ := by
  classical
  exact if hf : 2 ≤ f ∧ Even f then
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    ENNReal.ofReal (A ^ f) *
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight δ x
          ∂(referencePlanar_coefficient (r := r) χ β h n j).variation
  else 0

/-- The planar copy of `referenceUV_torusSteinerInputDifferenceMass`. -/
@[expose] noncomputable def referencePlanar_steinerInputDifferenceMass (h : ℤ) (n n' : ℕ)
    (δ A : ℝ) (r q f : ℕ) : ℝ≥0∞ := by
  classical
  exact if hf : 2 ≤ f ∧ Even f then
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    ENNReal.ofReal (A ^ f) *
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight δ x
          ∂(referencePlanar_coefficient (r := r) χ β h n j -
            referencePlanar_coefficient (r := r) χ β h n' j).variation
  else 0

/-- The planar copy of `referenceUV_torusNormalizedCutoffDifference`. -/
@[expose] noncomputable def referencePlanar_normalizedCutoffDifference (h : ℤ) (n p : ℕ)
    (κ ε ρ : ℝ) (γ : ℝ≥0∞) : ℝ≥0∞ :=
  referenceUV_uvNormScale h * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
    (referencePlanar_steinerInputDifferenceMass h n p κ (referenceUV_fermionFugacity ε h))

/-- The torus input mass at side `L_k = k + 1` with the periodized Gaussian. -/
@[expose] noncomputable def referencePlanar_torusInputMass (k M : ℕ) (h : ℤ) (n : ℕ)
    (δ A : ℝ) (r q f : ℕ) : ℝ≥0∞ :=
  haveI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
  referenceUV_torusSteinerInputMass (referencePlanar_side k) (referencePlanar_side_pos k)
    (referenceUV_gaussianTorusPotential (referencePlanar_side k)) M h n δ A r q f

/-- The torus input difference mass at side `L_k = k + 1` with the periodized Gaussian. -/
@[expose] noncomputable def referencePlanar_torusInputDifferenceMass (k M : ℕ) (h : ℤ)
    (n n' : ℕ) (δ A : ℝ) (r q f : ℕ) : ℝ≥0∞ :=
  haveI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
  referenceUV_torusSteinerInputDifferenceMass (referencePlanar_side k)
    (referencePlanar_side_pos k) (referenceUV_gaussianTorusPotential (referencePlanar_side k))
    M h n n' δ A r q f

theorem referencePlanar_steinerInputMass_le_liminf (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h)
    (hM : h + (n : ℤ) ≤ M) (δ A : ℝ) (hδ : 0 ≤ δ) (r q f : ℕ) :
    referencePlanar_steinerInputMass h n δ A r q f ≤
      liminf (fun k => referencePlanar_torusInputMass k M h n δ A r q f) atTop := by
  unfold referencePlanar_steinerInputMass referencePlanar_torusInputMass
    referenceUV_torusSteinerInputMass
  by_cases hf : 2 ≤ f ∧ Even f
  · simp only [hf, and_self, ↓reduceDIte]
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun χ _ => le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun β _ => ?_
    rcases Nat.eq_zero_or_pos (r + q) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ q = 0 := by omega
      rw [referencePlanar_coefficient_zeroOrder, VectorMeasure.variation_zero,
        lintegral_zero_measure]
      exact zero_le
    · have : Nonempty (Fin (r+q)) := ⟨⟨0, hpos⟩⟩
      exact referencePlanar_coefficient_steinerWeight_le_liminf M h n hh hM χ β _ δ hδ
  · simp only [hf, ↓reduceDIte]
    exact zero_le

theorem referencePlanar_steinerInputDifferenceMass_le_liminf (M : ℕ) (h : ℤ) (n n' : ℕ)
    (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (hM' : h + (n' : ℤ) ≤ M) (δ A : ℝ) (hδ : 0 ≤ δ)
    (r q f : ℕ) :
    referencePlanar_steinerInputDifferenceMass h n n' δ A r q f ≤
      liminf (fun k => referencePlanar_torusInputDifferenceMass k M h n n' δ A r q f) atTop := by
  unfold referencePlanar_steinerInputDifferenceMass referencePlanar_torusInputDifferenceMass
    referenceUV_torusSteinerInputDifferenceMass
  by_cases hf : 2 ≤ f ∧ Even f
  · simp only [hf, and_self, ↓reduceDIte]
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun χ _ => le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun β _ => ?_
    rcases Nat.eq_zero_or_pos (r + q) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ q = 0 := by omega
      rw [referencePlanar_coefficient_zeroOrder, referencePlanar_coefficient_zeroOrder, sub_zero,
        VectorMeasure.variation_zero, lintegral_zero_measure]
      exact zero_le
    · have : Nonempty (Fin (r+q)) := ⟨⟨0, hpos⟩⟩
      exact referencePlanar_coefficient_sub_steinerWeight_le_liminf M h n n' hh hM hM' χ β _ δ hδ
  · simp only [hf, ↓reduceDIte]
    exact zero_le

/-! ### The planar uniform comparison -/

/-- **Statement (the planar reference bounds, items 1 and 4).**
* Argument: the planar coefficients satisfy the torus bounds
 with the same constants (Fatou's lemma).
* Lean: for a fermion fugacity `ε` with `√1000 ε ≤ 1/64` there are `κ, ρ, γ₀, d > 0` and
 `K ≥ 0` such that for every `0 ≤ γ ≤ γ₀`: (1) at every scale `h ≥ 0` and every number `n`
 of shells, the normalized irrelevant planar joint mass is at most `K` and the full one at
 most `K + d`; (4) the normalized planar cutoff difference between `n + p` and `n` shells
 is at most `2 (K + d) (3/4)^n`. The planar masses are those of the planar reference
 family at the planar Gaussian `π⁻¹ e^{-|y|²}`, weighted by the planar Steiner weight.
* Quantifiers: `ε` first; then `κ, ρ, γ₀, K, d`; then `γ`; then `h, n, p`. The constants
 are those of `referenceUV_torusUniformComparison` at the Gaussian potential constants.
* Premises: only the smallness of `ε` (as in the torus statement). -/
theorem referencePlanar_uniformComparison (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ > 0, ∃ ρ > 0, ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0, ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
      (∀ (h : ℤ) (n : ℕ), 0 ≤ h →
        referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_steinerInputMass h n κ (referenceUV_fermionFugacity ε h)) ≤
          ENNReal.ofReal K ∧
        referenceUV_uvNormScale h * referenceUV_uvJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_steinerInputMass h n κ (referenceUV_fermionFugacity ε h)) ≤
          ENNReal.ofReal (K + d)) ∧
      (∀ (h : ℤ) (n p : ℕ), 0 ≤ h →
        referencePlanar_normalizedCutoffDifference h (n + p) n κ ε ρ (ENNReal.ofReal γ) ≤
          ENNReal.ofReal (2 * (K + d) * (3 / 4 : ℝ) ^ n)) := by
  obtain ⟨κ, hκ, ρ, hρ, C, hC, A, hA, -, -, H⟩ := referenceUV_torusUniformComparison ε hε hsmall
  obtain ⟨vInf, v₁, v₂, hInf, h₁, h₂, hv⟩ := referenceUV_gaussianTorusPotential_bounds κ hκ.le
  obtain ⟨γ₀, hγ₀, K, hK, d, hd, -, hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  refine ⟨κ, hκ, ρ, hρ, γ₀, hγ₀, K, hK, d, hd, fun γ hγ hγγ₀ => ⟨fun h n hh => ?_,
    fun h n p hh => ?_⟩⟩
  · have hM : h + (n : ℤ) ≤ ((h + n).toNat : ℕ) := Int.self_le_toNat _
    have hT (k : ℕ) :
        referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_torusInputMass k (h + n).toNat h n κ
              (referenceUV_fermionFugacity ε h)) ≤ ENNReal.ofReal K ∧
        referenceUV_uvNormScale h * referenceUV_uvJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_torusInputMass k (h + n).toNat h n κ
              (referenceUV_fermionFugacity ε h)) ≤ ENNReal.ofReal (K + d) := by
      have : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      exact (hcmp (referencePlanar_side k) (referencePlanar_side_pos k)
        (referencePlanar_one_le_side k) (h + n).toNat
        (referenceUV_gaussianTorusPotential (referencePlanar_side k))
        (hv _ (referencePlanar_one_le_side k)) γ hγ hγγ₀).1 h n hh hM
    have hm := referencePlanar_steinerInputMass_le_liminf (h + n).toNat h n hh hM κ
      (referenceUV_fermionFugacity ε h) hκ.le
    have hτ : referenceUV_uvNormScale h ≠ ⊤ := ENNReal.ofReal_ne_top
    constructor
    · calc _ ≤ referenceUV_uvNormScale h * liminf (fun k =>
              referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
                (referenceUV_sourceFugacity ρ h)
                (referencePlanar_torusInputMass k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            mul_le_mul' le_rfl (referencePlanar_uvIrrelevantJointMass_le_liminf _ _
              ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hm)
        _ = liminf (fun k => referenceUV_uvNormScale h *
              referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ)
                (referenceUV_sourceFugacity ρ h)
                (referencePlanar_torusInputMass k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top hτ).symm
        _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall fun k => (hT k).1).frequently
    · calc _ ≤ referenceUV_uvNormScale h * liminf (fun k =>
              referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
                (referencePlanar_torusInputMass k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            mul_le_mul' le_rfl (referencePlanar_uvJointMass_le_liminf _ _
              ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hm)
        _ = liminf (fun k => referenceUV_uvNormScale h *
              referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
                (referencePlanar_torusInputMass k (h + n).toNat h n κ
                  (referenceUV_fermionFugacity ε h))) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top hτ).symm
        _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall fun k => (hT k).2).frequently
  · have hM : h + ((n + p : ℕ) : ℤ) ≤ ((h + (n + p : ℕ)).toNat : ℕ) := Int.self_le_toNat _
    have hM' : h + (n : ℤ) ≤ ((h + (n + p : ℕ)).toNat : ℕ) :=
      le_trans (by push_cast; omega) hM
    have hT (k : ℕ) :
        referenceUV_uvNormScale h * referenceUV_uvJointMass (ENNReal.ofReal γ)
            (referenceUV_sourceFugacity ρ h)
            (referencePlanar_torusInputDifferenceMass k (h + (n + p : ℕ)).toNat h (n + p) n κ
              (referenceUV_fermionFugacity ε h)) ≤
          ENNReal.ofReal (2 * (K + d) * (3 / 4 : ℝ) ^ n) := by
      have : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      exact (hcmp (referencePlanar_side k) (referencePlanar_side_pos k)
        (referencePlanar_one_le_side k) (h + (n + p : ℕ)).toNat
        (referenceUV_gaussianTorusPotential (referencePlanar_side k))
        (hv _ (referencePlanar_one_le_side k)) γ hγ hγγ₀).2 h n p hh hM
    have hm := referencePlanar_steinerInputDifferenceMass_le_liminf (h + (n + p : ℕ)).toNat h
      (n + p) n hh hM hM' κ (referenceUV_fermionFugacity ε h) hκ.le
    have hτ : referenceUV_uvNormScale h ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold referencePlanar_normalizedCutoffDifference
    calc _ ≤ referenceUV_uvNormScale h * liminf (fun k =>
            referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
              (referencePlanar_torusInputDifferenceMass k (h + (n + p : ℕ)).toNat h (n + p) n κ
                (referenceUV_fermionFugacity ε h))) atTop :=
          mul_le_mul' le_rfl (referencePlanar_uvJointMass_le_liminf _ _
            ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hm)
      _ = liminf (fun k => referenceUV_uvNormScale h *
            referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ h)
              (referencePlanar_torusInputDifferenceMass k (h + (n + p : ℕ)).toNat h (n + p) n κ
                (referenceUV_fermionFugacity ε h))) atTop :=
          (ENNReal.liminf_const_mul_of_ne_top hτ).symm
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hT).frequently

end TiltedIsing.Impl.RG
