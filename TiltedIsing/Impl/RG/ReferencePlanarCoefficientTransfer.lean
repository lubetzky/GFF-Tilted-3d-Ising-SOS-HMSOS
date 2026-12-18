-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTorusLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

/-! # Torus-to-plane transfer of the reference coefficients at fixed order At fixed cutoff data `(M, h, n)` and fixed
coupling, field and source orders, the planar reference coefficient
`referencePlanar_coefficient` is the total-variation limit, along the sides
`L_k = k + 1`, of the torus coefficients `referenceUV_torusCoefficient` with the
periodized Gaussian potential. Weighted-variation bounds that hold for the torus
coefficients then pass to the planar coefficient
(`referencePlanar_coefficient_lintegral_le_of_tails`).

The only analytic inputs not proved here are, for each retained selection, the
two estimates collected in `ReferencePlanarTorusSelectionTails`:

* (local) on the configurations whose sites all lie in the ball of radius `R`, the
 lifted torus densities are bounded uniformly in `k`;
* (tail) the mass of the lifted torus densities off that ball tends to `0` as
 `R → ∞`, uniformly in `k`. Both estimates are proved in
 `referencePlanar_torusSelectionTails`. They are the Lean form of the step in the proof of
 Lemma 5.51 [`lem:reference-terminal-tail`] that uses local convergence on bounded tuples and the
 reserved exponential on their complement.

Every other step is proved: pointwise convergence
(`referencePlanar_liftedTorusDensity_tendsto`), the measure identification
(`referencePlanar_anchoredLog_eq_lifted`), the `L¹` and total-variation
comparison, and the passage of weighted bounds to the limit.
-/

public section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Classical

section Variation

variable {Y : Type*} [MeasurableSpace Y]

theorem referencePlanar_variation_smul_univ_le (c : ℂ) (μ : VectorMeasure Y ℂ) :
    (c • μ).variation univ ≤ ‖c‖ₑ * μ.variation univ := by
  have h : (c • μ).variation ≤ ‖c‖ₑ • μ.variation := by
    refine VectorMeasure.variation_le_of_forall_enorm_le fun E hE => ?_
    rw [show (c • μ) E = c * μ E from rfl, enorm_mul, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (VectorMeasure.enorm_measure_le_variation μ E)
  simpa using Measure.le_iff'.mp h univ

theorem referencePlanar_variation_finsetSum_univ_le {ι : Type*} (s : Finset ι)
    (μ : ι → VectorMeasure Y ℂ) :
    (∑ i ∈ s, μ i).variation univ ≤ ∑ i ∈ s, (μ i).variation univ := by
  have h := Measure.le_iff'.mp (VectorMeasure.variation_finsetSum_le s μ) univ
  simpa [Measure.coe_finsetSum, Finset.sum_apply] using h

theorem referencePlanar_variation_map_univ_le {Z : Type*} [MeasurableSpace Z]
    (μ : VectorMeasure Y ℂ) {g : Y → Z} (hg : Measurable g) :
    (μ.map g).variation univ ≤ μ.variation univ := by
  have h := Measure.le_iff'.mp (VectorMeasure.variation_map_le (μ := μ) (φ := g)) univ
  rwa [Measure.map_apply hg MeasurableSet.univ, preimage_univ] at h

end Variation

/-- The signed permutation projection costs at most the average of the total
variations of the ordered measures. -/
theorem referencePlanar_symmetrize_variation_le {f q : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    (referenceUV_symmetrizeCoefficient W χ α j).variation univ ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          (W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).variation univ := by
  unfold referenceUV_symmetrizeCoefficient
  refine (referencePlanar_variation_smul_univ_le _ _).trans (mul_le_mul' le_rfl ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun p _ => ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun t _ => ?_)
  dsimp only
  refine (referencePlanar_variation_smul_univ_le _ _).trans ?_
  have hs : ‖((p.sign : ℤ) : ℂ)‖ₑ = 1 := by
    rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
  rw [hs, one_mul]
  exact referencePlanar_variation_map_univ_le _
    (Measurable.of_eval fun i => measurable_pi_apply ((p.sumCongr t) i))

/-- **One ordered coefficient, torus against plane.** At side `L ≥ 1` with the
periodized Gaussian potential, the ordered torus and planar coefficients differ in
total variation by at most the factorial prefactor times the sum, over the retained
selections, of the `L¹` distances of the planar and lifted torus densities. -/
theorem referencePlanar_orderedCoefficient_sub_variation_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hP : ∀ s : {s // s ∈ referenceUV_bareSelections r q f},
      Integrable (referencePlanar_bareSelectedDensity χ s j h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j))) :
    (referencePlanar_orderedCoefficient (r := r) χ α h n j -
        referenceUV_torusOrderedCoefficient (r := r) L hL (referenceUV_gaussianTorusPotential L)
          χ α M h n j).variation univ ≤
      ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord χ s = α),
          ∫⁻ x, ‖referencePlanar_bareSelectedDensity χ s j h n x -
            referencePlanar_liftedTorusDensity L hL M h n χ s j x‖ₑ
            ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j) := by
  unfold referencePlanar_orderedCoefficient referenceUV_torusOrderedCoefficient
    referenceUV_anchoredCoefficient
  simp_rw [referencePlanar_anchoredLog_eq_lifted L hL hL₁ M h n χ _ j]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine (referencePlanar_variation_smul_univ_le _ _).trans (mul_le_mul' le_rfl ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun s _ => ?_)
  unfold referencePlanar_bareSelectedLog
  exact referencePlanar_variation_map_sub_le _ (hP s)
    (referencePlanar_liftedTorusDensity_integrable L hL hL₁ M h n χ s j)
    ((referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun i => measurable_pi_apply _))

/-- **One coefficient, torus against plane**, after the fermion and source
projections. -/
theorem referencePlanar_coefficient_sub_variation_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hP : ∀ (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), Integrable (referencePlanar_bareSelectedDensity χ' s j' h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j'))) :
    (referencePlanar_coefficient (r := r) χ α h n j -
        referenceUV_torusCoefficient (r := r) L hL (referenceUV_gaussianTorusPotential L)
          χ α M h n j).variation univ ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
            ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
                referenceUV_bareRetainedWord (χ ∘ t.symm) s = α ∘ p.symm),
              ∫⁻ x, ‖referencePlanar_bareSelectedDensity (χ ∘ t.symm) s ((p.sumCongr t) j) h n x -
                referencePlanar_liftedTorusDensity L hL M h n (χ ∘ t.symm) s
                  ((p.sumCongr t) j) x‖ₑ
                ∂referencePlanar_barePinnedMeasure
                  (referenceUV_bareOutputSite s ((p.sumCongr t) j)) := by
  unfold referencePlanar_coefficient referenceUV_torusCoefficient
  rw [← referenceUV_symmetrizeCoefficient_sub]
  refine (referencePlanar_symmetrize_variation_le _ χ α j).trans (mul_le_mul' le_rfl ?_)
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ =>
    referencePlanar_orderedCoefficient_sub_variation_le L hL hL₁ M h n _ _ _ (hP _ · _)

/-- The configurations whose sites all lie in the closed ball of radius `R`. -/
@[expose] def referencePlanar_boxConfigs {r q : ℕ} (R : ℕ) : Set (ReferenceUVBarePositions r q) :=
  Set.univ.pi fun _ => Metric.closedBall (0 : ℝ × ℝ) R

theorem referencePlanar_boxConfigs_measurableSet {r q : ℕ} (R : ℕ) :
    MeasurableSet (referencePlanar_boxConfigs (r := r) (q := q) R) :=
  MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

theorem referencePlanar_barePinnedMeasure_boxConfigs_ne_top {r q : ℕ} (anchor : Fin (2*r+q))
    (R : ℕ) : referencePlanar_barePinnedMeasure anchor (referencePlanar_boxConfigs R) ≠ ∞ := by
  let μ : Fin (2*r+q) → Measure (ℝ × ℝ) := fun i =>
    if i = anchor then Measure.dirac (0 : ℝ × ℝ) else volume
  have : ∀ i, SigmaFinite (μ i) := fun i => by
    dsimp only [μ]; split_ifs <;> infer_instance
  change Measure.pi μ _ ≠ ∞
  unfold referencePlanar_boxConfigs
  rw [Measure.pi_pi]
  refine ENNReal.prod_ne_top fun i _ => ?_
  dsimp only [μ]
  split_ifs
  · exact measure_ne_top _ _
  · exact (isCompact_closedBall _ _).measure_ne_top

/-- **The open analytic input of the torus-to-plane transfer, for one selection.**
(local) On each ball the lifted torus densities are eventually bounded uniformly in
`k`; (tail) their mass off the ball of radius `R` is eventually at most `ε` for
`R` large, uniformly in `k`. -/
@[expose] def ReferencePlanarTorusSelectionTails {r q f : ℕ} (M : ℕ) (h : ℤ) (n : ℕ)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) : Prop :=
  (∀ R : ℕ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ k in atTop, ∀ x ∈ referencePlanar_boxConfigs R,
      ‖referencePlanar_liftedTorusDensity (referencePlanar_side k) (referencePlanar_side_pos k)
        M h n χ s j x‖ₑ ≤ K) ∧
  (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℕ, ∀ᶠ k in atTop,
    ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
      ‖referencePlanar_liftedTorusDensity (referencePlanar_side k) (referencePlanar_side_pos k)
        M h n χ s j x‖ₑ ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j) ≤ ε)

theorem referencePlanar_liftedTorusDensity_measurable {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Measurable (referencePlanar_liftedTorusDensity L hL M h n χ s j) := by
  unfold referencePlanar_liftedTorusDensity
  refine Measurable.indicator ?_ ?_
  · exact ((referencePlanar_torusPotentialProduct_continuous L hL₁).mul
      (referencePlanar_torusBandLog_continuous L hL M h n χ s j)).measurable
  · unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet

/-- **`L¹` convergence for one selection, given its local bounds and tails.** The
planar selected density is integrable and the lifted torus densities converge to it
in `L¹` of the planar pinned measure. -/
theorem referencePlanar_selection_tendsto_of_tails {r q f : ℕ} [Nonempty (Fin (r+q))]
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (hT : ReferencePlanarTorusSelectionTails M h n χ s j) :
    Integrable (referencePlanar_bareSelectedDensity χ s j h n)
        (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) ∧
      Tendsto (fun k => ∫⁻ x, ‖referencePlanar_bareSelectedDensity χ s j h n x -
          referencePlanar_liftedTorusDensity (referencePlanar_side k) (referencePlanar_side_pos k)
            M h n χ s j x‖ₑ
          ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) atTop (𝓝 0) := by
  set ν := referencePlanar_barePinnedMeasure (r := r) (q := q) (referenceUV_bareOutputSite s j)
  let F : ℕ → ReferenceUVBarePositions r q → ℂ := fun k =>
    referencePlanar_liftedTorusDensity (referencePlanar_side k) (referencePlanar_side_pos k)
      M h n χ s j
  let g := referencePlanar_bareSelectedDensity χ s j h n
  have hFm (k : ℕ) : Measurable (F k) :=
    referencePlanar_liftedTorusDensity_measurable _ _ (referencePlanar_one_le_side k) M h n χ s j
  have hlim (x : ReferenceUVBarePositions r q) : Tendsto (fun k => F k x) atTop (𝓝 (g x)) :=
    referencePlanar_liftedTorusDensity_tendsto M h n hM χ s j x
  have hgm : Measurable g := measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hlim)
  have hL1 := referencePlanar_tendsto_lintegral_sub_of_tails ν F g
    (fun k => (hFm k).aestronglyMeasurable) hgm.aestronglyMeasurable
    referencePlanar_boxConfigs referencePlanar_boxConfigs_measurableSet
    (referencePlanar_barePinnedMeasure_boxConfigs_ne_top _) (ae_of_all _ hlim) hT.1 hT.2
  have hL1' : Tendsto (fun k => ∫⁻ x, ‖g x - F k x‖ₑ ∂ν) atTop (𝓝 0) :=
    hL1.congr fun k => lintegral_congr fun x => enorm_sub_rev _ _
  refine ⟨⟨hgm.aestronglyMeasurable, ?_⟩, hL1'⟩
  obtain ⟨k, hk⟩ := (hL1'.eventually (gt_mem_nhds zero_lt_one)).exists
  have hFi := (referencePlanar_liftedTorusDensity_integrable _ (referencePlanar_side_pos k)
    (referencePlanar_one_le_side k) M h n χ s j).2
  have hle : ∫⁻ x, ‖g x‖ₑ ∂ν ≤ ∫⁻ x, ‖g x - F k x‖ₑ ∂ν + ∫⁻ x, ‖F k x‖ₑ ∂ν := by
    calc ∫⁻ x, ‖g x‖ₑ ∂ν ≤ ∫⁻ x, (‖g x - F k x‖ₑ + ‖F k x‖ₑ) ∂ν :=
          lintegral_mono fun x => by
            calc ‖g x‖ₑ = ‖(g x - F k x) + F k x‖ₑ := by rw [sub_add_cancel]
              _ ≤ ‖g x - F k x‖ₑ + ‖F k x‖ₑ := enorm_add_le _ _
      _ = _ := lintegral_add_left (hgm.sub (hFm k)).enorm _
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hk.trans ENNReal.one_lt_top, hFi⟩)

/-- **Total-variation convergence of the torus coefficients to the planar
coefficient**, given the local bounds and tails of every retained selection. -/
theorem referencePlanar_coefficient_tendsto_of_tails {r q f : ℕ} [Nonempty (Fin (r+q))]
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hT : ∀ (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), ReferencePlanarTorusSelectionTails M h n χ' s j') :
    Tendsto (fun k => (referencePlanar_coefficient (r := r) χ α h n j -
      referenceUV_torusCoefficient (r := r) (referencePlanar_side k) (referencePlanar_side_pos k)
        (referenceUV_gaussianTorusPotential (referencePlanar_side k)) χ α M h n j).variation univ)
      atTop (𝓝 0) := by
  have hS (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f}) (j') :=
    referencePlanar_selection_tendsto_of_tails M h n hh hM χ' s j' (hT χ' s j')
  have hP : ∀ (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), Integrable (referencePlanar_bareSelectedDensity χ' s j' h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j')) :=
    fun χ' s j' => (hS χ' s j').1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    (fun k => referencePlanar_coefficient_sub_variation_le _ (referencePlanar_side_pos k)
      (referencePlanar_one_le_side k) M h n χ α j hP)
  have hc (c : ℂ) : ‖c‖ₑ ≠ ∞ := enorm_ne_top
  rw [show (0 : ℝ≥0∞) = ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
      ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
        ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
          ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord (χ ∘ t.symm) s = α ∘ p.symm), (0 : ℝ≥0∞) by simp]
  refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun t _ =>
    ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun s _ => (hS _ s _).2) (Or.inr (hc _)))
    (Or.inr (hc _))

/-- **Weighted bounds pass from the torus coefficients to the planar coefficient.**
Let `W` be a measurable weight, bounded on each ball, and let the weights `Wk k`
eventually dominate `W` on each ball. If the torus coefficients at sides `L_k`
satisfy `∫ Wk k d|μ_k| ≤ b` eventually, then `∫ W d|μ_plane| ≤ b`, provided the local
bounds and tails of every retained selection. -/
theorem referencePlanar_coefficient_lintegral_le_of_tails {r q f : ℕ} [Nonempty (Fin (r+q))]
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hT : ∀ (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), ReferencePlanarTorusSelectionTails M h n χ' s j')
    (W : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞) (hW : Measurable W)
    (Wk : ℕ → ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞)
    (hbdd : ∀ R : ℕ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ y ∈ Set.univ.pi (fun _ => Metric.closedBall (0 : ℝ × ℝ) R), W y ≤ K)
    (hcmp : ∀ R : ℕ, ∀ᶠ k in atTop,
      ∀ y ∈ Set.univ.pi (fun _ => Metric.closedBall (0 : ℝ × ℝ) R), W y ≤ Wk k y)
    (b : ℝ≥0∞) (hb : ∀ᶠ k in atTop, ∫⁻ y, Wk k y ∂(referenceUV_torusCoefficient (r := r)
      (referencePlanar_side k) (referencePlanar_side_pos k)
      (referenceUV_gaussianTorusPotential (referencePlanar_side k)) χ α M h n j).variation ≤ b) :
    ∫⁻ y, W y ∂(referencePlanar_coefficient (r := r) χ α h n j).variation ≤ b := by
  refine referencePlanar_lintegral_variation_le_of_tendsto _ _
    (referencePlanar_coefficient_tendsto_of_tails M h n hh hM χ α j hT) W hW Wk
    (fun R => Set.univ.pi (fun _ => Metric.closedBall (0 : ℝ × ℝ) R))
    (fun R => MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet)
    (fun R R' hRR' => Set.pi_mono fun _ _ =>
      Metric.closedBall_subset_closedBall (by exact_mod_cast hRR'))
    ?_ hbdd hcmp b hb
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, ‖y i‖)
  refine ⟨R, fun i _ => mem_closedBall_zero_iff.mpr ?_⟩
  exact (Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ i)).trans hR

end TiltedIsing.Impl.RG
