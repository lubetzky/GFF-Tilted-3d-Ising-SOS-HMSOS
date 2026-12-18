-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthL1
public import TiltedIsing.Impl.RG.ReferencePlanarWidthPotentialBounds
import Mathlib.Tactic

/-! # Fixed-width torus coefficient lift -/
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG
open Classical

/-- The selected torus coefficient is the pushforward of its fixed-width lifted density. -/
theorem referencePlanar_widthAnchoredLog_eq_lifted {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) (hT₁ : 1 ≤ T) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    let L := w * T
    let hL : 0 < L := mul_pos hw hT
    (referenceUV_bareSelectedCoefficient L (referencePlanar_widthTorusPotential T w hT hw) χ s j).anchoredLog
        L hL M h n j =
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
          (referencePlanar_widthLiftedDensity w L hL M h n χ s j)).map
        (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i)) := by
  let L := w * T
  have hL : 0 < L := mul_pos hw hT
  have hwL : w ≤ L := by dsimp [L]; nlinarith
  set a := referenceUV_bareSelectedCoefficient L (referencePlanar_widthTorusPotential T w hT hw) χ s j
  set anchor := referenceUV_bareOutputSite s j
  set m := Measure.pi (referencePlanar_torusPinnedFactor L anchor) with hm
  let P : ReferenceUVBarePositions r q → ℂ := referencePlanar_barePotential
    (fun y => referencePlanar_widthTorusPotential T w hT hw (referenceUV_toSquareTorus L y))
  let D : ReferenceUVBarePositions r q → ℂ :=
    (referencePlanar_bareSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n)
  have hP : Continuous P := by
    have hlift := referencePlanar_widthTorusPotential_lift T w hT hw
    have hp : Continuous (referencePlanar_widthPeriodicLift w L) :=
      referencePlanar_widthPotentialLine_continuous w L hw hwL
    unfold P referencePlanar_barePotential
    apply continuous_finsetProd
    intro i _
    have heq : (fun y => referencePlanar_widthTorusPotential T w hT hw
        (referenceUV_toSquareTorus L y)) = referencePlanar_widthPeriodicLift w L := hlift
    rw [heq]
    exact hp.comp ((continuous_apply _).sub (continuous_apply _))
  have hD : Continuous D := referencePlanar_torusBandLog_continuous L hL M h n χ s j
  have hPi := referencePlanar_torusPinned_integrable L anchor P hP
  have hPD := referencePlanar_torusPinned_integrable L anchor _ (hP.mul hD)
  have hmeas : a.measure = m.withDensityᵥ P := rfl
  have hlog : a.logDensity L hL M h n = D := by
    funext x
    rw [ReferenceUVSelectedCoefficient.logDensity_eq_band]
    exact referencePlanar_bareSelection_bandLogDensity L _ χ s j _ x
  have hi : (m.withDensityᵥ P).Integrable D := by
    change Integrable D (m.withDensityᵥ P).variation
    rw [Measure.variation_withDensityᵥ hPi]
    have hfin : IsFiniteMeasure (m.withDensity fun x => ‖P x‖ₑ) :=
      ⟨by simpa [MeasureTheory.withDensity_apply] using
        (show (∫⁻ x, ‖P x‖ₑ ∂m) < ⊤ from hPi.2)⟩
    let K : Set (ReferenceUVBarePositions r q) :=
      Set.univ.pi (fun _ => Metric.closedBall 0 (|L|/2))
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
    have hk : ∀ᵐ x ∂m, x ∈ K := by
      have hi (i : Fin (2*r+q)) : ∀ᵐ u ∂referencePlanar_torusPinnedFactor L anchor i,
          u ∈ Metric.closedBall (0 : ℝ × ℝ) (|L|/2) := by
        unfold referencePlanar_torusPinnedFactor
        split_ifs
        · rw [ae_dirac_eq]
          exact Metric.mem_closedBall_self (by positivity)
        · refine (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun u hu => ?_
          exact Metric.closedBall_subset_closedBall
            (div_le_div_of_nonneg_right (le_abs_self L) (by norm_num)) hu
      filter_upwards [eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
        with x hx
      exact fun i _ => hx i
    have hk' : ∀ᵐ x ∂(m.withDensity fun x => ‖P x‖ₑ), x ∈ K :=
      (withDensity_absolutelyContinuous _ _).ae_le hk
    rw [← Measure.restrict_eq_self_of_ae_mem hk']
    exact hD.continuousOn.integrableOn_compact hK
  have hQ : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L anchor) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  change a.anchoredLog L hL M h n j = _
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  rw [hmeas, hlog, referenceUV_withDensityᵥ_mul m P D hPi hD.measurable hi hPD, hm,
    referencePlanar_torusPinned_eq_restrict,
    referencePlanar_withDensityᵥ_restrict _ hQ]
  have hp : P = referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) := by
    dsimp only [P]
    have hlift := referencePlanar_widthTorusPotential_lift T w hT hw
    exact congrArg referencePlanar_barePotential hlift
  rw [hp]
  rfl

theorem referencePlanar_widthOrderedCoefficient_sub_variation_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) (hT₁ : 1 ≤ T) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hP : ∀ s : {s // s ∈ referenceUV_bareSelections r q f},
      Integrable (referencePlanar_widthSelectedDensity w χ s j h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j))) :
    (referencePlanar_widthOrderedCoefficient (r := r) w χ α h n j -
        referenceUV_torusOrderedCoefficient (r := r) (w * T) (mul_pos hw hT) (referencePlanar_widthTorusPotential T w hT hw)
          χ α M h n j).variation univ ≤
      ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord χ s = α),
          ∫⁻ x, ‖referencePlanar_widthSelectedDensity w χ s j h n x -
            referencePlanar_widthLiftedDensity w (w * T) (mul_pos hw hT) M h n χ s j x‖ₑ
            ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j) := by
  unfold referencePlanar_widthOrderedCoefficient referenceUV_torusOrderedCoefficient
    referenceUV_anchoredCoefficient
  simp_rw [referencePlanar_widthAnchoredLog_eq_lifted w T hw hT hT₁ M h n χ _ j]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine (referencePlanar_variation_smul_univ_le _ _).trans (mul_le_mul' le_rfl ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun s _ => ?_)
  unfold referencePlanar_widthSelectedLog
  exact referencePlanar_variation_map_sub_le _ (hP s)
    (referencePlanar_widthLiftedDensity_integrable w (w * T) hw (mul_pos hw hT) (by nlinarith) M h n χ s j)
    ((referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun i => measurable_pi_apply _))

/-- **One coefficient, torus against plane**, after the fermion and source
projections. -/
theorem referencePlanar_widthCoefficient_sub_variation_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) (hT₁ : 1 ≤ T) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (hP : ∀ (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), Integrable (referencePlanar_widthSelectedDensity w χ' s j' h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j'))) :
    (referencePlanar_widthCoefficient (r := r) w χ α h n j -
        referenceUV_torusCoefficient (r := r) (w * T) (mul_pos hw hT) (referencePlanar_widthTorusPotential T w hT hw)
          χ α M h n j).variation univ ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
            ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
                referenceUV_bareRetainedWord (χ ∘ t.symm) s = α ∘ p.symm),
              ∫⁻ x, ‖referencePlanar_widthSelectedDensity w (χ ∘ t.symm) s ((p.sumCongr t) j) h n x -
                referencePlanar_widthLiftedDensity w (w * T) (mul_pos hw hT) M h n (χ ∘ t.symm) s
                  ((p.sumCongr t) j) x‖ₑ
                ∂referencePlanar_barePinnedMeasure
                  (referenceUV_bareOutputSite s ((p.sumCongr t) j)) := by
  unfold referencePlanar_widthCoefficient referenceUV_torusCoefficient
  rw [← referenceUV_symmetrizeCoefficient_sub]
  refine (referencePlanar_symmetrize_variation_le _ χ α j).trans (mul_le_mul' le_rfl ?_)
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ =>
    referencePlanar_widthOrderedCoefficient_sub_variation_le w T hw hT hT₁ M h n _ _ _ (hP _ · _)

/-- At fixed width the symmetrized torus coefficients converge in total variation
along the standard sequence of sides. -/
theorem referencePlanar_widthCoefficient_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    Tendsto (fun k =>
      (referencePlanar_widthCoefficient (r := r) w χ α h n j -
        referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
          (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
            (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j).variation univ)
      atTop (𝓝 0) := by
  have hS (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f}) (j') :=
    referencePlanar_widthSelection_tendsto w hw M h n hM χ' s j'
  have hP : ∀ (χ' : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
      (j' : Fin f ⊕ Fin q), Integrable (referencePlanar_widthSelectedDensity w χ' s j' h n)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j')) :=
    fun χ' s j' => (hS χ' s j').1
  have he : ∀ᶠ k in atTop, 1 ≤ referencePlanar_side k / w := by
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
    exact (one_le_div hw).2 hk
  have heq (k : ℕ) : w * (referencePlanar_side k / w) = referencePlanar_side k := by
    field_simp
  have hb : ∀ᶠ k in atTop,
      (referencePlanar_widthCoefficient (r := r) w χ α h n j -
        referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
          (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
            (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j).variation univ ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
            ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
                referenceUV_bareRetainedWord (χ ∘ t.symm) s = α ∘ p.symm),
              ∫⁻ x, ‖referencePlanar_widthSelectedDensity w (χ ∘ t.symm) s ((p.sumCongr t) j) h n x -
                referencePlanar_widthLiftedDensity w (referencePlanar_side k) (referencePlanar_side_pos k)
                  M h n (χ ∘ t.symm) s ((p.sumCongr t) j) x‖ₑ
                ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s ((p.sumCongr t) j)) := by
    filter_upwards [he] with k hk
    have hb := referencePlanar_widthCoefficient_sub_variation_le w (referencePlanar_side k / w)
      hw (div_pos (referencePlanar_side_pos k) hw) hk M h n χ α j hP
    simpa only [heq k] using hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ => zero_le) hb
  have hc (c : ℂ) : ‖c‖ₑ ≠ ∞ := enorm_ne_top
  rw [show (0 : ℝ≥0∞) = ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
      ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
        ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
          ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord (χ ∘ t.symm) s = α ∘ p.symm), (0 : ℝ≥0∞) by simp]
  exact ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun t _ =>
    ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun s _ => (hS _ s _).2) (Or.inr (hc _)))
    (Or.inr (hc _))

/-- Weighted variation bounds pass to the fixed-width planar coefficient. -/
theorem referencePlanar_widthCoefficient_lintegral_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (W : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞) (hW : Measurable W)
    (Wk : ℕ → ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞)
    (hbdd : ∀ R : ℕ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ y ∈ Set.univ.pi (fun _ => Metric.closedBall (0 : ℝ × ℝ) R), W y ≤ K)
    (hcmp : ∀ R : ℕ, ∀ᶠ k in atTop,
      ∀ y ∈ Set.univ.pi (fun _ => Metric.closedBall (0 : ℝ × ℝ) R), W y ≤ Wk k y)
    (b : ℝ≥0∞) (hb : ∀ᶠ k in atTop, ∫⁻ y, Wk k y ∂(referenceUV_torusCoefficient (r := r)
      (w * (referencePlanar_side k / w)) (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
      (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j).variation ≤ b) :
    ∫⁻ y, W y ∂(referencePlanar_widthCoefficient (r := r) w χ α h n j).variation ≤ b := by
  refine referencePlanar_lintegral_variation_le_of_tendsto _ _
    (referencePlanar_widthCoefficient_tendsto w hw M h n hM χ α j) W hW Wk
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
