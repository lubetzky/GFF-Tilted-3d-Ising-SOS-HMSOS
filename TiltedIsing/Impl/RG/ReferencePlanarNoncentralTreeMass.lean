-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPlanarShellTail
public import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
public import Mathlib.MeasureTheory.Constructions.Pi
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenRiemann
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Planar tree mass outside the common central chart -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem lintegral_fin_pi_prod
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (F : Fin n → X → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ x : Fin n → X, ∏ i, F i (x i) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∏ i, ∫⁻ x, F i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let l : Fin (n+1) := Fin.last n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) l
    let ν := Measure.pi (fun _ : Fin n => μ)
    let H (x : Fin (n+1) → X) := ∏ i, F i (x i)
    let J (x : Fin n → X) := ∏ i : Fin n, F i.castSucc (x i)
    have hH : Measurable H := Finset.measurable_prod _ fun i _ => (hF i).comp (measurable_pi_apply i)
    have hJ : Measurable J := Finset.measurable_prod _ fun i _ =>
      (hF i.castSucc).comp (measurable_pi_apply i)
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) l
    have hcomp (x : X × (Fin n → X)) : H (e.symm x) = F l x.1 * J x.2 := by
      have heq : e.symm x = Fin.snoc x.2 x.1 := by
        rcases x with ⟨a, y⟩
        simp [e, l, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
      rw [heq]
      unfold H J
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, l, mul_comm]
    change (∫⁻ x, H x ∂Measure.pi (fun _ : Fin (n+1) => μ)) = _
    rw [← (he.symm e).lintegral_comp hH]
    simp_rw [hcomp]
    rw [lintegral_prod_mul (hF l).aemeasurable hJ.aemeasurable,
      ih (fun i => F i.castSucc) (fun i => hF i.castSucc), Fin.prod_univ_castSucc, mul_comm]

/-- The product of measurable line weights integrates as the product of their masses. -/
theorem referencePlanar_lintegral_pi_prod
    {I X : Type*} [Fintype I] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (F : I → X → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ x : I → X, ∏ i, F i (x i) ∂Measure.pi (fun _ : I => μ)) =
      ∏ i, ∫⁻ x, F i x ∂μ := by
  classical
  let e := (Fintype.equivFin I).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => X) e
  let H (x : I → X) := ∏ i, F i (x i)
  have hH : Measurable H := Finset.measurable_prod _ fun i _ => (hF i).comp (measurable_pi_apply i)
  have hE := measurePreserving_piCongrLeft (fun _ : I => μ) e
  change (∫⁻ x, H x ∂Measure.pi (fun _ : I => μ)) = _
  rw [← hE.lintegral_comp hH]
  have hcomp (x : Fin (Fintype.card I) → X) : H (E x) = ∏ i, F (e i) (x i) := by
    symm
    apply Fintype.prod_equiv e
    intro i
    rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => X) e x i]
  change (∫⁻ x, H (E x) ∂Measure.pi (fun _ : Fin (Fintype.card I) => μ)) = _
  simp_rw [hcomp]
  rw [lintegral_fin_pi_prod μ _ _ (fun i => hF (e i))]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- The noncentral part of the planar tree product pays a marked tail
mass on one line outside the chart. The remaining lines pay their
whole-plane masses. The bound applies to the tree displacements
after the root has been pinned. -/
theorem referencePlanar_shell_noncentralTreeMass :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (h : ℤ) (κ t L : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ (2 : ℝ)^h →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (ω : I → Bool),
      let central := Set.univ.pi fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2)
      let M := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
      let A := fun i (x : ℝ × ℝ) => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
        ‖shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (ω i)) (-x)‖ₑ
      (∫⁻ x in centralᶜ, ∏ i, A i (x i) ∂M) ≤
        ∑ k : I, ∏ i : I, if i = k then
          ENNReal.ofReal (C * (2 : ℝ)^(-h) * Real.exp (-c * √((2 : ℝ)^h * (L/2))))
        else ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨C, c, κ₀, hC, hc, hκ₀, hmass⟩ := referencePlanar_shell_weightedTailMass
  refine ⟨C, c, κ₀, hC, hc, hκ₀, ?_⟩
  intro h κ t L hκ hk ht hth I _ _ ω central M A
  have hA (i : I) : Measurable (A i) := by
    have hw : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (t • x) 0) := by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop
    have hP := Reference.continuous_shellInverseFourierInterpolation
      (referenceDensityShellProfilePropagator_contDiff h (ω i)).continuous
      (referenceDensityShellProfilePropagator_hasCompactSupport h (ω i))
    exact hw.measurable.ennreal_ofReal.mul (hP.comp continuous_neg).measurable.enorm
  have hs : MeasurableSet central := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  let S : Set (ℝ × ℝ) := {x | L/2 ≤ ‖x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  let F (k i : I) : (ℝ × ℝ) → ℝ≥0∞ := if i = k then S.indicator (A i) else A i
  have hF (k i : I) : Measurable (F k i) := by
    by_cases e : i = k
    · simpa only [F, ite_eq_left e] using (hA i).indicator hS
    · simpa only [F, ite_eq_right e] using hA i
  let J (k : I) (x : I → ℝ × ℝ) := ∏ i : I, F k i (x i)
  have hJ (k : I) : Measurable (J k) :=
    Finset.measurable_prod _ fun i _ => (hF k i).comp (measurable_pi_apply i)
  rw [← lintegral_indicator hs.compl]
  calc
    _ ≤ ∫⁻ x, ∑ k : I, J k x ∂M := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ central
      · simp only [Set.indicator_of_notMem (show x ∉ centralᶜ from fun h => h hx), zero_le]
      · have hex : ∃ k : I, x k ∉ Metric.closedBall (0 : ℝ × ℝ) (L/2) := by
          by_contra! H
          exact hx (fun i _ => H i)
        obtain ⟨k, hk⟩ := hex
        have hmem : x k ∈ S := by
          change L/2 ≤ ‖x k‖
          exact (lt_of_not_ge (fun h => hk (by simpa [dist_zero_right] using h))).le
        rw [Set.indicator_of_mem (show x ∈ centralᶜ from hx)]
        have he : (∏ i : I, A i (x i)) = ∏ i : I, F k i (x i) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases e : i = k
          · subst i
            simp [F, Set.indicator_of_mem hmem]
          · simp [F, e]
        rw [he]
        exact Finset.single_le_sum (f := fun i => J i x) (fun _ _ => zero_le) (Finset.mem_univ k)
    _ ≤ _ := by
      rw [lintegral_finsetSum _ fun k _ => hJ k]
      apply Finset.sum_le_sum
      intro k _
      rw [show (∫⁻ x, J k x ∂M) = ∏ i, ∫⁻ z, F k i z from
        referencePlanar_lintegral_pi_prod _ _ (hF k)]
      apply Finset.prod_le_prod
      intro i _
      by_cases e : i = k
      · rw [ite_eq_left e, show F k i = S.indicator (A i) by simp [F, e], lintegral_indicator hS]
        exact hmass h (ω i) κ t (L/2) hκ hk ht hth
      · rw [ite_eq_right e, show F k i = A i by simp [F, e]]
        simpa only [show {x : ℝ × ℝ | 0 ≤ ‖x‖} = Set.univ from
          Set.eq_univ_of_forall (fun _ => norm_nonneg _), Measure.restrict_univ, mul_zero,
          Real.sqrt_zero, Real.exp_zero, mul_one] using hmass h (ω i) κ t 0 hκ hk ht hth

/-- The same noncentral bound in the original pinned planar vertex
translations, with the offsets and orientations of a BBF history. -/
theorem referencePlanar_shell_noncentralTranslationMass :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (h : ℤ) (κ t L : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ (2 : ℝ)^h →
      ∀ {n : ℕ} (root : Fin (n+1)) (a : ℝ × ℝ) (rank : Fin (n+1) → ℕ)
        (_hr : ∀ i, i ≠ root → rank root < rank i)
        (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (_hp : ∀ i, rank (p i) < rank i.val)
        (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
        (fwd ω : {i : Fin (n+1) // i ≠ root} → Bool),
      let I := {i : Fin (n+1) // i ≠ root}
      let Q := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
      let extend (y : I → ℝ × ℝ) (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else a
      let D (y : I → ℝ × ℝ) (i : I) :=
        if fwd i then y i + (d i - extend y (p i)) else extend y (p i) + (d i - y i)
      let central := Set.univ.pi fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2)
      let A := fun i (x : ℝ × ℝ) => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
        ‖shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (ω i)) (-x)‖ₑ
      (∫⁻ y in D ⁻¹' centralᶜ, ∏ i, A i (D y i) ∂Q) ≤
        ∑ k : I, ∏ i : I, if i = k then
          ENNReal.ofReal (C * (2 : ℝ)^(-h) * Real.exp (-c * √((2 : ℝ)^h * (L/2))))
        else ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨C, c, κ₀, hC, hc, hκ₀, hmass⟩ := referencePlanar_shell_noncentralTreeMass
  refine ⟨C, c, κ₀, hC, hc, hκ₀, ?_⟩
  intro h κ t L hκ hk ht hth n root a rank hr p hp d fwd ω I Q extend D central A
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
    exact (hn.prod hn).map_eq
  have hD : MeasurePreserving D Q Q :=
    referencePlanar_measurePreserving_orientedTreeCoordinates
      (volume : Measure (ℝ × ℝ)) root a rank hr p hp d fwd
  have hs : MeasurableSet central := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  let F (x : I → ℝ × ℝ) := ∏ i, A i (x i)
  have hF : Measurable F := by
    apply Finset.measurable_prod
    intro i _
    have hw : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (t • x) 0) := by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop
    have hP := Reference.continuous_shellInverseFourierInterpolation
      (referenceDensityShellProfilePropagator_contDiff h (ω i)).continuous
      (referenceDensityShellProfilePropagator_hasCompactSupport h (ω i))
    exact (hw.measurable.ennreal_ofReal.mul (hP.comp continuous_neg).measurable.enorm).comp
      (measurable_pi_apply i)
  change (∫⁻ y in D ⁻¹' centralᶜ, F (D y) ∂Q) ≤ _
  rw [← lintegral_indicator (hD.measurable hs.compl)]
  calc
    _ = ∫⁻ y, centralᶜ.indicator F (D y) ∂Q := by
      apply lintegral_congr
      intro y
      by_cases hz : D y ∈ centralᶜ
      · simp only [Set.indicator_of_mem hz, Set.indicator_of_mem (show y ∈ D ⁻¹' centralᶜ from hz)]
      · simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show y ∉ D ⁻¹' centralᶜ from hz)]
    _ = ∫⁻ x in centralᶜ, F x ∂Q := by
      rw [hD.lintegral_comp (hF.indicator hs.compl), lintegral_indicator hs.compl]
    _ ≤ _ := hmass h κ t L hκ hk ht hth ω

end TiltedIsing.Impl.RG
