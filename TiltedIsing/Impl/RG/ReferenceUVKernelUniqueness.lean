-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic

/-! # Product tests determine continuum coefficient measures

The coefficient measures live on finite products of
position charts. Approximation of closed rectangles and the generating
π-system give uniqueness for measures that can charge collision diagonals.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite-variation coefficient measure on a lifted position product
is determined by products of bounded continuous real tests. -/
theorem referenceUV_kernel_ext_of_productTests
    {I : Type*} [Fintype I] {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : VectorMeasure (I → X) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ φ : I → X → ℝ, (∀ i, Continuous (φ i)) →
      (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) →
      (∫ᵛ x, (∏ i, φ i (x i)) ∂•μ) = ∫ᵛ x, (∏ i, φ i (x i)) ∂•ν) :
    μ = ν := by
  classical
  have hrect (s : I → Set X) (hs : ∀ i, IsClosed (s i)) :
      μ (Set.univ.pi s) = ν (Set.univ.pi s) := by
    let φ (n : ℕ) (i : I) (x : X) : ℝ :=
      thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) (s i) x
    have hc (n : ℕ) (i : I) : Continuous (φ n i) :=
      NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous
    have hb (n : ℕ) (i : I) (x : X) : 0 ≤ φ n i x ∧ φ n i x ≤ 1 :=
      ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one _ (s i) x⟩
    have ht (i : I) (x : X) :
        Tendsto (fun n => φ n i x) atTop (𝓝 ((s i).indicator (fun _ => (1 : ℝ)) x)) := by
      have hi := tendsto_pi_nhds.mp
        (thickenedIndicator_tendsto_indicator_closure (fun _ => Nat.one_div_pos_of_nat)
          tendsto_one_div_add_atTop_nhds_zero_nat (s i)) x
      rw [(hs i).closure_eq] at hi
      have he : ((↑((s i).indicator (fun _ => (1 : ℝ≥0)) x) : ℝ)) =
          (s i).indicator (fun _ => (1 : ℝ)) x := by
        by_cases hx : x ∈ s i <;> simp [hx]
      rw [← he]
      exact (NNReal.continuous_coe.tendsto _).comp hi
    have hm : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.univ_pi fun i => (hs i).measurableSet
    have hlim (η : VectorMeasure (I → X) ℂ) [IsFiniteMeasure η.variation] :
        Tendsto (fun n => ∫ᵛ x, (∏ i, φ n i (x i)) ∂•η) atTop (𝓝 (η (Set.univ.pi s))) := by
      have he : (∫ᵛ x, ((Set.univ.pi s).indicator (fun _ => (1 : ℝ)) x) ∂•η) =
          η (Set.univ.pi s) := by
        rw [VectorMeasure.integral_eq_setToFun,
          setToFun_indicator_const _ hm (measure_ne_top _ _) 1]
        simp only [VectorMeasure.transpose, VectorMeasure.mapRange_apply,
          LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, one_smul]
      rw [← he]
      apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      · intro n
        exact (Finset.measurable_prod _ fun i _ =>
          (hc n i).measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hb n i (x i)).1)]
        exact Finset.prod_le_one₀ (fun i _ => (hb n i (x i)).1) fun i _ => (hb n i (x i)).2
      · filter_upwards [] with x
        have hprod : (∏ i, (s i).indicator (fun _ => (1 : ℝ)) (x i)) =
            (Set.univ.pi s).indicator (fun _ => (1 : ℝ)) x := by
          by_cases hx : x ∈ Set.univ.pi s
          · rw [Set.indicator_of_mem hx]
            exact (Finset.prod_congr rfl fun i _ =>
              Set.indicator_of_mem ((Set.mem_univ_pi.mp hx) i) _).trans Finset.prod_const_one
          · rw [Set.indicator_of_notMem hx]
            obtain ⟨i, hi⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr hx)
            exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
        rw [← hprod]
        exact tendsto_finsetProd Finset.univ (fun i _ => ht i (x i))
    exact tendsto_nhds_unique (hlim μ) ((hlim ν).congr fun n => (h (φ n) (hc n) (hb n)).symm)
  let C : Set (Set (I → X)) := Set.univ.pi '' (Set.univ.pi fun _ : I => {s : Set X | IsClosed s})
  apply VectorMeasure.ext_of_generateFrom C
  · rintro _ ⟨s, hs, rfl⟩
    exact hrect s (Set.mem_univ_pi.mp hs)
  · exact (generateFrom_eq_pi (C := fun _ : I => {s : Set X | IsClosed s})
      (fun _ => (BorelSpace.measurable_eq (α := X) |>.trans borel_eq_generateFrom_isClosed).symm)
      (fun _ => ⟨fun _ => Set.univ, fun _ => isClosed_univ, iUnion_const _⟩)).symm
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ _
    exact ⟨fun i => s i ∩ t i,
      Set.mem_univ_pi.mpr fun i => (Set.mem_univ_pi.mp hs i).inter (Set.mem_univ_pi.mp ht i),
      Set.pi_inter_distrib⟩
  · simpa using hrect (fun _ => Set.univ) fun _ => isClosed_univ

/-- Compactly supported product tests determine a finite-variation kernel
on a proper position space, in particular the lifted plane. -/
theorem referenceUV_kernel_ext_of_compactProductTests
    {I : Type*} [Fintype I] {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : VectorMeasure (I → X) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ φ : I → X → ℝ, (∀ i, Continuous (φ i)) → (∀ i, HasCompactSupport (φ i)) →
      (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) →
      (∫ᵛ x, (∏ i, φ i (x i)) ∂•μ) = ∫ᵛ x, (∏ i, φ i (x i)) ∂•ν) :
    μ = ν := by
  classical
  apply referenceUV_kernel_ext_of_productTests
  intro φ hφ hb
  let o : X := Classical.choice ‹Nonempty X›
  let cut (n : ℕ) (x : X) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - dist x o))
  have hc (n : ℕ) : Continuous (cut n) :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_id.dist continuous_const)))
  have hcs (n : ℕ) : HasCompactSupport (cut n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o ((n : ℝ) + 1))
    intro x hx
    by_contra hx'
    have hd : (n : ℝ) + 1 < dist x o := lt_of_not_ge hx'
    exact hx (by simp [cut, min_eq_right (by linarith : (n : ℝ) + 1 - dist x o ≤ 1),
      max_eq_left (by linarith : (n : ℝ) + 1 - dist x o ≤ 0)])
  have hcut (n : ℕ) (x : X) : 0 ≤ cut n x ∧ cut n x ≤ 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let ψ (n : ℕ) (i : I) (x : X) := φ i x * cut n x
  have hψ (n : ℕ) (i : I) : Continuous (ψ n i) := (hφ i).mul (hc n)
  have hψb (n : ℕ) (i : I) (x : X) : 0 ≤ ψ n i x ∧ ψ n i x ≤ 1 :=
    ⟨mul_nonneg (hb i x).1 (hcut n x).1, (mul_le_mul_of_nonneg_right (hb i x).2 (hcut n x).1).trans (by simpa using (hcut n x).2)⟩
  have hlim (η : VectorMeasure (I → X) ℂ) [IsFiniteMeasure η.variation] :
      Tendsto (fun n => ∫ᵛ x, (∏ i, ψ n i (x i)) ∂•η) atTop
        (𝓝 (∫ᵛ x, (∏ i, φ i (x i)) ∂•η)) := by
    apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact (Finset.measurable_prod _ fun i _ =>
        (hψ n i).measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hψb n i (x i)).1)]
      exact Finset.prod_le_one₀ (fun i _ => (hψb n i (x i)).1) fun i _ => (hψb n i (x i)).2
    · filter_upwards [] with x
      apply tendsto_finsetProd
      intro i _
      obtain ⟨N, hN⟩ := exists_nat_ge (dist (x i) o)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
      have hx := hN.trans (Nat.cast_le.mpr hn)
      simp [ψ, cut, min_eq_left (by linarith : 1 ≤ (n : ℝ) + 1 - dist (x i) o)]
  exact tendsto_nhds_unique (hlim μ) ((hlim ν).congr fun n =>
    (h (ψ n) (hψ n) (fun _ => (hcs n).mul_left) (hψb n)).symm)

end TiltedIsing.Impl.RG
