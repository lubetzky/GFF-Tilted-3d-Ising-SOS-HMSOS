-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceEnergyMomentFrozen
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceGroundStateRatio
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceCompleteHistoryEquiv
public import TiltedIsing.Impl.Transfer.PhysicalInterfacePartitionIdentity
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent
public import TiltedIsing.Impl.Interface.InterfacePerturbationInstance
public import TiltedIsing.Impl.Interface.ProjectionReferenceArea
public import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Order.Filter.AtTopBot.Field

/-! # The rooted physical-interface area moment

The expected-area estimate in the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- Jensen's exponential inequality for a countable probability mass. -/
private theorem discreteProbability_expJensen_tsum {α : Type*} [Countable α]
    (p x : α → ℝ) (c : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hpSum : Summable p) (hpOne : ∑' a, p a = 1)
    (hx : ∀ a, 0 ≤ x a) (hc : 0 < c)
    (hExp : Summable (fun a => p a * Real.exp (c * x a))) :
    Summable (fun a => p a * x a) ∧
      (∑' a, p a * x a) ≤ Real.log (∑' a, p a * Real.exp (c * x a)) / c := by
  have hpoint (a : α) : p a * x a ≤ (1 / c) * (p a * Real.exp (c * x a)) := by
    have he := Real.add_one_le_exp (c * x a)
    have hcx : c * x a ≤ Real.exp (c * x a) := by linarith
    have hpMul := mul_le_mul_of_nonneg_left hcx (hp a)
    have hc' : 0 ≤ 1 / c := by positivity
    calc
      p a * x a = (1 / c) * (p a * (c * x a)) := by
        field_simp
      _ ≤ (1 / c) * (p a * Real.exp (c * x a)) :=
        mul_le_mul_of_nonneg_left hpMul hc'
  have hmoment : Summable (fun a => p a * x a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hp a) (hx a)) hpoint
      (hExp.mul_left (1 / c))
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSingletonClass α := ⟨fun _ => by simp⟩
  let μ : Measure α := Measure.sum fun a => ENNReal.ofReal (p a) • Measure.dirac a
  have hcoeff : ∑' a, ENNReal.ofReal (p a) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hpSum, hpOne]
    norm_num
  have hμ : μ Set.univ = 1 := by
    dsimp [μ]
    rw [Measure.sum_apply_of_countable]
    simpa [Measure.smul_apply, Measure.dirac_apply] using hcoeff
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  have hMomNorm : Summable (fun a =>
      (ENNReal.ofReal (p a)).toReal * ‖c * x a‖) := by
    have hterm (a : α) :
        (ENNReal.ofReal (p a)).toReal * ‖c * x a‖ = c * (p a * x a) := by
      rw [ENNReal.toReal_ofReal (hp a), Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hc.le (hx a))]
      ring
    have := hmoment.mul_left c
    simpa only [hterm] using this
  have hExpNorm : Summable (fun a =>
      (ENNReal.ofReal (p a)).toReal * ‖Real.exp (c * x a)‖) := by
    have hterm (a : α) :
        (ENNReal.ofReal (p a)).toReal * ‖Real.exp (c * x a)‖ =
          p a * Real.exp (c * x a) := by
      rw [ENNReal.toReal_ofReal (hp a), Real.norm_eq_abs, abs_of_nonneg
        (Real.exp_nonneg _)]
    simpa only [hterm] using hExp
  have hMomInt := MeasureTheory.integral_sum_dirac_eq_tsum
    (ι := α) (X := α) (E := ℝ) (mX := ⊤)
    (f := fun a : α => c * x a) (x := fun a => a)
    (c := fun a => ENNReal.ofReal (p a))
    (hc := fun a => ENNReal.ofReal_ne_top) hMomNorm
  have hExpInt := MeasureTheory.integral_sum_dirac_eq_tsum
    (ι := α) (X := α) (E := ℝ) (mX := ⊤)
    (f := fun a : α => Real.exp (c * x a)) (x := fun a => a)
    (c := fun a => ENNReal.ofReal (p a))
    (hc := fun a => ENNReal.ofReal_ne_top) hExpNorm
  have hMomIntegrable : Integrable (fun a : α => c * x a) μ := by
    change Integrable (fun a : α => c * x a)
      (Measure.sum (fun a => ENNReal.ofReal (p a) • Measure.dirac a))
    exact MeasureTheory.integrable_sum_dirac (ι := α) (X := α) (E := ℝ) (mX := ⊤)
      (f := fun a : α => c * x a) (x := fun a => a)
      (c := fun a => ENNReal.ofReal (p a))
      (fun a => ENNReal.ofReal_ne_top) hMomNorm
  have hExpIntegrable : Integrable (fun a : α => Real.exp (c * x a)) μ := by
    change Integrable (fun a : α => Real.exp (c * x a))
      (Measure.sum (fun a => ENNReal.ofReal (p a) • Measure.dirac a))
    exact MeasureTheory.integrable_sum_dirac (ι := α) (X := α) (E := ℝ) (mX := ⊤)
      (f := fun a : α => Real.exp (c * x a)) (x := fun a => a)
      (c := fun a => ENNReal.ofReal (p a))
      (fun a => ENNReal.ofReal_ne_top) hExpNorm
  have hj := convexOn_exp.map_integral_le (μ := μ)
    (s := Set.univ) (f := fun a : α => c * x a)
    Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    hMomIntegrable hExpIntegrable
  have hMomEq :
      (∫ a, c * x a ∂μ) = c * (∑' a, p a * x a) := by
    change (∫ a, c * x a ∂Measure.sum
      (fun a => ENNReal.ofReal (p a) • Measure.dirac a)) = _
    rw [hMomInt]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    rw [ENNReal.toReal_ofReal (hp a)]
    ring
  have hExpEq :
      (∫ a, Real.exp (c * x a) ∂μ) = ∑' a, p a * Real.exp (c * x a) := by
    change (∫ a, Real.exp (c * x a) ∂Measure.sum
      (fun a => ENNReal.ofReal (p a) • Measure.dirac a)) = _
    simpa [smul_eq_mul, ENNReal.toReal_ofReal (hp _)]
      using hExpInt
  rw [hMomEq, hExpEq] at hj
  have hq : 0 < ∑' a, p a * Real.exp (c * x a) := by
    have hterm (a : α) : p a ≤ p a * Real.exp (c * x a) := by
      calc
        p a = p a * 1 := by ring
        _ ≤ p a * Real.exp (c * x a) :=
          mul_le_mul_of_nonneg_left
            (by
              have hcx : 0 ≤ c * x a := mul_nonneg hc.le (hx a)
              linarith [Real.add_one_le_exp (c * x a)]) (hp a)
    have hle : 1 ≤ ∑' a, p a * Real.exp (c * x a) := by
      calc
        1 = ∑' a, p a := hpOne.symm
        _ ≤ ∑' a, p a * Real.exp (c * x a) := by
          exact Summable.tsum_le_tsum hterm hpSum hExp
    exact lt_of_lt_of_le zero_lt_one hle
  have hlog := (Real.le_log_iff_exp_le hq).2 hj
  refine ⟨hmoment, ?_⟩
  exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hlog)

/-- Jensen's estimate with a supplied exponential-moment bound. This is a
proof ingredient for the physical energy-moment node. -/
private theorem discreteProbability_expJensen_bound {α : Type*} [Countable α]
    (p x : α → ℝ) (c K N : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hpSum : Summable p) (hpOne : ∑' a, p a = 1)
    (hx : ∀ a, 0 ≤ x a) (hc : 0 < c)
    (hExp : Summable (fun a => p a * Real.exp (c * x a)))
    (hExpBound : (∑' a, p a * Real.exp (c * x a)) ≤ Real.exp (K * N)) :
    Summable (fun a => p a * x a) ∧
      (∑' a, p a * x a) ≤ (K * N) / c := by
  obtain ⟨hmoment, hJensen⟩ := discreteProbability_expJensen_tsum
    p x c hp hpSum hpOne hx hc hExp
  have hExpLower : 1 ≤ ∑' a, p a * Real.exp (c * x a) := by
    have hpoint (a : α) : p a ≤ p a * Real.exp (c * x a) := by
      calc
        p a = p a * 1 := by ring
        _ ≤ p a * Real.exp (c * x a) :=
          mul_le_mul_of_nonneg_left
            (by
              have hcx : 0 ≤ c * x a := mul_nonneg hc.le (hx a)
              linarith [Real.add_one_le_exp (c * x a)]) (hp a)
    calc
      1 = ∑' a, p a := hpOne.symm
      _ ≤ ∑' a, p a * Real.exp (c * x a) :=
        Summable.tsum_le_tsum hpoint hpSum hExp
  have hlog : Real.log (∑' a, p a * Real.exp (c * x a)) ≤ K * N := by
    have := Real.log_le_log (lt_of_lt_of_le zero_lt_one hExpLower) hExpBound
    simpa [Real.log_exp] using this
  refine ⟨hmoment, ?_⟩
  have hle := hJensen.trans (div_le_div_of_nonneg_right hlog hc.le)
  simpa [div_div] using hle

/-- The full interface matching fiber, reindexed by its unbounded complete
three-stage histories and restricted to their reference footprints. -/
noncomputable def physicalInterfaceMatchingFiberBudgetEquiv
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    InterfaceMatchingFiber M.1 ≃
      InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂
        (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) := by
  let e := physicalInterfaceMatchingFiberCompleteHistoryEquiv M
  exact {
    toFun := fun J => ⟨e J, interfacePositiveBudget_historyFootprintsInReference (e J)⟩
    invFun := fun X => e.symm X.1
    left_inv := by intro J; exact e.left_inv J
    right_inv := by intro X; apply Subtype.ext; exact e.right_inv X.1
  }

/-- Exact U=0 fiber identity: the physical matching fiber is the unbounded
complete-history carrier of the positive-budget proposition, with the same
excess weight. -/
theorem physicalInterfaceMatchingFiber_unperturbedBudgetIdentity
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ) :
    (∑' J : InterfaceMatchingFiber M.1,
      ENNReal.ofReal (Real.exp (-t *
        ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂)))) =
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t
        (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) := by
  let e := physicalInterfaceMatchingFiberBudgetEquiv M
  have hrefArea : TiltedIsing.isingEnergy n (sosPhysicalImageReference M).1 =
      torusArea n Θ₁ Θ₂ :=
    interfaceMonotoneReference_area (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)
  have hexcess (J : InterfaceMatchingFiber M.1) :
      (e J).1.excess =
        (TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂ := by
    change (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).excess = _
    rw [physicalInterfaceMatchingFiberCompleteHistoryEquiv_excess, hrefArea]

  have hemptyContact (J : InterfaceMatchingFiber M.1) :
      (interfaceContactFunctional emptyInterfacePerturbation.family t
        (interfacePhysicalContactWorld emptyInterfacePerturbation hn M.1)).U
        (interfacePhysicalContactFaces emptyInterfacePerturbation hn M.1 M.2
          J.1.periodicSurface) = 0 := by
    classical
    change (∑' x : PEmpty, _) = 0
    simp
  calc
    _ = interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2 := by
      symm
      rw [interfaceImageWeight_eq]
      apply tsum_congr
      intro J
      simp [interfacePerturbedWeight, hemptyContact J]
    _ = ∑' J : InterfaceMatchingFiber M.1,
        ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂))) := by
      rw [interfaceImageWeight_eq]
      apply tsum_congr
      intro J
      simp [interfacePerturbedWeight, hemptyContact J]
    _ = interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t
        (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) := by
      change (∑' J : InterfaceMatchingFiber M.1,
          ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂)))) = _
      unfold interfacePositiveBudgetFullFiberZ
      calc
        _ = ∑' J : InterfaceMatchingFiber M.1,
            ENNReal.ofReal (Real.exp (-t * (e J).1.excess)) := by
              apply tsum_congr
              intro J
              rw [hexcess J]
        _ = ∑' X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂
            (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
              ENNReal.ofReal (Real.exp (-t * X.1.excess)) :=
          e.tsum_eq (fun X => ENNReal.ofReal (Real.exp (-t * X.1.excess)))

/-- The source excess is nonnegative on the rooted physical carrier. -/
theorem physicalInterfaceExcessEnergy_nonneg
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    0 ≤ physicalInterfaceExcessEnergy I.1 := by
  obtain ⟨K, hK, _⟩ := I.1.2
  have hdrop : 0 ≤
      (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) := by
    have hle := isingEnergy_tetris_le n Θ₁ Θ₂ K I.1.1 hK 2
    exact sub_nonneg.mpr (by exact_mod_cast hle)
  let S := physicalInterfaceRootThirdStageSos I
  obtain ⟨_, hpositive, _, _⟩ := eq_physical_sos_excess n Θ₁ Θ₂ S.1 S.2.2
  have hsum : 0 ≤ 2 *
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        (physicalHmsosPositivePart (physicalHmsosGradient S.1 0 (i,j)) +
          physicalHmsosPositivePart (physicalHmsosGradient S.1 1 (i,j)))) := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    apply add_nonneg <;>
      unfold physicalHmsosPositivePart <;> exact le_max_right _ _
  have hS : 0 ≤ (physicalHmsosExcessEnergy n Θ₁ Θ₂ S.1 : ℝ) := by
    rw [hpositive]
    exact_mod_cast hsum
  rw [physicalInterfaceExcessEnergy_split]
  exact add_nonneg hdrop hS

/-- Uniform high-temperature-count bound for the unperturbed rooted physical
partition, obtained by summing the unbounded budget over the finite matching
carrier. -/
theorem physicalInterface_unperturbedRootPartition_budgetBound
    : ∃ C t₀ : ℝ, 0 < C ∧ ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
      (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (t : ℝ), t₀ ≤ t →
      physicalInterfaceRootPartitionENN emptyInterfacePerturbation t hn φ hφ ≤
        ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
  obtain ⟨C, tB, hC, hbudget⟩ := interfacePositiveBudget_prop
  obtain ⟨tP, hpartition⟩ := physicalInterface_partitionIdentity
    emptyInterfacePerturbation
  let t₀ := max tB tP
  refine ⟨C, t₀, hC, ?_⟩
  intro n Θ₁ Θ₂ hn φ hφ t ht
  have htB : tB ≤ t := le_trans (le_max_left _ _) ht
  have htP : tP ≤ t := le_trans (le_max_right _ _) ht
  let r : ℝ := ((n : ℕ) : ℝ)^2 /
    ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpartitionAt := hpartition (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂) hn φ hφ t htP
  have hfaceArea (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      (interfaceQuotientFaces n Θ₁ Θ₂ (sosPhysicalImageReference M).1).ncard =
        torusArea n Θ₁ Θ₂ := by
    have hfinite := interfaceQuotientFaces_finite_area n Θ₁ Θ₂
      ((sosPhysicalImageReference M).2.choose) (sosPhysicalImageReference M).1
      (sosPhysicalImageReference M).2.choose_spec
    rw [hfinite.2, interfaceMonotoneReference_area
      (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)]
  have himageBound (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2 ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          torusArea n Θ₁ Θ₂)) := by
    have hbudgetM := hbudget t htB n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)
    rcases hbudgetM with ⟨_, _, _, hupper, _⟩
    have himageEq : interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2 =
        interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t
          (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) := by
      rw [interfaceImageWeight_eq]
      calc
        _ = ∑' J : InterfaceMatchingFiber M.1,
            ENNReal.ofReal (Real.exp (-t *
              ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂))) := by
                apply tsum_congr
                intro J
                have hU :
                    (interfaceContactFunctional emptyInterfacePerturbation.family t
                      (interfacePhysicalContactWorld emptyInterfacePerturbation hn M.1)).U
                      (interfacePhysicalContactFaces emptyInterfacePerturbation hn M.1 M.2
                        J.1.periodicSurface) = 0 := by
                  classical
                  change (∑' x : PEmpty, _) = 0
                  simp
                change ENNReal.ofReal (Real.exp (-t *
                  ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂) + _)) = _
                rw [hU]
                simp
        _ = _ := physicalInterfaceMatchingFiber_unperturbedBudgetIdentity hn M t
    rw [← himageEq, hfaceArea M] at hupper
    exact hupper
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  have hsum :
      (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2) ≤
        ENNReal.ofReal ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
    calc
      _ ≤ ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
            torusArea n Θ₁ Θ₂)) :=
        ENNReal.tsum_le_tsum himageBound
      _ = _ := by
        rw [tsum_fintype]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity)]
        simp [Nat.cast_ofNat]
  have hground := (physicalInterfaceGroundStateCount
    (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)).2
  have hcard : (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) =
      r * (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) := by
    simpa [r, Nat.card_eq_fintype_card] using hground
  rw [hpartitionAt]
  calc
    ENNReal.ofReal r *
        (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2) ≤
      ENNReal.ofReal r * ENNReal.ofReal
        ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ENNReal.ofReal r)
    _ = ENNReal.ofReal (r *
        ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂))) := by
      rw [← ENNReal.ofReal_mul hr]
    _ = ENNReal.ofReal (r *
        (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
      congr 1
      ring
    _ = ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
        Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
      rw [hcard]

/-- Ground states give the source lower bound on the rooted partition. Each
matching fiber contributes its empty complete history; the strip ratio then
converts the matching count to the rooted ground-state count. -/
private theorem physicalInterface_rootPartition_lowerGround
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β tP : ℝ)
    (hβ : U.threshold ≤ β) (hP : tP ≤ β)
    (hpartition : ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
      (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (t : ℝ), tP ≤ t →
      physicalInterfaceRootPartitionENN U t hn φ hφ =
        ENNReal.ofReal (((n : ℕ) : ℝ)^2 /
          ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)) *
          ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
            interfaceImageWeight U t hn M.1 M.2)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
      Real.exp (-(U.normC * Real.exp (-U.normc * β)) * torusArea n Θ₁ Θ₂)) ≤
      physicalInterfaceRootPartitionENN U β hn φ hφ := by
  let δ : ℝ := U.normC * Real.exp (-U.normc * β)
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
  have harea : 0 ≤ (torusArea n Θ₁ Θ₂ : ℝ) := by positivity
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  have hpartitionAt := hpartition hn φ hφ β hP
  have hpartitionAt' :
      physicalInterfaceRootPartitionENN U β hn φ hφ =
        ENNReal.ofReal (((n : ℕ) : ℝ)^2 /
          ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)) *
          ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
            interfaceImageWeight U β hn M.1 M.2 := by
    exact hpartitionAt
  let r : ℝ := ((n : ℕ) : ℝ)^2 /
    ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrefArea (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      TiltedIsing.isingEnergy n (sosPhysicalImageReference M).1 = torusArea n Θ₁ Θ₂ :=
    interfaceMonotoneReference_area (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)
  have himageLower (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      ENNReal.ofReal (Real.exp (-δ * torusArea n Θ₁ Θ₂)) ≤
        interfaceImageWeight U β hn M.1 M.2 := by
    let ref := sosPhysicalImageReference M
    let href := sosPhysicalImageReference_monotone M
    let H := interfacePositiveBudgetEmptyHistory ref href
    let e := physicalInterfaceMatchingFiberCompleteHistoryEquiv M
    let J : InterfaceMatchingFiber M.1 := e.symm H
    have hJhist : (e J).excess = 0 := by
      calc
        (e (e.symm H)).excess = H.excess :=
          congrArg (fun Y : CompleteInterfaceHistory n Θ₁ Θ₂ ref href => Y.excess)
            (e.apply_symm_apply H)
        _ = 0 := interfacePositiveBudgetEmptyHistory_excess ref href
    have hExcess : physicalInterfaceExcessEnergy J.1 = 0 := by
      have h := physicalInterfaceMatchingFiberCompleteHistoryEquiv_excess M J
      rw [hJhist] at h
      rw [hrefArea M] at h
      unfold physicalInterfaceExcessEnergy
      linarith
    have hareaJ : (TiltedIsing.isingEnergy n J.1.1 : ℝ) =
        (torusArea n Θ₁ Θ₂ : ℝ) := by
      unfold physicalInterfaceExcessEnergy at hExcess
      linarith
    have hcontact := physicalInterfaceContactEnergy_bound U β hβ hn M.1 M.2
      J.1.periodicSurface
    have hcontactLower : -δ * torusArea n Θ₁ Θ₂ ≤
        (interfaceContactFunctional U.family β
          (interfacePhysicalContactWorld U hn M.1)).U
          (interfacePhysicalContactFaces U hn M.1 M.2 J.1.periodicSurface) := by
      have hbound : |(interfaceContactFunctional U.family β
          (interfacePhysicalContactWorld U hn M.1)).U
          (interfacePhysicalContactFaces U hn M.1 M.2 J.1.periodicSurface)| ≤
          (torusArea n Θ₁ Θ₂ : ℝ) * δ := by
        have hareaJ' : (TiltedIsing.isingEnergy n J.1.periodicSurface.1 : ℝ) =
            (torusArea n Θ₁ Θ₂ : ℝ) := by
          change (TiltedIsing.isingEnergy n J.1.1 : ℝ) = _
          exact hareaJ
        simpa [δ, hareaJ'] using hcontact
      simpa [mul_comm] using (abs_le.mp hbound).1
    have hweight : ENNReal.ofReal (Real.exp (-δ * torusArea n Θ₁ Θ₂)) ≤
        ENNReal.ofReal (Real.exp
          (-β * ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂) +
            (interfaceContactFunctional U.family β
              (interfacePhysicalContactWorld U hn M.1)).U
                (interfacePhysicalContactFaces U hn M.1 M.2 J.1.periodicSurface))) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [hareaJ]
      linarith [hcontactLower]
    rw [interfaceImageWeight_eq]
    exact hweight.trans (ENNReal.le_tsum
      (f := fun K : InterfaceMatchingFiber M.1 => ENNReal.ofReal (Real.exp
        (-β * ((TiltedIsing.isingEnergy n K.1.1 : ℝ) - torusArea n Θ₁ Θ₂) +
          (interfaceContactFunctional U.family β
            (interfacePhysicalContactWorld U hn M.1)).U
            (interfacePhysicalContactFaces U hn M.1 M.2 K.1.periodicSurface)))) J)
  have hsumLower :
      ENNReal.ofReal ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
        Real.exp (-δ * torusArea n Θ₁ Θ₂)) ≤
        ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          interfaceImageWeight U β hn M.1 M.2 := by
    rw [ENNReal.ofReal_mul (by positivity)]
    have hsumConst :
        ENNReal.ofReal (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          ENNReal.ofReal (Real.exp (-δ * torusArea n Θ₁ Θ₂)) =
        (∑ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (-δ * torusArea n Θ₁ Θ₂))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity)]
      simp
    calc
      _ = ∑ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (-δ * torusArea n Θ₁ Θ₂)) := hsumConst
      _ ≤ ∑ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          interfaceImageWeight U β hn M.1 M.2 :=
            Finset.sum_le_sum (fun M _ => himageLower M)
      _ = _ := (tsum_fintype _).symm
  have hground := (physicalInterfaceGroundStateCount
    (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)).2
  have hcard : (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) =
      r * (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) := by
    simpa [r, Nat.card_eq_fintype_card] using hground
  rw [hpartitionAt']
  calc
    ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
        Real.exp (-δ * torusArea n Θ₁ Θ₂)) =
      ENNReal.ofReal r * ENNReal.ofReal
        ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (-δ * torusArea n Θ₁ Θ₂)) := by
      rw [← ENNReal.ofReal_mul hr, hcard]
      congr 1
      ring
    _ ≤ ENNReal.ofReal r *
        (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          interfaceImageWeight U β hn M.1 M.2) :=
      mul_le_mul_of_nonneg_left hsumLower (by positivity : 0 ≤ ENNReal.ofReal r)

/-- The frozen-contact partition at comparison temperature `t` is bounded
by the unperturbed rooted partition at `t-εβ`, using the full-fiber budget. -/
private theorem physicalInterface_frozenRootPartition_budgetBound
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β t : ℝ)
    (hβ : U.threshold ≤ β) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (C tRoot : ℝ) (hC : 0 < C)
    (hroot : ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
      (s : ℝ), tRoot ≤ s →
      physicalInterfaceRootPartitionENN emptyInterfacePerturbation s hn φ hφ ≤
        ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C s * torusArea n Θ₁ Θ₂)))
    (htRoot : tRoot ≤ t - U.normC * Real.exp (-U.normc * β)) :
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      physicalInterfaceFrozenContactWeight U β t hn φ hφ I) ≤
      ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
        Real.exp ((U.normC * Real.exp (-U.normc * β) +
          interfacePositiveBudgetRate C
            (t - U.normC * Real.exp (-U.normc * β))) * torusArea n Θ₁ Θ₂)) := by
  let δ : ℝ := U.normC * Real.exp (-U.normc * β)
  have hδ : 0 ≤ δ := by dsimp [δ]; exact mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
  have harea : 0 ≤ (torusArea n Θ₁ Θ₂ : ℝ) := by positivity
  have hpoint (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      physicalInterfaceFrozenContactWeight U β t hn φ hφ I ≤
        ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) *
          ENNReal.ofReal (Real.exp (-(t-δ) *
            ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂))) := by
    simpa [δ] using physicalInterfaceFrozenContactWeight_le U β t hβ hn φ hφ I
  have hsumPoint :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceFrozenContactWeight U β t hn φ hφ I) ≤
      ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) *
        physicalInterfaceRootPartitionENN emptyInterfacePerturbation (t-δ) hn φ hφ := by
    calc
      _ ≤ ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) *
            ENNReal.ofReal (Real.exp (-(t-δ) *
              ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂))) :=
        ENNReal.tsum_le_tsum hpoint
      _ = ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) *
          physicalInterfaceRootPartitionENN emptyInterfacePerturbation (t-δ) hn φ hφ := by
        rw [ENNReal.tsum_mul_left]
        apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) * z)
        apply tsum_congr
        intro I
        have hcontact :
            (interfaceContactFunctional emptyInterfacePerturbation.family (t-δ)
              (interfacePhysicalContactWorld emptyInterfacePerturbation hn φ)).U
              (interfacePhysicalContactFaces emptyInterfacePerturbation hn φ hφ
                I.1.periodicSurface) = 0 := by
          change (∑' x : PEmpty, _) = 0
          simp
        simp [physicalInterfaceRootPartitionENN, interfacePerturbedWeight,
          hcontact]
  have hrootAt := hroot hn φ hφ (t-δ) (by simpa [δ] using htRoot)
  have hGnonneg : 0 ≤ (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) := by positivity
  have hfinal :
      ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) *
        ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C (t-δ) * torusArea n Θ₁ Θ₂)) =
      ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
        Real.exp ((δ + interfacePositiveBudgetRate C (t-δ)) * torusArea n Θ₁ Θ₂)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      Real.exp (δ * torusArea n Θ₁ Θ₂) *
          ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
            Real.exp (interfacePositiveBudgetRate C (t-δ) * torusArea n Θ₁ Θ₂)) =
        (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          (Real.exp (δ * torusArea n Θ₁ Θ₂) *
            Real.exp (interfacePositiveBudgetRate C (t-δ) * torusArea n Θ₁ Θ₂)) := by ring
      _ = (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp ((δ * torusArea n Θ₁ Θ₂) +
            interfacePositiveBudgetRate C (t-δ) * torusArea n Θ₁ Θ₂) := by
            rw [← Real.exp_add]
      _ = (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp ((δ + interfacePositiveBudgetRate C (t-δ)) * torusArea n Θ₁ Θ₂) := by
            congr 2
            ring
  calc
    _ ≤ ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) *
        physicalInterfaceRootPartitionENN emptyInterfacePerturbation (t-δ) hn φ hφ := hsumPoint
    _ ≤ ENNReal.ofReal (Real.exp (δ * torusArea n Θ₁ Θ₂)) *
        ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C (t-δ) * torusArea n Θ₁ Θ₂)) :=
      mul_le_mul_of_nonneg_left hrootAt (by positivity)
    _ = _ := by simpa [δ] using hfinal

/-- Area expectation of the actual rooted physical law, using its normalized
atom masses on the complete rooted carrier. -/
noncomputable def physicalInterfaceRootAreaExpectationENN {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) : ℝ≥0∞ :=
  ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
    physicalInterfaceRootProbability U β hn φ hφ I *
      (TiltedIsing.isingEnergy n I.1.1 : ℝ≥0∞)

/-- Real-valued presentation of the normalized rooted atom mass. -/
noncomputable def physicalInterfaceRootProbabilityReal {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  (interfacePerturbedWeight U β hn φ hφ I.1).toReal /
    (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal

theorem physicalInterfaceRootProbabilityReal_sum_one {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hfinite : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤)
    (hpositive : 0 < physicalInterfaceRootPartitionENN U β hn φ hφ) :
    Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      physicalInterfaceRootProbabilityReal U β hn φ hφ I) ∧
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      physicalInterfaceRootProbabilityReal U β hn φ hφ I) = 1 := by
  let w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ := fun I =>
    interfacePerturbedWeight U β hn φ hφ I.1
  have hw : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => (w I).toReal) :=
    ENNReal.summable_toReal hfinite
  have hZreal :
      (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal =
        ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, (w I).toReal := by
    unfold physicalInterfaceRootPartitionENN
    exact ENNReal.tsum_toReal_eq (fun I => by simp [w, interfacePerturbedWeight])
  have hZrealPos : 0 < (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal :=
    ENNReal.toReal_pos hpositive.ne' hfinite
  have hpSummable : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      (w I).toReal /
        (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal) :=
    hw.div_const _
  refine ⟨?_, ?_⟩
  · simpa [physicalInterfaceRootProbabilityReal, w] using hpSummable
  · calc
      _ = (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, (w I).toReal) /
          (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal := by
            calc
              _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                  (w I).toReal /
                    (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal := by
                      apply tsum_congr
                      intro I
                      simp [physicalInterfaceRootProbabilityReal, w]
              _ = _ := by rw [tsum_div_const]
      _ = 1 := by rw [← hZreal, div_self hZrealPos.ne']

theorem physicalInterfaceRootAreaExpectationENN_eq_of_summable
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hfinite : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤)
    (hpositive : 0 < physicalInterfaceRootPartitionENN U β hn φ hφ)
    (hareaSummable : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        (TiltedIsing.isingEnergy n I.1.1 : ℝ))) :
    physicalInterfaceRootAreaExpectationENN U β hn φ hφ =
      ENNReal.ofReal (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceRootProbabilityReal U β hn φ hφ I *
          (TiltedIsing.isingEnergy n I.1.1 : ℝ)) := by
  have hprob := physicalInterfaceRootProbabilityReal_sum_one U β hn φ hφ hfinite hpositive
  have hnonneg (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      0 ≤ physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by
    apply mul_nonneg
    · unfold physicalInterfaceRootProbabilityReal
      positivity
    · positivity
  have hsum := ENNReal.ofReal_tsum_of_nonneg hnonneg hareaSummable
  unfold physicalInterfaceRootAreaExpectationENN
  rw [hsum]
  apply tsum_congr
  intro I
  let w := interfacePerturbedWeight U β hn φ hφ I.1
  let Z := physicalInterfaceRootPartitionENN U β hn φ hφ
  have hwle : w ≤ Z := ENNReal.le_tsum (f := fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
    interfacePerturbedWeight U β hn φ hφ J.1) I
  have hprobLe : physicalInterfaceRootProbability U β hn φ hφ I ≤ 1 := by
    change w / Z ≤ 1
    exact (ENNReal.div_le_iff hpositive.ne' hfinite).2 (by simpa [Z, w] using hwle)
  have hprobFinite : physicalInterfaceRootProbability U β hn φ hφ I ≠ ⊤ :=
    (lt_top_iff_ne_top).mp (lt_of_le_of_lt hprobLe ENNReal.one_lt_top)
  have hprobReal : physicalInterfaceRootProbability U β hn φ hφ I =
      ENNReal.ofReal (physicalInterfaceRootProbabilityReal U β hn φ hφ I) := by
    unfold physicalInterfaceRootProbabilityReal
    rw [← ENNReal.toReal_div]
    exact (ENNReal.ofReal_toReal hprobFinite).symm
  have henergy :
      (TiltedIsing.isingEnergy n I.1.1 : ℝ≥0∞) =
        ENNReal.ofReal (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by simp
  calc
    physicalInterfaceRootProbability U β hn φ hφ I *
        (TiltedIsing.isingEnergy n I.1.1 : ℝ≥0∞) =
      ENNReal.ofReal (physicalInterfaceRootProbabilityReal U β hn φ hφ I) *
        ENNReal.ofReal (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by
          rw [hprobReal, henergy]
    _ = ENNReal.ofReal
        (physicalInterfaceRootProbabilityReal U β hn φ hφ I *
          (TiltedIsing.isingEnergy n I.1.1 : ℝ)) := by
          rw [ENNReal.ofReal_mul (by
            unfold physicalInterfaceRootProbabilityReal
            positivity)]

/-- A finite rooted area expectation implies summability of the real-valued
area moment on the same complete rooted carrier. -/
theorem physicalInterfaceRootAreaExpectationENN_finite_realSummable
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hfinite : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤)
    (hpositive : 0 < physicalInterfaceRootPartitionENN U β hn φ hφ)
    (harea : physicalInterfaceRootAreaExpectationENN U β hn φ hφ ≠ ⊤) :
    Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        (TiltedIsing.isingEnergy n I.1.1 : ℝ)) := by
  let q : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ := fun I =>
    physicalInterfaceRootProbability U β hn φ hφ I *
      (TiltedIsing.isingEnergy n I.1.1 : ℝ≥0∞)
  have hq : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => (q I).toReal) := by
    unfold physicalInterfaceRootAreaExpectationENN at harea
    exact ENNReal.summable_toReal harea
  have hterm (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      (q I).toReal = physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by
    let w := interfacePerturbedWeight U β hn φ hφ I.1
    let Z := physicalInterfaceRootPartitionENN U β hn φ hφ
    have hwle : w ≤ Z := ENNReal.le_tsum
      (f := fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        interfacePerturbedWeight U β hn φ hφ J.1) I
    have hprobLe : physicalInterfaceRootProbability U β hn φ hφ I ≤ 1 := by
      change w / Z ≤ 1
      exact (ENNReal.div_le_iff hpositive.ne' hfinite).2
        (by simpa [Z, w] using hwle)
    have hprobFinite : physicalInterfaceRootProbability U β hn φ hφ I ≠ ⊤ :=
      (lt_top_iff_ne_top).mp (lt_of_le_of_lt hprobLe ENNReal.one_lt_top)
    have hprobReal : physicalInterfaceRootProbability U β hn φ hφ I =
        ENNReal.ofReal (physicalInterfaceRootProbabilityReal U β hn φ hφ I) := by
      unfold physicalInterfaceRootProbabilityReal
      rw [← ENNReal.toReal_div]
      exact (ENNReal.ofReal_toReal hprobFinite).symm
    have henergy :
        (TiltedIsing.isingEnergy n I.1.1 : ℝ≥0∞) =
          ENNReal.ofReal (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by simp
    have hprobNonneg : 0 ≤ physicalInterfaceRootProbabilityReal U β hn φ hφ I := by
      unfold physicalInterfaceRootProbabilityReal
      positivity
    have hqeq : q I = ENNReal.ofReal
        (physicalInterfaceRootProbabilityReal U β hn φ hφ I *
          (TiltedIsing.isingEnergy n I.1.1 : ℝ)) := by
      dsimp [q]
      rw [hprobReal, henergy, ENNReal.ofReal_mul (by
        unfold physicalInterfaceRootProbabilityReal
        positivity)]
    rw [hqeq, ENNReal.toReal_ofReal
      (mul_nonneg hprobNonneg (by positivity))]
  exact hq.congr hterm

/-- The area-moment node statement in the proof of Proposition 6.19 [`prop:physical-interface-law`].
The constant and threshold may depend on the fixed admissible perturbation;
the quantified torus and matching data are uniform. -/
def PhysicalInterfaceEnergyMomentStatement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) : Prop :=
  ∃ C β₀ : ℝ, 0 < C ∧ ∀ {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (β : ℝ), β₀ ≤ β →
    physicalInterfaceRootAreaExpectationENN U β hn φ hφ ≤
      ENNReal.ofReal (C * torusArea n Θ₁ Θ₂)

theorem physicalInterfaceRootPartitionENN_pos {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    0 < physicalInterfaceRootPartitionENN U β hn φ hφ := by
  obtain ⟨σ, hσ, hNB⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ 1
  let J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ 1 := ⟨⟨σ, hσ⟩, hNB⟩
  let I : PhysicalInterfaceRoot n Θ₁ Θ₂ :=
    physicalInterfaceRootOf (physicalInterfaceBandInclusion J)
  have hweight : 0 < interfacePerturbedWeight U β hn φ hφ I.1 := by
    unfold interfacePerturbedWeight
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  apply lt_of_lt_of_le hweight
  unfold physicalInterfaceRootPartitionENN
  exact ENNReal.le_tsum (f := fun K : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
    interfacePerturbedWeight U β hn φ hφ K.1) I

private theorem physicalInterfaceRootExpTerm_eq_frozenRatio
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β t : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hfinite : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        Real.exp ((β-t) * physicalInterfaceExcessEnergy I.1) =
      (physicalInterfaceFrozenContactWeight U β t hn φ hφ I).toReal /
        (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal := by
  let q := (interfaceContactFunctional U.family β
    (interfacePhysicalContactWorld U hn φ)).U
      (interfacePhysicalContactFaces U hn φ hφ I.1.periodicSurface)
  have hE : physicalInterfaceExcessEnergy I.1 =
      (TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂ := rfl
  unfold physicalInterfaceRootProbabilityReal
  unfold interfacePerturbedWeight physicalInterfaceFrozenContactWeight
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change (Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) + q) /
      (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal) *
      Real.exp ((β-t) * physicalInterfaceExcessEnergy I.1) =
    Real.exp (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) + q) /
      (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal
  rw [hE]
  have hZ : (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (physicalInterfaceRootPartitionENN_pos U β hn φ hφ).ne'
      hfinite).ne'
  field_simp [hZ]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The expected rooted area is linearly bounded at sufficiently large inverse
temperature, uniformly over the torus periods and matching reference. -/
theorem physicalInterface_energyMoment {C₀ : ℕ}
    (U : InterfacePerturbation C₀) : PhysicalInterfaceEnergyMomentStatement U := by
  obtain ⟨C, tRoot, hC, hroot⟩ := physicalInterface_unperturbedRootPartition_budgetBound
  obtain ⟨βFinite, hfinite⟩ := physicalInterfaceLaw_rootedFiniteness U
  obtain ⟨tPart, hpartition⟩ := physicalInterface_partitionIdentity U
  let δ : ℝ → ℝ := fun b => U.normC * Real.exp (-U.normc * b)
  have hlin : Tendsto (fun b : ℝ => U.normc * b) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos U.normc_pos).mpr tendsto_id
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul U.normC
    simpa [δ, mul_comm] using h
  have hδevent := hδlim.eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨bδ, hbδ⟩ := Filter.eventually_atTop.mp hδevent
  have hRateLim : Tendsto (fun b : ℝ => interfacePositiveBudgetRate C (b/4))
      atTop (𝓝 0) := by
    have hlin' : Tendsto (fun b : ℝ => b / 256) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin').const_mul C
    have hfun : (fun b : ℝ => interfacePositiveBudgetRate C (b/4)) =
        (fun b => C * Real.exp (-(b/256))) := by
      funext b
      dsimp [interfacePositiveBudgetRate]
      exact congrArg (fun x : ℝ => C * Real.exp x) (by ring)
    rw [hfun]
    simpa [Function.comp_apply] using h
  have hRateEvent := hRateLim.eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨bRate, hbRate⟩ := Filter.eventually_atTop.mp hRateEvent
  let bLarge := max bδ (max bRate (max 4 (4*tRoot)))
  let β₀ := max (max βFinite tPart) (max U.threshold bLarge)
  refine ⟨4, β₀, by norm_num, ?_⟩
  intro n Θ₁ Θ₂ hn φ hφ β hβ₀
  have hbase : max βFinite tPart ≤ β := le_trans (le_max_left _ _) hβ₀
  have htail : max U.threshold bLarge ≤ β := le_trans (le_max_right _ _) hβ₀
  have hβFinite : βFinite ≤ β := le_trans (le_max_left _ _) hbase
  have hβPart : tPart ≤ β := le_trans (le_max_right _ _) hbase
  have hβThreshold : U.threshold ≤ β := le_trans (le_max_left _ _) htail
  have hlarge : bLarge ≤ β := le_trans (le_max_right _ _) htail
  have hbδLarge : bδ ≤ bLarge := le_max_left _ _
  have hbRateLarge : bRate ≤ bLarge := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbFourLarge : 4 ≤ bLarge := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hbRootLarge : 4*tRoot ≤ bLarge := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hδsmall : δ β < 1 := hbδ β (le_trans hbδLarge hlarge)
  have hRateSmall : interfacePositiveBudgetRate C (β/4) < 1 :=
    hbRate β (le_trans hbRateLarge hlarge)
  have hβfour : 4 ≤ β := le_trans hbFourLarge hlarge
  have hβRoot : 4*tRoot ≤ β := le_trans hbRootLarge hlarge
  have hδnonneg : 0 ≤ δ β := by
    dsimp [δ]
    exact mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
  have hδle : δ β ≤ 1 := le_of_lt hδsmall
  let s : ℝ := β/2 - δ β
  have hsHalf : β/4 ≤ s := by
    dsimp [s]
    have hβ4 : 1 ≤ β/4 := by nlinarith
    linarith
  have hsRoot : tRoot ≤ s := by
    dsimp [s]
    have hroot4 : tRoot ≤ β/4 := by nlinarith [hβRoot]
    linarith
  have hRateAt : interfacePositiveBudgetRate C s ≤ 1 := by
    have hExp : Real.exp (-s/64) ≤ Real.exp (-(β/4)/64) :=
      Real.exp_le_exp.mpr (by nlinarith [hsHalf])
    have hmono : interfacePositiveBudgetRate C s ≤
        interfacePositiveBudgetRate C (β/4) := by
      unfold interfacePositiveBudgetRate
      exact mul_le_mul_of_nonneg_left hExp hC.le
    exact le_trans hmono (le_of_lt hRateSmall)
  have hrootFinite := hfinite hn φ hφ β hβFinite
  have hrootPositive := physicalInterfaceRootPartitionENN_pos U β hn φ hφ
  have hgroundLower := physicalInterface_rootPartition_lowerGround U β tPart
    hβThreshold hβPart hpartition hn φ hφ
  have hFrozenUpper := physicalInterface_frozenRootPartition_budgetBound
    U β (β/2) hβThreshold hn φ hφ C tRoot hC hroot hsRoot
  have hGnonneg : 0 ≤ (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) := by
    positivity
  have hGpos : 0 < (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) := by
    by_contra hnot
    have hGzero : (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) = 0 :=
      le_antisymm (le_of_not_gt hnot) hGnonneg
    have hEmptyPos := physicalInterfaceRootPartitionENN_pos
      emptyInterfacePerturbation s hn φ hφ
    have hEmptyUpper := hroot hn φ hφ s hsRoot
    have hEmptyZero : physicalInterfaceRootPartitionENN
        emptyInterfacePerturbation s hn φ hφ ≤ 0 := by
      calc
        _ ≤ ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
              Real.exp (interfacePositiveBudgetRate C s * torusArea n Θ₁ Θ₂)) := hEmptyUpper
        _ = 0 := by simp [hGzero]
    exact (not_le_of_gt hEmptyPos) hEmptyZero
  have hZlowerReal :
      (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp (-δ β * torusArea n Θ₁ Θ₂) ≤
        (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal := by
    have h := ENNReal.toReal_mono hrootFinite hgroundLower
    rw [ENNReal.toReal_ofReal (mul_nonneg hGnonneg (Real.exp_nonneg _))] at h
    exact h
  let K : ℝ := 2*δ β + interfacePositiveBudgetRate C s
  have hKle : K ≤ 3 := by dsimp [K]; linarith [hδle, hRateAt]
  have hFrozenFinite :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFrozenUpper
  have hFrozenSummable := ENNReal.summable_toReal hFrozenFinite
  have hFrozenRealBound :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I).toReal) ≤
      (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
        Real.exp ((δ β + interfacePositiveBudgetRate C s) * torusArea n Θ₁ Θ₂) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFrozenUpper
    rw [ENNReal.toReal_ofReal (mul_nonneg hGnonneg (Real.exp_nonneg _))] at h
    have hsumReal :
        (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          (physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I).toReal) =
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I).toReal := by
      symm
      exact ENNReal.tsum_toReal_eq (fun I => by
        simp [physicalInterfaceFrozenContactWeight])
    rw [hsumReal]
    exact h
  have hGexpPos : 0 < (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
      Real.exp (-δ β * torusArea n Θ₁ Θ₂) := mul_pos hGpos (Real.exp_pos _)
  have hExpPoint (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      physicalInterfaceRootProbabilityReal U β hn φ hφ I *
          Real.exp ((β/2) * physicalInterfaceExcessEnergy I.1) =
        (physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I).toReal /
          (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal := by
    have hhalf : β - β/2 = β/2 := by ring
    simpa only [hhalf] using
      physicalInterfaceRootExpTerm_eq_frozenRatio U β (β/2) hn φ hφ hrootFinite I
  have hExpSummable : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        Real.exp ((β/2) * physicalInterfaceExcessEnergy I.1)) := by
    have h := hFrozenSummable.div_const
      (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal
    simpa only [hExpPoint] using h
  have hExpSumEq :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceRootProbabilityReal U β hn φ hφ I *
          Real.exp ((β/2) * physicalInterfaceExcessEnergy I.1)) =
        (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          (physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I).toReal) /
          (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal := by
    calc
      _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          (physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I).toReal /
            (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal := by
              apply tsum_congr
              exact hExpPoint
      _ = _ := by rw [tsum_div_const]
  have hExpBound :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceRootProbabilityReal U β hn φ hφ I *
          Real.exp ((β/2) * physicalInterfaceExcessEnergy I.1)) ≤
        Real.exp (K * torusArea n Θ₁ Θ₂) := by
    rw [hExpSumEq]
    calc
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (physicalInterfaceFrozenContactWeight U β (β/2) hn φ hφ I).toReal) /
          (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal ≤
        ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp ((δ β + interfacePositiveBudgetRate C s) * torusArea n Θ₁ Θ₂)) /
          (physicalInterfaceRootPartitionENN U β hn φ hφ).toReal :=
            div_le_div_of_nonneg_right hFrozenRealBound ENNReal.toReal_nonneg
      _ ≤ ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp ((δ β + interfacePositiveBudgetRate C s) * torusArea n Θ₁ Θ₂)) /
          ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
            Real.exp (-δ β * torusArea n Θ₁ Θ₂)) :=
              div_le_div_of_nonneg_left (by positivity) hGexpPos hZlowerReal
      _ = Real.exp (K * torusArea n Θ₁ Θ₂) := by
            calc
              _ = Real.exp ((δ β + interfacePositiveBudgetRate C s) * torusArea n Θ₁ Θ₂) /
                    Real.exp (-δ β * torusArea n Θ₁ Θ₂) := by
                      field_simp [hGpos.ne']
              _ = Real.exp (((δ β + interfacePositiveBudgetRate C s) * torusArea n Θ₁ Θ₂) -
                    (-δ β * torusArea n Θ₁ Θ₂)) := by rw [← Real.exp_sub]
              _ = Real.exp (K * torusArea n Θ₁ Θ₂) := by
                    congr 1
                    dsimp [K]
                    ring
  have hprob := physicalInterfaceRootProbabilityReal_sum_one U β hn φ hφ
    hrootFinite hrootPositive
  have hexcess (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :=
    physicalInterfaceExcessEnergy_nonneg I
  have hcpos : 0 < β/2 := by nlinarith [hβfour]
  have hsupportEq : Function.support (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      interfacePerturbedWeight U β hn φ hφ I.1) = Set.univ := by
    ext I
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  have hCount : (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂)).Countable := by
    rw [← hsupportEq]
    exact Summable.countable_support_ennreal hrootFinite
  letI : Countable (PhysicalInterfaceRoot n Θ₁ Θ₂) := Set.countable_univ_iff.mp hCount
  have hJensen := discreteProbability_expJensen_bound
    (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      physicalInterfaceRootProbabilityReal U β hn φ hφ I)
    (fun I => physicalInterfaceExcessEnergy I.1) (β/2) K (torusArea n Θ₁ Θ₂)
    (fun I => by unfold physicalInterfaceRootProbabilityReal; positivity)
    hprob.1 hprob.2 hexcess hcpos hExpSummable hExpBound
  have hmoment : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        physicalInterfaceExcessEnergy I.1) := hJensen.1
  have hareaEq (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      (TiltedIsing.isingEnergy n I.1.1 : ℝ) =
        torusArea n Θ₁ Θ₂ + physicalInterfaceExcessEnergy I.1 := by
    unfold physicalInterfaceExcessEnergy
    ring
  have hA : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      torusArea n Θ₁ Θ₂ * physicalInterfaceRootProbabilityReal U β hn φ hφ I) :=
    hprob.1.mul_left _
  have hareaSummable : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      physicalInterfaceRootProbabilityReal U β hn φ hφ I *
        (TiltedIsing.isingEnergy n I.1.1 : ℝ)) := by
    apply (hA.add hmoment).congr
    intro I
    rw [hareaEq I]
    ring
  have hAreaReal := physicalInterfaceRootAreaExpectationENN_eq_of_summable
    U β hn φ hφ hrootFinite hrootPositive hareaSummable
  have hExcessBound := hJensen.2
  have hdivBound : K / (β/2) ≤ 2 := by
    apply (div_le_iff₀ hcpos).2
    nlinarith [hKle, hβfour]
  have hAreaBound :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceRootProbabilityReal U β hn φ hφ I *
          (TiltedIsing.isingEnergy n I.1.1 : ℝ)) ≤ 4 * torusArea n Θ₁ Θ₂ := by
    have hsumArea :
        (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          physicalInterfaceRootProbabilityReal U β hn φ hφ I *
            (TiltedIsing.isingEnergy n I.1.1 : ℝ)) =
          torusArea n Θ₁ Θ₂ +
            ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              physicalInterfaceRootProbabilityReal U β hn φ hφ I *
                physicalInterfaceExcessEnergy I.1 := by
      calc
        _ = (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            torusArea n Θ₁ Θ₂ * physicalInterfaceRootProbabilityReal U β hn φ hφ I) +
              ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
                physicalInterfaceRootProbabilityReal U β hn φ hφ I *
                  physicalInterfaceExcessEnergy I.1 := by
                    rw [← hA.tsum_add hmoment]
                    apply tsum_congr
                    intro I
                    rw [hareaEq I]
                    ring
        _ = _ := by rw [tsum_mul_left, hprob.2]; ring
    rw [hsumArea]
    have hN : 0 ≤ (torusArea n Θ₁ Θ₂ : ℝ) := by positivity
    calc
      (torusArea n Θ₁ Θ₂ : ℝ) +
          ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            physicalInterfaceRootProbabilityReal U β hn φ hφ I *
              physicalInterfaceExcessEnergy I.1 ≤
        torusArea n Θ₁ Θ₂ + K * torusArea n Θ₁ Θ₂ / (β/2) :=
          by simpa [add_comm] using add_le_add_right hExcessBound (torusArea n Θ₁ Θ₂)
      _ ≤ 4 * torusArea n Θ₁ Θ₂ := by
        have hratio : K * torusArea n Θ₁ Θ₂ / (β/2) =
            torusArea n Θ₁ Θ₂ * (K/(β/2)) := by ring
        rw [hratio]
        nlinarith [mul_le_mul_of_nonneg_left hdivBound hN]
  rw [hAreaReal]
  exact ENNReal.ofReal_le_ofReal hAreaBound

/-!
## `prop:physical-interface-law#energy-moment`
(the proof of Proposition 6.19 [`prop:physical-interface-law`])

Verbatim Lean statement:

```lean
def PhysicalInterfaceEnergyMomentStatement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) : Prop :=
  ∃ C β₀ : ℝ, 0 < C ∧ ∀ {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (β : ℝ), β₀ ≤ β →
    physicalInterfaceRootAreaExpectationENN U β hn φ hφ ≤
      ENNReal.ofReal (C * torusArea n Θ₁ Θ₂)
```

* Fixed admissible contact perturbation: `U` is the sole outer argument.
* Sufficiently large inverse temperature: the existential `β₀` precedes torus data.
* Rooted physical law: the expectation is the normalized `physicalInterfaceRootProbability`
  summed over every `PhysicalInterfaceRoot`.
* Area observable and bound: each atom is weighted by its actual Ising area, and the bound is
  `C N₀` with `N₀=torusArea n Θ₁ Θ₂`.
* Uniformity: `C,β₀` are chosen before the periods and matching reference.
* The proof uses the uniform unbounded positive-budget estimate for every matching reference.
-/

end
end TiltedIsing.Impl.Transfer

end
