-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
public import TiltedIsing.Impl.RG.ReferenceUVContractionProductDifference
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import all TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Signed telescoping with integrable plane placement sections -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed plane pushforward telescopes in an ordered list of vertices.
Localize the density on the pulled-back output set before using Fubini.
The integrability needed is with respect to the actual product measures,
including each mixed product with one signed difference. -/
theorem pinnedHistoryPushforward_product_sub_eq_sum_of_integrable
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ ν : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (m : Measure Y) [SigmaFinite m]
    (D : (∀ i, X i) × Y → ℂ) (hD : Measurable D)
    (keep : (∀ i, X i) × Y → Z) (hk : Measurable keep) :
    let W (i j : Fin n) := if j = i then μ j - ν j else if j < i then μ j else ν j
    let τ (U : ∀ i, VectorMeasure (X i) ℂ) := referenceUV_coefficientProduct U
    let P (U : ∀ i, VectorMeasure (X i) ℂ) := pinnedHistoryPushforward (τ U) m D keep
    Integrable D ((τ μ).variation.prod m) →
    Integrable D ((τ ν).variation.prod m) →
    (∀ i, Integrable D ((τ (W i)).variation.prod m)) →
    P μ - P ν = ∑ i, P (W i) := by
  classical
  intro W τ P hμ hν hMix
  have hW (i j : Fin n) : IsFiniteMeasure (W i j).variation := by
    unfold W
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  haveI (i : Fin n) : IsFiniteMeasure (τ (W i)).variation :=
    referenceUV_coefficientProduct_finite (W i)
  haveI : IsFiniteMeasure (τ μ).variation := referenceUV_coefficientProduct_finite μ
  haveI : IsFiniteMeasure (τ ν).variation := referenceUV_coefficientProduct_finite ν
  ext s hs : 1
  let B := ContinuousLinearMap.mul ℝ ℂ
  let test := s.indicator (fun _ : Z => (1 : ℂ))
  have htest : Measurable test := measurable_const.indicator hs
  have hb (z : Z) : ‖test z‖ ≤ 1 := by
    by_cases hz : z ∈ s <;> simp [test, hz]
  let Q (x : ∀ i, X i) := ∫ y, test (keep (x,y)) * D (x,y) ∂m
  have hQ (U : ∀ i, VectorMeasure (X i) ℂ)
      (hU : Integrable D ((τ U).variation.prod m)) : (τ U).Integrable Q :=
    (hU.bdd_mul (htest.comp hk).aestronglyMeasurable (ae_of_all _ fun p => hb (keep p))).integral_prod_left
  have hP (U : ∀ i, VectorMeasure (X i) ℂ) [IsFiniteMeasure (τ U).variation]
      (hU : Integrable D ((τ U).variation.prod m)) :
      P U s = ∫ᵛ x, Q x ∂[B; τ U] := by
    have hSpec := (pinnedHistoryPushforward_spec (τ U) m D hD hU keep hk).2.2
      test htest 1 hb
    letI : IsFiniteMeasure (P U).variation :=
      (pinnedHistoryPushforward_spec (τ U) m D hD hU keep hk).1
    change (∫ᵛ z, test z ∂[B; P U]) = _ at hSpec
    rw [show test = s.indicator (fun _ : Z => (1 : ℂ)) from rfl,
      VectorMeasure.integral_indicator hs, VectorMeasure.integral_const,
      ContinuousLinearMap.mul_apply', one_mul, VectorMeasure.restrict_apply _ hs MeasurableSet.univ,
      univ_inter] at hSpec
    exact hSpec
  let ev : VectorMeasure Z ℂ →+ ℂ :=
    { toFun := fun ρ => ρ s
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (P μ - P ν) = ev (∑ i, P (W i))
  rw [map_sub, map_sum]
  change P μ s - P ν s = ∑ i, P (W i) s
  simp only [hP μ hμ, hP ν hν, fun i => hP (W i) (hMix i)]
  rw [← VectorMeasure.integral_sub_vectorMeasure (hQ μ hμ) (hQ ν hν)]
  have hProd : τ μ - τ ν = ∑ i, τ (W i) := referenceUV_coefficientProduct_sub_eq_sum μ ν
  rw [hProd]
  exact VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => hQ (W i) (hMix i))

/-- A change of incoming words in a selected plane history is a signed
sum with one changed vertex in each term. The placement ranges over the
full plane, and the line bounds provide integrability of every mixed row. -/
theorem selectedPositionPlanePlacedHistory_sub_eq_sum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ l, Fin (f l))
    (hb : A.blackVertex = fun h => (pick (.inl h)).1)
    (hw : A.whiteVertex = fun h => (pick (.inr (.inl h))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l k, (dirs l k).length ≤ 2)
    (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin (src l)))
    (keepSource : Fin m → Σ l, Fin (src l)) (anchor : Fin t ⊕ Fin m)
    (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] [∀ l, IsFiniteMeasure (V l).variation]
    (factor : ℂ) :
    let row (Y : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
      nativePositionPlacedHistoryRow (nativePositionShellGeometryP (packet7C3SelectedChart P i) g j)
        A pick H root χ ψ dirs keepSource anchor Y factor
    row U - row V =
      ∑ a, row (fun l => if l = a then U l - V l else if l < a then U l else V l) := by
  classical
  intro row
  let D := packet7C3SelectedChart P i
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  let n := H.1.val.toList.length
  let X (l : Fin (r+1)) := (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ
  let Y := Fin n → ℝ × ℝ
  let Z := (Fin t ⊕ Fin m) → ℝ × ℝ
  let vol : Measure Y := Measure.pi fun _ => (volume : Measure (ℝ × ℝ))
  let d (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
  let e (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
  let placed (p : (∀ l, X l) × Y) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : (∀ l, X l) × Y) (l : Σ l, Fin (f l)) := placed p l.1 (.inl l.2)
  let u (p : (∀ l, X l) × Y) (h : Fin q) := pos p (pick (.inl h))
  let v (p : (∀ l, X l) × Y) (h : Fin q) := pos p (pick (.inr (.inl h)))
  let out (p : (∀ l, X l) × Y) : Z := Sum.elim (fun h => pos p (pick (.inr (.inr h))))
    (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : (∀ l, X l) × Y) := referenceUV_reanchor anchor (out p)
  let density (p : (∀ l, X l) × Y) := factor * nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
  have hMeas : Measurable density ∧ Measurable keep :=
    nativePositionPlanePlacedHistory_measurable D g j hz A pick H root χ ψ dirs keepSource anchor factor
  obtain ⟨B, κ₀, _, hκ₀, hBound⟩ := selectedPositionPlaneHistory_section_le P
  let bk := jetKernelOneStepHistoryBlackEmbedding H.2.val
  let wk := jetKernelOneStepHistoryWhiteEmbedding H.2.val
  let ks (h : Fin n) := (d (bk h)).length + (e (wk h)).length
  let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
    (∑ h, (e (contractionResidualWhite H.2.val h)).length)
  let C := (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
    (‖factor‖ₑ * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr))
  have hC : C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top) ENNReal.ofReal_lt_top)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSection (y : ∀ l, X l) : (∫⁻ x, ‖density (y,x)‖ₑ ∂vol) ≤ C := by
    apply hBound i g j hz 0 le_rfl hκ₀.le A H.1.val H.2.val χ ψ d e
      (fun h => Nat.add_le_add (hDirs _ _) (hDirs _ _)) (fun x => u (y,x)) (fun x => v (y,x))
    · intro x h
      exact (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor
        R 0 hR le_rfl hSlots y x).1 h
    · intro x
      change ‖factor‖ₑ ≤ ‖factor‖ₑ * ∏ h : Fin n,
        ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 (R • x h) 0)
      apply le_mul_of_one_le_right'
      apply Finset.one_le_prod
      intro h _
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
      nlinarith [dist_nonneg (x := R • x h) (y := (0 : ℝ × ℝ))]
  have hInt (W : ∀ l, VectorMeasure (X l) ℂ) [∀ l, IsFiniteMeasure (W l).variation] :
      Integrable density ((referenceUV_coefficientProduct W).variation.prod vol) := by
    have := referenceUV_coefficientProduct_finite W
    refine ⟨hMeas.1.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [lintegral_prod _ hMeas.1.enorm.aemeasurable]
    exact (lintegral_mono hSection).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hC (measure_lt_top _ _))
  have hRow (W : ∀ l, VectorMeasure (X l) ℂ) :
      row W = pinnedHistoryPushforward (referenceUV_coefficientProduct W) vol density keep := by
    change pinnedHistoryPushforward _ _ (fun p => 1 * density p) _ = _
    simp only [one_mul]
    rfl
  let M (a l : Fin (r+1)) := if l = a then U l - V l else if l < a then U l else V l
  have (a l : Fin (r+1)) : IsFiniteMeasure (M a l).variation := by
    unfold M
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  simp only [hRow]
  exact pinnedHistoryPushforward_product_sub_eq_sum_of_integrable
    U V vol density hMeas.1 keep hMeas.2 (hInt U) (hInt V) (fun a => hInt (M a))

/-- Contracting a fixed retained subset preserves the signed vertex
telescope with the plane covariance and the native logarithm factor. -/
theorem selectedPositionPlaneRetainedSubset_coefficient_sub_eq_sum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ l, Fin (f l) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (hDirs : ∀ l k, (dirs l k).length ≤ 2)
    (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin (src l)))
    (keepSource : Fin m → Σ l, Fin (src l))
    (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] [∀ l, IsFiniteMeasure (V l).variation]
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    let row (Y : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
      K.coefficient (nativePositionShellGeometryP (packet7C3SelectedChart P i) g j)
        root dirs keepSource Y inputScale orderFactor
    row U - row V =
      ∑ a, row (fun l => if l = a then U l - V l else if l < a then U l else V l) := by
  classical
  intro row
  dsimp only [row, NativePositionRetainedSubset.coefficient]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  exact selectedPositionPlanePlacedHistory_sub_eq_sum
    P i g j hz K.occurrences K.pick rfl rfl H root _ _ dirs hDirs hSlots keepSource _ U V _

end TiltedIsing.Impl.Reference.Packet7R1
