-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneHistoryTelescope
public import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference
import TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import Mathlib.Tactic

/-! # Signed telescoping of the normalized plane Taylor branches -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem spatialMass_add_lt_top
    {X : Type*} [MeasurableSpace X] (w : X → ℝ≥0∞) (U V : VectorMeasure X ℂ)
    (hU : (∫⁻ x, w x ∂U.variation) < ⊤) (hV : (∫⁻ x, w x ∂V.variation) < ⊤) :
    (∫⁻ x, w x ∂(U+V).variation) < ⊤ := by
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_lt ?_
  rw [lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨hU, hV⟩

private theorem positionPlaneMeasure_finsetSum_of_weighted
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f m dirs)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    {J : Type*} (s : Finset J) (U : J → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hFinite : ∀ i ∈ s, IsFiniteMeasure (U i).variation)
    (hU : ∀ i ∈ s, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U i).variation) < ⊤)
    (branch : tr.Branch) :
    tr.measure nativePositionTrimGeometryP (∑ i ∈ s, U i) branch =
      ∑ i ∈ s, tr.measure nativePositionTrimGeometryP (U i) branch := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let Z : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ := 0
    have hZ : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂Z.variation) < ⊤ := by
      simp [Z, VectorMeasure.variation_zero]
    have : IsFiniteMeasure Z.variation := by
      rw [show Z = 0 from rfl, VectorMeasure.variation_zero]
      infer_instance
    have h := tr.plane_measure_sub_of_weighted R κ hR hκ Z Z hZ hZ branch
    simpa [Z] using h
  | insert a s ha ih =>
    let B := ∑ i ∈ s, U i
    let w (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • x)
    have hS (i) (hi : i ∈ s) := hU i (Finset.mem_insert_of_mem hi)
    have hA := hU a (Finset.mem_insert_self _ _)
    have hB : (∫⁻ x, w x ∂B.variation) < ⊤ := by
      have h := referenceUV_weightedVariation_finsetSum_le s U w
      apply h.trans_lt
      exact ENNReal.sum_lt_top.mpr hS
    have : IsFiniteMeasure (U a).variation := hFinite a (Finset.mem_insert_self _ _)
    have : IsFiniteMeasure (∑ i ∈ s, (U i).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun i hi => (hFinite i (Finset.mem_insert_of_mem hi)).measure_univ_lt_top
    have : IsFiniteMeasure B.variation :=
      isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s U)
    have : IsFiniteMeasure (U a + B).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
    have hAB := spatialMass_add_lt_top w (U a) B hA hB
    have h := tr.plane_measure_sub_of_weighted R κ hR hκ (U a + B) B hAB hB branch
    rw [add_sub_cancel_right] at h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih (fun i hi => hFinite i (Finset.mem_insert_of_mem hi)) hS]
    exact sub_eq_iff_eq_add.mp h.symm

/-- The exact signed difference of normalized plane branches is the sum
over one changed vertex, with the same Taylor branch on each summand. -/
theorem selectedPositionPlaneRetainedSubset_trimmedCoefficient_sub_eq_sum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ l, Fin (f l) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
        (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l k, (dirs l k).length ≤ 2) →
        (∀ l, Nonempty (Fin (f l) ⊕ Fin (src l))) →
        ∀ (keepSource : Fin m → Σ l, Fin (src l)) (hm : m ≤ 1)
          (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation] [∀ l, IsFiniteMeasure (V l).variation]
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (branch : (K.trim dirs hm).Branch),
          (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U l).variation) < ⊤) →
          (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V l).variation) < ⊤) →
          let row Y := K.trimmedCoefficient (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP root dirs keepSource hm Y inputScale orderFactor ζ branch
          row U - row V =
            ∑ a, row (fun l => if l = a then U l - V l else if l < a then U l else V l) := by
  classical
  obtain ⟨B, κ₀, _, hκ₀, hBound⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r m f src β K root dirs hDirs hSlots keepSource hm
    U V _ _ inputScale orderFactor ζ branch hU hV row
  have hR : 0 < R := by dsimp [R]; positivity
  let Y (a l : Fin (r+1)) := if l = a then U l - V l else if l < a then U l else V l
  have hFin (a l : Fin (r+1)) : IsFiniteMeasure (Y a l).variation := by
    unfold Y
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  have hY (a l : Fin (r+1)) : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y a l).variation) < ⊤ := by
    unfold Y
    split
    · refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨hU l, hV l⟩
    · split
      · exact hU l
      · exact hV l
  let coeff := fun X => K.coefficient (nativePositionShellGeometryP D g j)
    root dirs keepSource X inputScale orderFactor
  have hMass (X : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
      (hX : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(X l).variation) < ⊤) :
      IsFiniteMeasure (coeff X).variation ∧
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(coeff X).variation) < ⊤ := by
    have h := hBound i g j hz κ hκ.le hcap K root dirs hDirs hSlots keepSource X inputScale orderFactor hX
    exact ⟨h.1, h.2.trans_lt (by
      apply ENNReal.mul_lt_top (ENNReal.prod_lt_top fun l _ => hX l)
      apply ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top) ENNReal.ofReal_lt_top)⟩
  have hCoeff : coeff U - coeff V = ∑ a, coeff (Y a) :=
    selectedPositionPlaneRetainedSubset_coefficient_sub_eq_sum P i g j hz K root dirs hDirs hSlots
      keepSource U V inputScale orderFactor
  have := (hMass U hU).1
  have := (hMass V hV).1
  dsimp only [row, NativePositionRetainedSubset.trimmedCoefficient]
  change _ • (K.trim dirs hm).measure nativePositionTrimGeometryP (coeff U) branch -
    _ • (K.trim dirs hm).measure nativePositionTrimGeometryP (coeff V) branch =
      ∑ a, (ζ⁻¹ ^ (K.degree / 2)) • (K.trim dirs hm).measure nativePositionTrimGeometryP (coeff (Y a)) branch
  rw [← smul_sub, ← (K.trim dirs hm).plane_measure_sub_of_weighted R κ hR hκ _ _
    (hMass U hU).2 (hMass V hV).2 branch, hCoeff,
    positionPlaneMeasure_finsetSum_of_weighted _ R κ hR hκ _ _
      (fun a _ => (hMass (Y a) (hY a)).1) (fun a _ => (hMass (Y a) (hY a)).2) branch,
    Finset.smul_sum]

end TiltedIsing.Impl.Reference.Packet7R1
