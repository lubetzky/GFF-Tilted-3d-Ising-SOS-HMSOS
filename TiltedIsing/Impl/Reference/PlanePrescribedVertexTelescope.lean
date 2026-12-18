-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import all TiltedIsing.Impl.Reference.PositionPlaneTrimmedTelescope
import TiltedIsing.Impl.Reference.PositionRowContactLimit
import Mathlib.Tactic

/-! # Signed vertex telescoping with prescribed plane ratios -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed vertex telescope for a placed history holds for any guarded
prescribed ratio. All replacements use the same retained-position map. -/
theorem selectedPositionPlanePlacedHistoryAtRatio_sub_eq_sum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (z : ℂ) (hg : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/4)
    (hz : ‖z‖ ≤ 1/4)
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
    (factor : ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hU : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(U l).variation) < ⊤)
    (hV : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(V l).variation) < ⊤) :
    let row (Y : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
      nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio (packet7C3SelectedChart P i) j z)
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
    (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (u p) (v p) d e) H.1.val H.2.val
  obtain ⟨κ₀, hκ₀, hBound⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient P
  have hWin (W : ∀ l, VectorMeasure (X l) ℂ)
      (hW : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(W l).variation) < ⊤) (l) :
      (∫⁻ x, referencePlanar_steinerWeight 0 (R • x) ∂(W l).variation) < ⊤ := by
    have := hSlots l
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_zero_le hκ (R • x)).trans_lt (hW l)
  have hInt (W : ∀ l, VectorMeasure (X l) ℂ) [∀ l, IsFiniteMeasure (W l).variation]
      (hW : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(W l).variation) < ⊤) :
      Integrable density ((referenceUV_coefficientProduct W).variation.prod vol) :=
    (hBound i g j z hg hz 0 le_rfl hκ₀.le A pick hb hw H root χ ψ dirs hDirs hSlots keepSource anchor
      W factor (hWin W hW)).2.1
  have hMeas : Measurable density :=
    measurable_const.mul (hBound i g j z hg hz 0 le_rfl hκ₀.le A pick hb hw H root χ ψ dirs hDirs hSlots
      keepSource anchor U factor (hWin U hU)).1
  have hPlaced : Measurable placed := nativePositionHistoryPlacement_measurable A pick H root
  have hPos (l : Σ i, Fin (f i)) : Measurable (fun p : (∀ l, X l) × Y => pos p l) :=
    (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp ((measurable_pi_apply l.1).comp hPlaced)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hPos (pick (.inr (.inr l)))
    | inr l =>
      let a := keepSource l
      exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
        ((measurable_pi_apply a.1).comp hPlaced)
  have hKeep : Measurable keep := (referenceUV_reanchor_measurable anchor).comp hOut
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
  have hMixed (a l : Fin (r+1)) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(M a l).variation) < ⊤ := by
    unfold M
    split
    · refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨hU l, hV l⟩
    · split
      · exact hU l
      · exact hV l
  simp only [hRow]
  exact pinnedHistoryPushforward_product_sub_eq_sum_of_integrable
    U V vol density hMeas keep hKeep (hInt U hU) (hInt V hV) (fun a => hInt (M a) (hMixed a))

/-- Contracting a fixed retained subset preserves the signed vertex
telescope with the prescribed plane covariance and native logarithm factor. -/
theorem selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (z : ℂ) (hg : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/4)
    (hz : ‖z‖ ≤ 1/4)
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ l, Fin (f l) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (hDirs : ∀ l k, (dirs l k).length ≤ 2)
    (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin (src l)))
    (keepSource : Fin m → Σ l, Fin (src l))
    (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] [∀ l, IsFiniteMeasure (V l).variation]
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hU : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(U l).variation) < ⊤)
    (hV : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(V l).variation) < ⊤) :
    let row (Y : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
      K.coefficient (nativePositionShellGeometryPAtRatio (packet7C3SelectedChart P i) j z)
        root dirs keepSource Y inputScale orderFactor
    row U - row V =
      ∑ a, row (fun l => if l = a then U l - V l else if l < a then U l else V l) := by
  classical
  intro row
  dsimp only [row, NativePositionRetainedSubset.coefficient]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  exact selectedPositionPlanePlacedHistoryAtRatio_sub_eq_sum
    P i g j z hg hz K.occurrences K.pick rfl rfl H root _ _ dirs hDirs hSlots keepSource _ U V _ κ hκ hU hV

/-- A fixed outgoing normalization and the plane Taylor trim preserve the
signed vertex telescope at every guarded prescribed ratio. -/
theorem selectedPositionPlaneRetainedSubset_trimmedCoefficientAtRatio_sub_eq_sum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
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
          let row Y := K.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j z)
            nativePositionTrimGeometryP root dirs keepSource hm Y inputScale orderFactor ζ branch
          row U - row V =
            ∑ a, row (fun l => if l = a then U l - V l else if l < a then U l else V l) := by
  classical
  obtain ⟨κ₀, hκ₀, hBound⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r m f src β K root dirs hDirs hSlots keepSource hm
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
  let coeff := fun X => K.coefficient (nativePositionShellGeometryPAtRatio D j z)
    root dirs keepSource X inputScale orderFactor
  have hMass (X : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
      (hX : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(X l).variation) < ⊤) :
      IsFiniteMeasure (coeff X).variation ∧
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(coeff X).variation) < ⊤ := by
    have h := hBound i g j z hg hz κ hκ.le hcap K root dirs hDirs hSlots keepSource X inputScale orderFactor hX
    let : Nonempty (Fin K.degree ⊕ Fin m) := ⟨.inl ⟨0, K.degree_pos⟩⟩
    refine ⟨⟨?_⟩, h⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt h
  have hCoeff : coeff U - coeff V = ∑ a, coeff (Y a) :=
    selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum P i g j z hg hz K root dirs hDirs hSlots
      keepSource U V inputScale orderFactor κ hκ.le hU hV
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
