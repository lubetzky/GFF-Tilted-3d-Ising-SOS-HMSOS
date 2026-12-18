-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedContactRead
import TiltedIsing.Impl.Reference.PositionContactVariation
import Mathlib.Tactic
import TiltedIsing.Impl.Reference.ContinuumReceivingMeasureSum

/-! # Signed ordinary contacts of a weighted plane fibre -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed undivided quartic and quadratic plane contacts commute
with the sum of the rows of a fibre with finite total Steiner variation.
For slopes the weighted tail controls the displacement in the contact. -/
private theorem nativePositionOrdinaryPlaneContact_hasSum_of_weightedFibre
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs)
    (R κ : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1) (hκ : 0 < κ) (hf : 0 < f)
    (β : Fin f → Bool × Bool)
    (μ : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hμ : (∑' n, (μ n).variation univ) ≠ ⊤)
    (hMass : (∑' n, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(μ n).variation) < ⊤)
    (lab : NativePositionLocalLabel 0)
    (hLab : lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2) :
    nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 0 lab = 0 ∧
    HasSum (fun n => nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 (μ n) lab)
      (nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1
        (referenceUV_sumCoefficients μ hμ) lab) := by
  let X := (Fin f ⊕ Fin 0) → ℝ × ℝ
  let M := VectorMeasure X ℂ
  let w (y : X) := referencePlanar_steinerWeight κ (R • y)
  let mass (ν : M) := ∫⁻ y, w y ∂ν.variation
  let read (ν : M) := nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 ν lab
  let ν := referenceUV_sumCoefficients μ hμ
  let partialSum (N : ℕ) := ∑ n ∈ Finset.range N, μ n
  let : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0,hf⟩⟩
  have hFinite (Y : M) (hY : mass Y < ⊤) : IsFiniteMeasure Y.variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y))).trans_lt hY
  have hZero : mass (0 : M) = 0 := by simp [mass]
  have hZeroFin : mass (0 : M) < ⊤ := by rw [hZero]; exact ENNReal.zero_lt_top
  have hMassX (n : ℕ) : mass (μ n) < ⊤ := (ENNReal.le_tsum n).trans_lt hMass
  have hν : mass ν < ⊤ := by
    refine ((lintegral_mono' (referenceUV_sumCoefficients_variation_le μ hμ) le_rfl).trans_eq ?_).trans_lt hMass
    exact lintegral_sum_measure _ _
  have hMassAdd (Y Z : M) (hY : mass Y < ⊤) (hZ : mass Z < ⊤) : mass (Y+Z) < ⊤ :=
    ((lintegral_mono' (VectorMeasure.variation_add_le (μ := Y) (ν := Z)) le_rfl).trans_eq
      (lintegral_add_measure _ _ _)).trans_lt (ENNReal.add_lt_top.mpr ⟨hY,hZ⟩)
  have hPrefix (N : ℕ) : mass (partialSum N) < ⊤ := by
    induction N with
    | zero => simpa only [partialSum, Finset.range_zero, Finset.sum_empty,hZero] using ENNReal.zero_lt_top
    | succ N ih =>
      simp only [partialSum, Finset.sum_range_succ]
      exact hMassAdd _ _ ih (hMassX N)
  have hAdd (Y Z : M) (hY : mass Y < ⊤) (hZ : mass Z < ⊤) :
      read (Y+Z) = read Y + read Z := by
    let T (n : ℕ) : {T : ℝ // 0 < T} := ⟨referencePlanar_side n, referencePlanar_side_pos n⟩
    let readT (n : ℕ) (Y : M) :=
      let : Fact (0 < (T n).val) := ⟨(T n).property⟩
      let : Fact (0 < R*(T n).val) := ⟨mul_pos hR (T n).property⟩
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT (T n).val R hR) β 1 Y lab
    have hLimit (V : M) (hV : mass V < ⊤) :
        Tendsto (fun n => readT n V) atTop (𝓝 (read V)) := by
      let : IsFiniteMeasure V.variation := hFinite V hV
      exact nativePositionOrdinaryCarryContact_tendsto trim T referencePlanar_side_tendsto
        hR hκ.le V hV β 1 lab
    refine tendsto_nhds_unique (hLimit _ (hMassAdd Y Z hY hZ)) (((hLimit Y hY).add (hLimit Z hZ)).congr fun n => ?_)
    let : Fact (0 < (T n).val) := ⟨(T n).property⟩
    let : Fact (0 < R*(T n).val) := ⟨mul_pos hR (T n).property⟩
    let : IsFiniteMeasure (Y+Z).variation := hFinite (Y+Z) (hMassAdd Y Z hY hZ)
    let : IsFiniteMeasure Z.variation := hFinite Z hZ
    have hSub : readT n ((Y+Z)-Z) = readT n (Y+Z)-readT n Z :=
      nativePositionContactAmplitudeT_sub trim (T n).val R hR β 1 (Y+Z) Z lab
    rw [add_sub_cancel_right] at hSub
    exact (sub_eq_iff_eq_add.mp hSub.symm).symm
  have hReadZero : read 0 = 0 := by
    have h := hAdd 0 0 hZeroFin hZeroFin
    rw [add_zero] at h
    linear_combination -h
  have hReadPrefix (N : ℕ) : read (partialSum N) = ∑ n ∈ Finset.range N, read (μ n) := by
    induction N with
    | zero => simpa only [partialSum, Finset.range_zero, Finset.sum_empty] using hReadZero
    | succ N ih =>
      simp only [partialSum, Finset.sum_range_succ]
      exact (hAdd (partialSum N) (μ N) (hPrefix N) (hMassX N)).trans (congrArg (· + read (μ N)) ih)
  obtain ⟨C, hC, hBound⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Y Z : M),
      mass Y < ⊤ → mass Z < ⊤ → ‖read Y - read Z‖ₑ ≤ C * mass (Y-Z) := by
    let cost := ENNReal.ofReal ((1 * Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
    rcases hLab with rfl | hl
    · refine ⟨(24 * ENNReal.ofReal ((1^4 * R^2)⁻¹))*cost, by finiteness, ?_⟩
      intro Y Z hY hZ
      let : IsFiniteMeasure Y.variation := hFinite Y hY
      let : IsFiniteMeasure Z.variation := hFinite Z hZ
      rw [mul_assoc]
      exact (nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass
        trim R κ 1 hR hR₁ hκ one_pos hf β Y Z hY hZ).1
    · refine ⟨(72 * ENNReal.ofReal ((1^2 * R^2)⁻¹))*cost, by finiteness, ?_⟩
      intro Y Z hY hZ
      let : IsFiniteMeasure Y.variation := hFinite Y hY
      let : IsFiniteMeasure Z.variation := hFinite Z hZ
      rw [mul_assoc]
      exact (nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass
        trim R κ 1 hR hR₁ hκ one_pos hf β Y Z hY hZ).2 lab hl
  have hSummable : Summable (fun n => read (μ n)) := Summable.of_enorm (by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hMass.ne) ?_
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    simpa only [hReadZero, sub_zero] using hBound (μ n) 0 (hMassX n) hZeroFin)
  refine ⟨hReadZero, ?_⟩
  apply (hSummable.hasSum_iff_tendsto_nat).2
  suffices h : Tendsto (fun N => read (partialSum N)) atTop (𝓝 (read ν)) by
    exact h.congr hReadPrefix
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_enorm_tendsto_zero]
  have hTail (N : ℕ) : ‖read (partialSum N) - read ν‖ₑ ≤ C * ∑' n, mass (μ (n + N)) := by
    refine (hBound _ _ (hPrefix N) hν).trans (mul_le_mul' le_rfl ?_)
    unfold mass
    rw [← VectorMeasure.variation_neg, neg_sub]
    exact receivingMeasureSum_weighted_tail_le μ hμ w N
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => zero_le) hTail
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_sum_nat_add (fun n => mass (μ n)) hMass.ne) (Or.inr hC)

/-- On a countable fibre the undivided signed plane contact of the
setwise sum is the signed sum of the contacts of its rows. -/
theorem nativePositionOrdinaryPlaneContact_hasSum_of_setwiseFibre
    {I : Type*} [Countable I] {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs)
    (R κ : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1) (hκ : 0 < κ) (hf : 0 < f)
    (β : Fin f → Bool × Bool)
    (row : I → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (v : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hMass : (∑' i, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row i).variation) < ⊤)
    (hSum : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (lab : NativePositionLocalLabel 0)
    (hLab : lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2) :
    HasSum (fun i => nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 (row i) lab)
      (nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 v lab) := by
  classical
  let X := (Fin f ⊕ Fin 0) → ℝ × ℝ
  let : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0,hf⟩⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  let rows : ℕ → VectorMeasure X ℂ := Function.extend e row 0
  have hExtend {Y : Type} [Zero Y] (test : VectorMeasure X ℂ → Y) (hTest : test 0 = 0) :
      (fun n => test (rows n)) = Function.extend e (fun i => test (row i)) 0 := by
    funext n
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i,rfl⟩ := hn
      simp only [rows, he.extend_apply]
    · simp [rows, Function.extend_apply', hn, hTest]
  let mass (u : VectorMeasure X ℂ) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂u.variation
  have hWeighted : (∑' n, mass (rows n)) < ⊤ := by
    rw [hExtend mass (by simp [mass]), ((hasSum_extend_zero he).2 ENNReal.summable.hasSum).tsum_eq]
    exact hMass
  have hfin : (∑' n, (rows n).variation univ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hWeighted.ne
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← lintegral_one]
    exact lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)
  have hv : referenceUV_sumCoefficients rows hfin = v := by
    ext E hE
    change (∑' n, rows n E) = v E
    rw [hExtend (fun u => u E) (by simp)]
    exact ((hasSum_extend_zero he).2 (hSum E hE)).tsum_eq
  obtain ⟨hZero,hRead⟩ := nativePositionOrdinaryPlaneContact_hasSum_of_weightedFibre
    trim R κ hR hR₁ hκ hf β rows hfin hWeighted lab hLab
  rw [hv, hExtend (fun u => nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 u lab)
    hZero] at hRead
  exact (hasSum_extend_zero he).1 hRead

end TiltedIsing.Impl.Reference.Packet7R1
