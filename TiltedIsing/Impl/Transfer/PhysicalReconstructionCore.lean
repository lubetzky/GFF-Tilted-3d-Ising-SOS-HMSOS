-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionConditioning

import Mathlib.Tactic

/-!
# Finite-window decoding in physical reconstruction

The finite-patch step of the proof of Lemma 6.15 [`lem:physical-reconstruction`]. This module follows: the theorem is generic in the finite-window
decoding interface. `WindowDecoder` records a countable clopen cylinder family covering almost
every conditioned configuration. On each cylinder the limit decoder and every sufficiently
large finite-volume decoder have one common value; the threshold can depend on the cylinder.
These cylinders encode the finite diagonal patch and defect data described at §6.3.1 [`sec:hmsos-reconstruction`].
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Transfer

/-- The source decoder for a single finite physical window. The countable clopen cylinders encode
the finite diagonal patch and defect data that determine the window. Their union has full limit
measure, and each cylinder has its own large-volume threshold (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
structure WindowDecoder
    (Diagonal Physical Window : Type*)
    [MeasurableSpace Diagonal] [TopologicalSpace Diagonal]
    [MeasurableSpace Physical] [TopologicalSpace Physical]
    [MeasurableSpace Window] [TopologicalSpace Window]
    (diagonalLaw : ℕ → ProbabilityMeasure Diagonal)
    (limitLaw : ProbabilityMeasure Diagonal)
    (physicalLaw : ℕ → ProbabilityMeasure Physical) where
  decode : Diagonal → Window
  decodeMeasurable : Measurable decode
  observe : Physical → Window
  observeContinuous : Continuous observe
  finiteVolumeDecode : ℕ → Diagonal → Window
  finiteVolumeDecodeMeasurable : ∀ n, Measurable (finiteVolumeDecode n)
  finiteVolumeRepresentation : ∀ n,
    (physicalLaw n).map observe = (diagonalLaw n).map (finiteVolumeDecode n)
  patchCylinder : ℕ → Set Diagonal
  patchCylinderClopen : ∀ j, IsClopen (patchCylinder j)
  patchValue : ℕ → Window
  decodeOnPatch : ∀ j x, x ∈ patchCylinder j → decode x = patchValue j
  patchCover : ∀ᵐ x ∂(limitLaw : Measure Diagonal), ∃ j, x ∈ patchCylinder j
  patchThreshold : ℕ → ℕ
  patchAgreement : ∀ j n, patchThreshold j ≤ n → ∀ x, x ∈ patchCylinder j →
    finiteVolumeDecode n x = patchValue j
  diagonalTranslate : ℤ × ℤ → Diagonal → Diagonal
  physicalReroot : ℤ × ℤ → Window → Window
  physicalRerootContinuous : ∀ v, Continuous (physicalReroot v)
  translationCovariant : ∀ v x, decode (diagonalTranslate v x) =
    physicalReroot v (decode x)

private noncomputable def patchCell
    {Diagonal Physical Window : Type*}
    [MeasurableSpace Diagonal] [TopologicalSpace Diagonal]
    [MeasurableSpace Physical] [TopologicalSpace Physical]
    [MeasurableSpace Window] [TopologicalSpace Window]
    {diagonalLaw : ℕ → ProbabilityMeasure Diagonal}
    {limitLaw : ProbabilityMeasure Diagonal}
    {physicalLaw : ℕ → ProbabilityMeasure Physical}
    (D : WindowDecoder Diagonal Physical Window diagonalLaw limitLaw physicalLaw)
    (G : Set Window) (j : ℕ) : Set Diagonal := by
  classical
  exact if D.patchValue j ∈ G then D.patchCylinder j else ∅

private def patchPrefix
    {Diagonal Physical Window : Type*}
    [MeasurableSpace Diagonal] [TopologicalSpace Diagonal]
    [MeasurableSpace Physical] [TopologicalSpace Physical]
    [MeasurableSpace Window] [TopologicalSpace Window]
    {diagonalLaw : ℕ → ProbabilityMeasure Diagonal}
    {limitLaw : ProbabilityMeasure Diagonal}
    {physicalLaw : ℕ → ProbabilityMeasure Physical}
    (D : WindowDecoder Diagonal Physical Window diagonalLaw limitLaw physicalLaw)
    (G : Set Window) (m : ℕ) : Set Diagonal :=
  Set.accumulate (patchCell D G) m

private theorem patchPrefix_isClopen
    {Diagonal Physical Window : Type*}
    [MeasurableSpace Diagonal] [TopologicalSpace Diagonal]
    [MeasurableSpace Physical] [TopologicalSpace Physical]
    [MeasurableSpace Window] [TopologicalSpace Window]
    {diagonalLaw : ℕ → ProbabilityMeasure Diagonal}
    {limitLaw : ProbabilityMeasure Diagonal}
    {physicalLaw : ℕ → ProbabilityMeasure Physical}
    (D : WindowDecoder Diagonal Physical Window diagonalLaw limitLaw physicalLaw)
    (G : Set Window) (m : ℕ) : IsClopen (patchPrefix D G m) := by
  classical
  have hrepr : patchPrefix D G m =
      ⋃ j ∈ Finset.range (m + 1), patchCell D G j := by
    ext x
    simp [patchPrefix, Set.accumulate, Finset.mem_range]
  rw [hrepr]
  apply isClopen_biUnion_finset
  intro j hj
  by_cases h : D.patchValue j ∈ G
  · simpa [patchCell, h] using D.patchCylinderClopen j
  · simpa [patchCell, h] using (isClopen_empty : IsClopen (∅ : Set Diagonal))

private theorem tendsto_measure_clopen_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [Nonempty Ω] {μs : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) (A : Set Ω) (hA : IsClopen A) :
    Tendsto (fun n => μs n A) atTop (𝓝 (μ A)) := by
  have hfinite :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hμ
  have htest :=
    (FiniteMeasure.tendsto_iff_forall_toWeakDualBCNN_tendsto.mp hfinite)
      (clopenIndicatorNN A hA)
  change Tendsto
    (fun n => (μs n).toFiniteMeasure.testAgainstNN (clopenIndicatorNN A hA)) atTop
    (𝓝 (μ.toFiniteMeasure.testAgainstNN (clopenIndicatorNN A hA))) at htest
  have hindicator (ν : ProbabilityMeasure Ω) :
      ν.toFiniteMeasure.testAgainstNN (clopenIndicatorNN A hA) = ν A := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.testAgainstNN_coe_eq]
    change ∫⁻ x, ((A.indicator (fun _ => (1 : NNReal))) x : ENNReal)
      ∂((ν.toFiniteMeasure : Measure Ω)) = _
    have hfun : (fun x : Ω =>
        ((A.indicator (fun _ => (1 : NNReal)) x : NNReal) : ENNReal)) =
        A.indicator (fun _ => (1 : ENNReal)) := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    change (∫⁻ x, (fun x : Ω =>
      ((A.indicator (fun _ => (1 : NNReal)) x : NNReal) : ENNReal)) x
      ∂((ν.toFiniteMeasure : Measure Ω))) = _
    rw [hfun]
    rw [MeasureTheory.lintegral_indicator (IsOpen.measurableSet hA.2)]
    rw [MeasureTheory.setLIntegral_one]
    simp [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  have hconv := htest.congr'
    (Filter.Eventually.of_forall fun n => hindicator (μs n))
  simpa only [hindicator] using hconv

/-- Conditional helper: once the diagonal laws in the finite-window decoder are the laws
conditioned on `A₃(o)`, weak local convergence, almost-sure exhaustion by finite clopen patches,
and patch-dependent large-volume agreement imply convergence of the decoded physical window.
This proves the exhaustion step in `lem:physical-reconstruction#finite-patch-limit`,
the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/
theorem physical_reconstruction_finite_patch_limit_of_conditioned_local_convergence
    {Diagonal Physical Window : Type*}
    [MeasurableSpace Diagonal] [TopologicalSpace Diagonal] [OpensMeasurableSpace Diagonal]
    [Nonempty Diagonal]
    [MeasurableSpace Physical] [TopologicalSpace Physical] [OpensMeasurableSpace Physical]
    [MeasurableSpace Window] [TopologicalSpace Window] [OpensMeasurableSpace Window]
    (diagonalLaw : ℕ → ProbabilityMeasure Diagonal)
    (limitLaw : ProbabilityMeasure Diagonal)
    (physicalLaw : ℕ → ProbabilityMeasure Physical)
    (D : WindowDecoder Diagonal Physical Window diagonalLaw limitLaw physicalLaw)
    (hlocal : Tendsto diagonalLaw atTop (𝓝 limitLaw)) :
    Tendsto (fun n => (physicalLaw n).map D.observe) atTop
      (𝓝 (limitLaw.map D.decode)) := by
  have hdecoded : Tendsto
      (fun n => (diagonalLaw n).map (D.finiteVolumeDecode n)) atTop
      (𝓝 (limitLaw.map D.decode)) := by
    apply tendsto_of_forall_isOpen_le_liminf
    intro G hG
    have hpatchUnion :
        D.decode ⁻¹' G =ᵐ[(limitLaw : Measure Diagonal)] ⋃ j, patchCell D G j := by
      filter_upwards [D.patchCover] with x hx
      obtain ⟨j, hj⟩ := hx
      apply propext
      constructor
      · intro hxG
        have hv : D.patchValue j ∈ G := by
          simpa [D.decodeOnPatch j x hj] using hxG
        exact Set.mem_iUnion.mpr ⟨j, by simp [patchCell, hv, hj]⟩
      · intro hxG
        obtain ⟨j, hjG⟩ := Set.mem_iUnion.mp hxG
        by_cases hv : D.patchValue j ∈ G
        · have hj' : x ∈ D.patchCylinder j := by
            simpa [patchCell, hv] using hjG
          change D.decode x ∈ G
          rw [D.decodeOnPatch j x hj']
          exact hv
        · simp [patchCell, hv] at hjG
    have hdecomp : limitLaw (D.decode ⁻¹' G) =
        atTop.liminf (fun m => limitLaw (patchPrefix D G m)) := by
      have hcover : Tendsto (fun m => limitLaw (patchPrefix D G m)) atTop
          (𝓝 (limitLaw (⋃ j, patchCell D G j))) :=
        ProbabilityMeasure.tendsto_measure_iUnion_accumulate
      have hmeasure : limitLaw (D.decode ⁻¹' G) =
          limitLaw (⋃ j, patchCell D G j) := by
        apply ENNReal.coe_injective
        simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
          (measure_congr hpatchUnion)
      rw [Tendsto.liminf_eq hcover]
      exact hmeasure
    have hprefix_bound (m : ℕ) :
        limitLaw (patchPrefix D G m) ≤
          atTop.liminf (fun n => diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G)) := by
      let J := Finset.range (m + 1)
      have hJ : J.Nonempty := by simp [J]
      let N := J.sup' hJ D.patchThreshold
      have hN (j : ℕ) (hjm : j ≤ m) : D.patchThreshold j ≤ N := by
        apply Finset.le_sup'
        simp [J]
        omega
      have hstable : ∀ᶠ n : ℕ in atTop, ∀ x ∈ patchPrefix D G m,
          D.finiteVolumeDecode n x ∈ G := by
        refine Filter.eventually_atTop.2 ⟨N, ?_⟩
        intro n hn x hx
        rcases Set.mem_accumulate.mp hx with ⟨j, hjm, hjcell⟩
        by_cases hv : D.patchValue j ∈ G
        · have hj : x ∈ D.patchCylinder j := by
            simpa [patchCell, hv] using hjcell
          have hnpatch := D.patchAgreement j n (le_trans (hN j hjm) hn) x hj
          simpa [hnpatch] using hv
        · simp [patchCell, hv] at hjcell
      have hsubset : ∀ᶠ n : ℕ in atTop,
          diagonalLaw n (patchPrefix D G m) ≤
            diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G) := by
        filter_upwards [hstable] with n hn
        exact ProbabilityMeasure.apply_mono (diagonalLaw n) hn
      have hconv := tendsto_measure_clopen_of_tendsto hlocal
        (patchPrefix D G m) (patchPrefix_isClopen D G m)
      calc
        limitLaw (patchPrefix D G m) =
            atTop.liminf (fun n => diagonalLaw n (patchPrefix D G m)) :=
          (Tendsto.liminf_eq hconv).symm
        _ ≤ atTop.liminf (fun n =>
            diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G)) :=
          Filter.liminf_le_liminf hsubset (by isBoundedDefault)
            (Filter.IsCoboundedUnder.of_frequently_le (a := (1 : NNReal)) <|
              .of_forall fun n => ProbabilityMeasure.apply_le_one (diagonalLaw n)
                (D.finiteVolumeDecode n ⁻¹' G))
    have hsource_bound : limitLaw (D.decode ⁻¹' G) ≤
        atTop.liminf (fun n => diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G)) := by
      rw [hdecomp]
      have hinner_le_one :
          atTop.liminf (fun n => diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G)) ≤ 1 := by
        apply Filter.liminf_le_of_le
        · exact (by isBoundedDefault)
        · intro b hb
          obtain ⟨n, hbn, hprob⟩ := (hb.and
            (Filter.Eventually.of_forall fun n =>
              ProbabilityMeasure.apply_le_one (diagonalLaw n)
                (D.finiteVolumeDecode n ⁻¹' G))).exists
          exact hbn.trans hprob
      calc
        atTop.liminf (fun m => limitLaw (patchPrefix D G m)) ≤
            atTop.liminf (fun _ : ℕ =>
              atTop.liminf (fun n => diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G))) :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hprefix_bound)
            (by isBoundedDefault)
            (Filter.IsCoboundedUnder.of_frequently_le (a := (1 : NNReal)) <|
              .of_forall fun _ => hinner_le_one)
        _ = atTop.liminf (fun n =>
            diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G)) := by simp
    have hmap_limit : (limitLaw.map D.decode) G = limitLaw (D.decode ⁻¹' G) :=
      ProbabilityMeasure.map_apply_of_aemeasurable limitLaw
        D.decodeMeasurable.aemeasurable hG.measurableSet
    have hmap_n (n : ℕ) :
        ((diagonalLaw n).map (D.finiteVolumeDecode n)) G =
          diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G) :=
      ProbabilityMeasure.map_apply_of_aemeasurable (diagonalLaw n)
        (D.finiteVolumeDecodeMeasurable n).aemeasurable hG.measurableSet
    rw [hmap_limit]
    have hmap_seq :
        (fun n => ((diagonalLaw n).map (D.finiteVolumeDecode n)) G) =
          fun n => diagonalLaw n (D.finiteVolumeDecode n ⁻¹' G) := by
      funext n
      exact hmap_n n
    rw [hmap_seq]
    exact hsource_bound
  exact hdecoded.congr' (Filter.Eventually.of_forall fun n =>
    (D.finiteVolumeRepresentation n).symm)

/-- Translation covariance carries the finite-window convergence along every fixed common
rerooting (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem physical_reconstruction_finite_patch_limit_rerooted
    {Diagonal Physical Window : Type*}
    [MeasurableSpace Diagonal] [TopologicalSpace Diagonal] [OpensMeasurableSpace Diagonal]
    [Nonempty Diagonal]
    [MeasurableSpace Physical] [TopologicalSpace Physical] [OpensMeasurableSpace Physical]
    [MeasurableSpace Window] [TopologicalSpace Window] [BorelSpace Window]
    (diagonalLaw : ℕ → ProbabilityMeasure Diagonal)
    (limitLaw : ProbabilityMeasure Diagonal)
    (physicalLaw : ℕ → ProbabilityMeasure Physical)
    (D : WindowDecoder Diagonal Physical Window diagonalLaw limitLaw physicalLaw)
    (v : ℤ × ℤ)
    (hlocal : Tendsto diagonalLaw atTop (𝓝 limitLaw)) :
    Tendsto (fun n => (physicalLaw n).map (D.physicalReroot v ∘ D.observe)) atTop
      (𝓝 ((limitLaw.map D.decode).map (D.physicalReroot v))) := by
  have hmain := physical_reconstruction_finite_patch_limit_of_conditioned_local_convergence
    diagonalLaw limitLaw
    physicalLaw D hlocal
  have hcont : Continuous (D.physicalReroot v) := D.physicalRerootContinuous v
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => (physicalLaw n).map D.observe) (limitLaw.map D.decode) hmain hcont
  have heq (n : ℕ) :
      ((physicalLaw n).map (D.physicalReroot v ∘ D.observe)) =
        ((physicalLaw n).map D.observe).map (D.physicalReroot v) := by
    apply Subtype.ext
    change ((physicalLaw n).toMeasure.map (D.physicalReroot v ∘ D.observe)) =
      ((physicalLaw n).toMeasure.map D.observe).map (D.physicalReroot v)
    rw [Measure.map_map hcont.measurable D.observeContinuous.measurable]
  exact hmap.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)

/-! ### Conditional helper — finite-window pushforward convergence

Lean statement, verbatim:

```lean
theorem physical_reconstruction_finite_patch_limit_of_conditioned_local_convergence
    {Diagonal Physical Window : Type*}
    [MeasurableSpace Diagonal] [TopologicalSpace Diagonal] [OpensMeasurableSpace Diagonal]
    [Nonempty Diagonal]
    [MeasurableSpace Physical] [TopologicalSpace Physical] [OpensMeasurableSpace Physical]
    [MeasurableSpace Window] [TopologicalSpace Window] [OpensMeasurableSpace Window]
    (diagonalLaw : ℕ → ProbabilityMeasure Diagonal)
    (limitLaw : ProbabilityMeasure Diagonal)
    (physicalLaw : ℕ → ProbabilityMeasure Physical)
    (D : WindowDecoder Diagonal Physical Window diagonalLaw limitLaw physicalLaw)
    (hlocal : Tendsto diagonalLaw atTop (𝓝 limitLaw)) :
    Tendsto (fun n => (physicalLaw n).map D.observe) atTop
      (𝓝 (limitLaw.map D.decode))
```

- Diagonal laws and local convergence: `diagonalLaw`, `limitLaw`, `hlocal`.
- Conditioning on `A₃(o)` and the common lift are represented by taking these as the already
  conditioned diagonal laws, as in the source's finite-patch argument in the proof of Lemma 6.15 [`lem:physical-reconstruction`].
- Finite-window decoding from countable patch and defect data: `D.decode` and `D.decodeMeasurable`.
- Countable patch exhaustion: `D.patchCylinder`, `D.patchCylinderClopen`, and `D.patchCover`.
- The decoded value on each patch: `D.patchValue` and `D.decodeOnPatch`.
- Per-patch finite-volume agreement: `D.patchThreshold` and `D.patchAgreement`.
- The finite-volume physical law is represented by its decoder: `D.finiteVolumeDecode` and
  `D.finiteVolumeRepresentation`.
- Translation covariance under common rerooting is recorded as `D.translationCovariant`; the
  fixed-reroot convergence helper uses `D.physicalReroot` and its continuity.
- Convergence of the physical window law to the decoded conditioned limit: the conclusion.
- Integer rerooting: `physical_reconstruction_finite_patch_limit_rerooted`.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

end TiltedIsing.Impl.Transfer

end
