-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCutoffIdentification
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitFinitePatchKernel
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnchoringRigidity
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationGlue

/-! # One cutoff kernel for a finite collection of faithful windows -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- Take every subwindow readout of the same planar cutoff sample.
§6.3.1 [`sec:hmsos-reconstruction`]; Lemma 6.7 [`lem:joint-limit`]. -/
def hmsosPlanarRadiusJointKernel (β : ℝ) (φ : PlanarFootprintReference)
    (W : Finset (Finset HexVertex)) (o : HexVertex) (r : ℕ) :
    Measure (W → HmsosCommonMarkedList) :=
  (∑' F, hmsosPlanarRadiusGasWeight β φ o r F)⁻¹ •
    Measure.sum (fun F : HmsosPlanarRadiusGasState φ o r =>
      hmsosPlanarRadiusGasWeight β φ o r F •
        Measure.dirac (fun A : W => Sum.inl (hmsosPlanarRadiusGasObservation φ o r A.val F)))

private theorem radiusJointKernel_probability (β : ℝ) (φ : PlanarFootprintReference)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (hprob : IsProbabilityMeasure (hmsosPlanarRadiusKernel β φ B o r)) :
    IsProbabilityMeasure (hmsosPlanarRadiusJointKernel β φ W o r) := by
  constructor
  have h := hprob.measure_univ
  simpa only [hmsosPlanarRadiusJointKernel, hmsosPlanarRadiusKernel, Measure.smul_apply,
    Measure.sum_apply _ MeasurableSet.univ, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one] using h

/-- A finite patch determines the joint normalized law of all subwindows.
The same weight-preserving bijection works for every window simultaneously. -/
theorem hmsosPlanarRadiusJointKernel_eq_of_radiusPatch
    (β : ℝ) (φ ψ : PlanarFootprintReference)
    (W : Finset (Finset HexVertex)) (o : HexVertex) (r : ℕ)
    (he : hmsosRadiusPatch φ o r = hmsosRadiusPatch ψ o r) :
    hmsosPlanarRadiusJointKernel β φ W o r = hmsosPlanarRadiusJointKernel β ψ W o r := by
  obtain ⟨e, hw, hr⟩ := hmsosPlanarRadiusGas_equiv_of_radiusPatch β φ ψ o r he
  have hread (F : HmsosPlanarRadiusGasState φ o r) :
      (fun A : W => Sum.inl (hmsosPlanarRadiusGasObservation φ o r A.val F) : W → HmsosCommonMarkedList) =
      fun A => Sum.inl (hmsosPlanarRadiusGasObservation ψ o r A.val (e F)) :=
    funext fun A => congrArg Sum.inl (hr A.val F)
  unfold hmsosPlanarRadiusJointKernel
  have hZ := e.tsum_eq (hmsosPlanarRadiusGasWeight β ψ o r)
  rw [show (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) =
    ∑' F, hmsosPlanarRadiusGasWeight β ψ o r F by simpa only [hw] using hZ]
  congr 1
  ext E hE
  simp only [Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul, hw, hread]
  exact e.tsum_eq (fun F => hmsosPlanarRadiusGasWeight β ψ o r F *
    Measure.dirac (fun A : W => Sum.inl (hmsosPlanarRadiusGasObservation ψ o r A.val F)) E)

private def readSubwindows (φ : PlanarFootprintReference)
    (W : Finset (Finset HexVertex)) (L : HmsosPlanarCommonList) : W → HmsosCommonMarkedList :=
  let F := if h : ∃ F : Finset HmsosPlanarDefectMark,
    (∀ d ∈ F, HmsosPlanarMarkAdmissible φ d) ∧ Quotient.mk _ F = L
    then h.choose else ∅
  fun A => Sum.inl (Quotient.mk _ (F.filter fun d =>
    ∃ v ∈ A.val, ∃ t ∈ footprintStackPattern φ.spin d.1, v = t.1 ∨ v = t.2))

private theorem readSubwindows_mk (φ : PlanarFootprintReference)
    (W : Finset (Finset HexVertex)) (F : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, HmsosPlanarMarkAdmissible φ d) :
    readSubwindows φ W (Quotient.mk _ F) = fun A =>
      Sum.inl (Quotient.mk _ (F.filter fun d =>
        ∃ v ∈ A.val, ∃ t ∈ footprintStackPattern φ.spin d.1, v = t.1 ∨ v = t.2)) := by
  unfold readSubwindows
  let h : ∃ G : Finset HmsosPlanarDefectMark,
      (∀ d ∈ G, HmsosPlanarMarkAdmissible φ d) ∧
        Quotient.mk hmsosPlanarCommonListSetoid G = Quotient.mk _ F :=
    ⟨F, hF, rfl⟩
  rw [dite_eq_left h,
    hmsosCommonList_eq_of_admissible φ h.choose F h.choose_spec.1 hF h.choose_spec.2]

private theorem planarRadiusJointKernel_eq_map (β : ℝ) (φ : PlanarFootprintReference)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (hWB : ∀ A ∈ W, A ⊆ B) :
    hmsosPlanarRadiusJointKernel β φ W o r =
      (hmsosPlanarRadiusKernel β φ B o r).map (readSubwindows φ W) := by
  have hmap : Measurable (readSubwindows φ W) := by intro E hE; trivial
  unfold hmsosPlanarRadiusJointKernel hmsosPlanarRadiusKernel
  rw [Measure.map_smul _ hmap.aemeasurable, Measure.map_sum hmap.aemeasurable]
  congr 1
  apply congrArg Measure.sum
  funext F
  rw [Measure.map_smul _ hmap.aemeasurable, Measure.map_dirac' hmap]
  apply congrArg (fun x => hmsosPlanarRadiusGasWeight β φ o r F • Measure.dirac x)
  have hp (A D : Finset HexVertex) (hAD : A ⊆ D) (d : HmsosPlanarDefectMark)
      (h : ∃ v ∈ A, ∃ t ∈ footprintStackPattern φ.spin d.1, v = t.1 ∨ v = t.2) :
      ∃ v ∈ D, ∃ t ∈ footprintStackPattern φ.spin d.1, v = t.1 ∨ v = t.2 := by
    obtain ⟨v, hv, t, ht, he⟩ := h
    exact ⟨v, hAD hv, t, ht, he⟩
  change _ = readSubwindows φ W (Quotient.mk _ (F.val.filter _))
  rw [readSubwindows_mk _ _ _ (fun d hd => F.property.1 d (Finset.mem_filter.mp hd).1)]
  funext A
  unfold hmsosPlanarRadiusGasObservation
  congr 2
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro d _
  exact ⟨fun h => ⟨hp A.val B (hWB A.val A.property) d h, h⟩, And.right⟩

/-- The same sheet supplies the faithful cutoff law simultaneously
for a finite collection of subwindows of its union. -/
theorem hmsosCutoffFaithfulJointLaw_eq_of_planarKernel_eq {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex)
    (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hWB : ∀ A ∈ W, A ⊆ B)
    (he : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) B o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ B o r S hβ)
    (hS : ∀ s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
      HmsosObservationSheet ψ s.val B S)
    (hA : ∀ s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
      ∀ A ∈ W, ∃ T : Finset Square, HmsosObservationSheet ψ s.val A T) :
    ((hmsosRadiusTruncatedStatePMF_of_summable β ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r
      ⟨β, le_rfl, hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ hβ⟩).map
      (fun s (A : W) => hmsosFaithfulObservation ψ s.val A.val)).toMeasure =
         hmsosPlanarRadiusJointKernel β (periodicSortingPlanarReference ψ) W o r := by
  let φ := periodicSortingPlanarReference ψ
  rw [planarRadiusJointKernel_eq_map β φ W B o r hWB, he]
  unfold hmsosPulledBackPeriodicRadiusKernel
  rw [PMF.toMeasure_map _ _ (by intro E hE; trivial), PMF.map_comp]
  congr 2
  funext s
  have hl : ∀ d ∈ hmsosEmbeddedPeriodicList ψ s.val
      (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S, HmsosPlanarMarkAdmissible φ d := by
    intro d hd
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
    have hdatum : (⟨D, hmsosIsolatedSpinChange ψ s.val D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂) ∈
        hmsosDefectListRepresentative ψ
          (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) s.val :=
      Finset.mem_image.mpr ⟨D, hD, rfl⟩
    exact hmsosEmbeddedPeriodicMark_admissible ψ s.val s.property.1 D
      (Finset.mem_filter.mp hD).1 B S (hS s _ hdatum).1
  rw [hmsosCutoffFaithfulReadout_eq_of_observationSheets ψ o r s W B S hWB (hS s) (hA s)]
  exact (readSubwindows_mk φ W _ hl).symm

/-- Period-independent Markov kernel on the raw reference patch, for
any finite collection of observation windows. A realized planar
probability law determines its value uniquely. -/
def hmsosRawFiniteTilingJointKernel [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (β : ℝ) (W : Finset (Finset HexVertex)) (o : HexVertex) (r : ℕ) :
    Kernel (hmsosRawRadiusPatchEdges o r → Bool) (W → HmsosCommonMarkedList) :=
  Kernel.ofFunOfCountable fun p =>
    if h : ∃ φ, hmsosRadiusPatch φ o r = hmsosReadRawRadiusPatch o r p ∧
      IsProbabilityMeasure (hmsosPlanarRadiusJointKernel β φ W o r)
    then hmsosPlanarRadiusJointKernel β h.choose W o r
    else Measure.dirac (fun _ => Sum.inl (Quotient.mk _ ∅))

instance hmsosRawFiniteTilingJointKernel_markov
    [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (β : ℝ) (W : Finset (Finset HexVertex)) (o : HexVertex) (r : ℕ) :
    IsMarkovKernel (hmsosRawFiniteTilingJointKernel β W o r) := by
  constructor
  intro p
  unfold hmsosRawFiniteTilingJointKernel Kernel.ofFunOfCountable
  change IsProbabilityMeasure (if h : ∃ φ,
    hmsosRadiusPatch φ o r = hmsosReadRawRadiusPatch o r p ∧
      IsProbabilityMeasure (hmsosPlanarRadiusJointKernel β φ W o r)
    then hmsosPlanarRadiusJointKernel β h.choose W o r else _)
  split_ifs with h
  · exact h.choose_spec.2
  · infer_instance

/-- Evaluating the common joint kernel at an actual period's reference
patch gives the complete faithful cutoff vector on that period. -/
theorem hmsosRawFiniteTilingJointKernel_periodic_eq
    [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex)
    (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hWB : ∀ A ∈ W, A ⊆ B)
    (hprob : IsProbabilityMeasure
      (hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) B o r))
    (he : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) B o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ B o r S hβ)
    (hS : ∀ s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
      HmsosObservationSheet ψ s.val B S)
    (hA : ∀ s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
      ∀ A ∈ W, ∃ T : Finset Square, HmsosObservationSheet ψ s.val A T)
    (x : (HexVertex × HexVertex) → Bool)
    (hx : ∀ e, x e = decide
      ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ (periodicSortingPlanarReference ψ).tiling)) :
    hmsosRawFiniteTilingJointKernel β W o r ((hmsosRawRadiusPatchEdges o r).restrict x) =
      ((hmsosRadiusTruncatedStatePMF_of_summable β ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r
        ⟨β, le_rfl, hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ hβ⟩).map
        (fun s (A : W) => hmsosFaithfulObservation ψ s.val A.val)).toMeasure := by
  let φ := periodicSortingPlanarReference ψ
  rw [hmsosCutoffFaithfulJointLaw_eq_of_planarKernel_eq β ψ W B o r S hβ hWB he hS hA]
  unfold hmsosRawFiniteTilingJointKernel Kernel.ofFunOfCountable
  change (if h : ∃ ρ, hmsosRadiusPatch ρ o r =
      hmsosReadRawRadiusPatch o r ((hmsosRawRadiusPatchEdges o r).restrict x) ∧
      IsProbabilityMeasure (hmsosPlanarRadiusJointKernel β ρ W o r)
    then hmsosPlanarRadiusJointKernel β h.choose W o r else _) = _
  rw [hmsosReadRawRadiusPatch_eq φ o r x hx]
  let h : ∃ ρ, hmsosRadiusPatch ρ o r = hmsosRadiusPatch φ o r ∧
      IsProbabilityMeasure (hmsosPlanarRadiusJointKernel β ρ W o r) :=
    ⟨φ, rfl, radiusJointKernel_probability β φ W B o r hprob⟩
  rw [dite_eq_left h]
  exact hmsosPlanarRadiusJointKernel_eq_of_radiusPatch β _ φ W o r h.choose_spec.1

end
end TiltedIsing.Impl.Transfer
end
