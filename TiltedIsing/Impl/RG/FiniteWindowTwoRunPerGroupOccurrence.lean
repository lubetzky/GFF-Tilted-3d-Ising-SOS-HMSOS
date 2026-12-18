-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunGroupOccurrenceSums
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunLatticeLocalTelescope
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunPlaneLocalTelescope
import TiltedIsing.Impl.Reference.C3QuarticSeedTestPairing
import TiltedIsing.Impl.RG.ReferenceDensityVectorDensityIntegral
import TiltedIsing.Impl.RG.ReferencePlanarCoefficientTransfer
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Height
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
noncomputable section

local notation "P" => ReferenceSamplingPlane
local notation "Colour" => (Fin 2 → Fin 3)
local notation "Occ" => SelectedP180ShapeHistory
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ
private theorem densityForPair {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (v : ComplexMeasure Y) :
    ∃ R : Packet9PlaneMeasure Y, Integrable R.density R.base ∧
      R.base.withDensityᵥ R.density = v ∧ (Countable Y → R.base = Measure.count) := by
  classical
  have hb : ∃ b : Measure Y, SigmaFinite b ∧ v.re.totalVariation ≪ b ∧
      v.im.totalVariation ≪ b ∧ (Countable Y → b = Measure.count) := by
    by_cases h : Countable Y
    · have ac (μ : Measure Y) : μ ≪ Measure.count := by
        intro S hS
        rw [Measure.count_eq_zero_iff.mp hS, measure_empty]
      exact ⟨Measure.count, inferInstance, ac _, ac _, fun _ => rfl⟩
    · exact ⟨v.re.totalVariation + v.im.totalVariation, inferInstance,
        Measure.AbsolutelyContinuous.rfl.add_right _,
        Measure.AbsolutelyContinuous.rfl.add_right' _, fun hy => (h hy).elim⟩
  obtain ⟨b, hb, hr, hi, hc⟩ := hb
  have part (s : SignedMeasure Y) (h : s.totalVariation ≪ b) (S) (hs : MeasurableSet S) :
      (∫ y in S, s.rnDeriv b y ∂b) = s S := by
    have ac : s ≪ᵥ b.toENNRealVectorMeasure := by
      rwa [SignedMeasure.absolutelyContinuous_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    rw [← withDensityᵥ_apply (s.integrable_rnDeriv b) hs, s.withDensityᵥ_rnDeriv_eq b ac]
  refine ⟨⟨b, hb, v.rnDeriv b, ?_⟩, v.integrable_rnDeriv b, ?_, hc⟩
  · have eqf : v.rnDeriv b = fun y =>
        ((v.re.rnDeriv b y : ℝ) : ℂ) + ((v.im.rnDeriv b y : ℝ) : ℂ) * Complex.I :=
        funext fun y => (Complex.re_add_im (v.rnDeriv b y)).symm
    rw [eqf]
    exact (Complex.measurable_ofReal.comp (v.re.measurable_rnDeriv b)).add
      ((Complex.measurable_ofReal.comp (v.im.measurable_rnDeriv b)).mul_const _)
  · change b.withDensityᵥ (v.rnDeriv b) = v
    apply VectorMeasure.ext
    intro S hs
    rw [withDensityᵥ_apply (v.integrable_rnDeriv b) hs]
    apply Complex.ext
    · change RCLike.re (∫ y in S, v.rnDeriv b y ∂b) = (v S).re
      rw [← integral_re (v.integrable_rnDeriv b).integrableOn]
      exact part v.re hr S hs
    · change RCLike.im (∫ y in S, v.rnDeriv b y ∂b) = (v S).im
      rw [← integral_im (v.integrable_rnDeriv b).integrableOn]
      exact part v.im hi S hs

private theorem sumPairMeasures {Y : Type} [MeasurableSpace Y]
    (μ : Occ → ComplexMeasure Y) (hμ : (∑' o, (μ o).variation univ) ≠ ⊤) :
    ∃ M : ComplexMeasure Y, (∀ S, HasSum (fun o => μ o S) (M S)) ∧
      ∀ F : Y → ℂ, Measurable F → (∀ y, ‖F y‖ = 1) →
        HasSum (fun o => ∫ᵛ y, F y ∂[Bmul; μ o]) (∫ᵛ y, F y ∂[Bmul; M]) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Occ
  let ν : ℕ → ComplexMeasure Y := Function.extend e μ (fun _ => 0)
  have hin (o) : ν (e o) = μ o := he.extend_apply _ _ _
  have hout (n) (hn : n ∉ Set.range e) : ν n = 0 := Function.extend_apply' _ _ _ hn
  have hv : (∑' n, (ν n).variation univ) ≠ ⊤ := by
    rw [← he.tsum_eq (f := fun n => (ν n).variation univ) (by
      intro n hn
      by_contra h
      exact hn (by simp [hout n h]))]
    simpa only [hin] using hμ
  refine ⟨referenceUV_sumCoefficients ν hv, ?_, ?_⟩
  · intro S
    have hs : Summable (fun n => ν n S) := Summable.of_enorm
      (ne_top_of_le_ne_top hv (ENNReal.tsum_le_tsum fun n =>
        (VectorMeasure.enorm_measure_le_variation (ν n) S).trans (measure_mono (subset_univ S))))
    have hh := (he.hasSum_iff (f := fun n => ν n S)
      (fun n hn => by simp [hout n hn])).mpr hs.hasSum
    change HasSum _ (∑' n, ν n S)
    simpa only [Function.comp_def, hin] using hh
  · intro F hF h1
    have hm : (∑' n, ∫⁻ y, ‖F y‖ₑ ∂(ν n).variation) ≠ ⊤ := by
      simpa only [← ofReal_norm, h1, ENNReal.ofReal_one, lintegral_one] using hv
    have hh := (he.hasSum_iff (f := fun n => ∫ᵛ y, F y ∂[Bmul; ν n])
      (fun n hn => by simp [hout n hn])).mpr (packet7C3Seed_test_hasSum ν hv F hF hm)
    simpa only [Function.comp_def, hin] using hh

variable {X : Type} [MeasurableSpace X] [AddZeroClass X] {n : ℕ}

/-- Package a finite family of ordered one-offset rows. -/
def p180Groups [MeasurableAdd₂ X] (pos : X → P) (hp : Measurable pos)
    (R : Fin n → Colour → Packet9PlaneMeasure (Fin 1 → X)) : Packet9ScalarGroups 1 X where
  count := n
  row := R
  position := pos
  position_measurable := hp
  massIntegrand_measurable := by
    intro κ s t c
    simp only [packet9ScalarSingletonDiameter]
    have hd := (R t c).measurable_density
    fun_prop
  testIntegrand_measurable := by
    intro a t c
    refine ((R t c).measurable_density.comp measurable_snd).mul ?_
    apply Finset.measurable_prod
    intro i _
    apply (a i (c i)).continuous.measurable.comp
    apply hp.comp
    refine measurable_fst.add ?_
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_const
    | cast i => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_snd

/-- Ordered Fourier readout of one already pushed Taylor measure. -/
def p180Read (pos : X → P) (μ : ComplexMeasure X) (p : P) : ℂ :=
  2 * ∫ᵛ x, packet8ForwardPhase p (pos x) ∂[Bmul; μ]

omit [AddZeroClass X] in
private theorem phaseMeas (pos : X → P) (hp : Measurable pos) (p : P) :
    Measurable (fun x => packet8ForwardPhase p (pos x)) := by
  have hc : Continuous (packet8ForwardPhase p) := by unfold packet8ForwardPhase; fun_prop
  exact hc.measurable.comp hp

/-- The two group obligations from the absolute variation of the individual occurrences. -/
theorem p180Groups_of_variation [MeasurableSingletonClass X] [MeasurableAdd₂ X]
    (pos : X → P) (hp : Measurable pos)
    (μ : Fin n → Occ → Colour → ComplexMeasure X)
    (hm : ∀ t c, (∑' o, (μ t o c).variation univ) ≠ ⊤) :
    ∃ R : Fin n → Colour → Packet9PlaneMeasure (Fin 1 → X),
      let G := p180Groups pos hp R
      (∀ t c, Integrable (G.row t c).density (G.row t c).base) ∧
      (Countable X → ∀ t c, (G.row t c).base = Measure.count) ∧
      (∀ S : Set X, MeasurableSet S → ∀ t c, HasSum (fun o : Occ => μ t o c S)
        (∫ u in packet9ScalarFinOneEquiv X ⁻¹' S, (G.row t c).density u ∂(G.row t c).base)) ∧
      ∀ k t c, HasSum (fun o : Occ => p180Read pos (μ t o c) k) (pairRowFourier G c t k) := by
  let e := packet9ScalarFinOneEquiv X
  choose M hs hf using fun t c => sumPairMeasures (fun o => μ t o c) (hm t c)
  choose R hi hr hc using fun t c => densityForPair ((M t c).map e.symm)
  refine ⟨R, hi, fun _ t c => hc t c inferInstance, ?_, ?_⟩
  · intro S hS t c
    change HasSum _ (∫ u in e ⁻¹' S, (R t c).density u ∂(R t c).base)
    rw [← withDensityᵥ_apply (hi t c) (e.measurable hS), hr t c,
      VectorMeasure.map_apply _ e.symm.measurable (e.measurable hS)]
    simpa only [MeasurableEquiv.symm_preimage_preimage] using hs t c S
  · intro k t c
    let F := fun x => packet8ForwardPhase k (pos x)
    have fm : Measurable F := phaseMeas pos hp k
    have fn (x) : ‖F x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    change HasSum _ (2 * ∫ u, (F ∘ e) u * (R t c).density u ∂(R t c).base)
    rw [← referenceDensity_integral_withDensityVec _ _ (hi t c) _ (fm.comp e.measurable)
      1 (fun u => (fn (e u)).le), hr t c, VectorMeasure.integral_map_equiv]
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    exact (hf t c F fm fn).mul_left 2

/-- Restrict each occurrence to the unique group to which it belongs. -/
def p180Part (τ : Occ → Colour → Fin n) (μ : Occ → Colour → ComplexMeasure X)
    (t : Fin n) (o : Occ) (c : Colour) : ComplexMeasure X :=
  if τ o c = t then μ o c else 0

omit [AddZeroClass X] in
private theorem partitionMass (τ : Occ → Colour → Fin n) (μ : Occ → Colour → ComplexMeasure X)
    (hm : ∀ c, (∑' o, (μ o c).variation univ) ≠ ⊤) (t : Fin n) (c : Colour) :
    (∑' o, (p180Part τ μ t o c).variation univ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hm c) (ENNReal.tsum_le_tsum fun o => ?_)
  by_cases h : τ o c = t <;> simp [p180Part, h]

/-- Calibration from the two ungrouped spatial expansions, at any fixed momentum. -/
theorem p180PartitionCalibration_of_setwise
    (G : Packet9ScalarGroups 1 X) (τ : Occ → Colour → Fin G.count)
    (μ : Occ → Colour → ComplexMeasure X) (c : Colour)
    (hm : (∑' o, (μ o c).variation univ) ≠ ⊤)
    (A C : ComplexMeasure X) [IsFiniteMeasure A.variation] [IsFiniteMeasure C.variation]
    (hs : ∀ S, MeasurableSet S → HasSum (fun o => μ o c S) (A S - C S))
    (k : P)
    (hr : ∀ t, HasSum (fun o => p180Read G.position (p180Part τ μ t o c) k)
      (pairRowFourier G c t k)) :
    pairGroupHasSum G c k (p180Read G.position A k) (p180Read G.position C k) := by
  obtain ⟨M, hM, hF⟩ := sumPairMeasures (fun o => μ o c) hm
  have eq : M = A - C := VectorMeasure.ext fun S hS => (hM S).unique (hs S hS)
  let F := fun x => packet8ForwardPhase k (G.position x)
  have fm : Measurable F := phaseMeas G.position G.position_measurable k
  have fn (x) : ‖F x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have fi (v : ComplexMeasure X) [IsFiniteMeasure v.variation] : v.Integrable F :=
    Integrable.of_bound fm.aestronglyMeasurable 1 (ae_of_all _ fun x => (fn x).le)
  have huv := (hF F fm fn).mul_left (2 : ℂ)
  rw [eq, VectorMeasure.integral_sub_vectorMeasure (fi A) (fi C), mul_sub] at huv
  have hp : HasSum (fun o => p180Read G.position (μ o c) k)
      (∑ t, pairRowFourier G c t k) := by
    have h := hasSum_sum (s := Finset.univ) (fun t _ => hr t)
    refine h.congr_fun (fun o => ?_)
    rw [Finset.sum_eq_single (τ o c)]
    · simp [p180Part]
    · intro t _ ht
      simp [p180Part, Ne.symm ht, p180Read]
    · simp
  unfold pairGroupHasSum
  rw [← show (∑ t, pairRowFourier G c t k) =
      p180Read G.position A k - p180Read G.position C k from hp.unique huv]
  exact hasSum_fintype _

variable {Y : Type} [MeasurableSpace Y]

/-- Project the signed occurrence before evaluating the Fourier test. -/
def p180Marked (π : Y → X) (b : ℂ) (A C : Occ → Colour → ComplexMeasure Y)
    (o : Occ) (c : Colour) : ComplexMeasure X :=
  b • ((A o c - C o c).map π)

omit [AddZeroClass X] in
theorem p180Marked_mass_of_historyMass
    (π : Y → X) (hπ : Measurable π) (b : ℂ) (A C : Occ → Colour → ComplexMeasure Y)
    (c : Colour)
    (hm : (∑' d : SelectedP180ScalarShape, ∑ H : SelectedP180WickOccurrence d,
      ((A ⟨d,H⟩ c).variation univ + (C ⟨d,H⟩ c).variation univ)) ≠ ⊤) :
    (∑' o, (p180Marked π b A C o c).variation univ) ≠ ⊤ := by
  have hm' : (∑' o : Occ, ((A o c).variation univ + (C o c).variation univ)) ≠ ⊤ := by
    rw [ENNReal.tsum_sigma' (fun o : Occ =>
      (A o c).variation univ + (C o c).variation univ)]
    simpa only [tsum_fintype] using hm
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show ‖b‖ₑ ≠ ⊤ from enorm_ne_top) hm') ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun o => (referencePlanar_variation_smul_univ_le b _).trans
    (mul_le_mul' le_rfl ((referencePlanar_variation_map_univ_le _ hπ).trans ?_))
  exact (Measure.le_iff'.mp VectorMeasure.variation_sub_le univ).trans_eq
    (Measure.add_apply _ _ _)

omit [AddZeroClass X] in
theorem p180Marked_setwise_of_full_pure
    (π : Y → X) (hπ : Measurable π) (b : ℂ) (A C : Occ → Colour → ComplexMeasure Y)
    (c : Colour) (M N : ComplexMeasure X)
    (ha : ∀ S, MeasurableSet S → HasSum (fun o => b * A o c (π ⁻¹' S)) (M S))
    (hc : ∀ S, MeasurableSet S → HasSum (fun o => b * C o c (π ⁻¹' S)) (N S))
    (S : Set X) (hS : MeasurableSet S) :
    HasSum (fun o => p180Marked π b A C o c S) (M S - N S) := by
  refine ((ha S hS).sub (hc S hS)).congr_fun (fun o => ?_)
  simp only [p180Marked, smul_apply, smul_eq_mul,
    VectorMeasure.map_apply _ hπ hS, sub_apply, mul_sub]

/-- Construct the group rows and calibrate them from full and pure sums before partitioning. -/
theorem p180Partition_of_historyMass [MeasurableSingletonClass X] [MeasurableAdd₂ X]
    (pos : X → P) (hp : Measurable pos) (τ : Occ → Colour → Fin n)
    (π : Y → X) (hπ : Measurable π) (b : ℂ) (A C : Occ → Colour → ComplexMeasure Y)
    (hm : ∀ c, (∑' d : SelectedP180ScalarShape, ∑ H : SelectedP180WickOccurrence d,
      ((A ⟨d,H⟩ c).variation univ + (C ⟨d,H⟩ c).variation univ)) ≠ ⊤) :
    let μ := p180Marked π b A C
    ∃ R : Fin n → Colour → Packet9PlaneMeasure (Fin 1 → X),
      let G := p180Groups pos hp R
      (∀ t c, Integrable (G.row t c).density (G.row t c).base) ∧
      (Countable X → ∀ t c, (G.row t c).base = Measure.count) ∧
      (∀ S : Set X, MeasurableSet S → ∀ t c, HasSum (fun o : Occ => p180Part τ μ t o c S)
        (∫ u in packet9ScalarFinOneEquiv X ⁻¹' S, (G.row t c).density u ∂(G.row t c).base)) ∧
      (∀ k t c, HasSum (fun o : Occ => p180Read pos (p180Part τ μ t o c) k)
        (pairRowFourier G c t k)) ∧
      ∀ c (M N : ComplexMeasure X), IsFiniteMeasure M.variation → IsFiniteMeasure N.variation →
        (∀ S, MeasurableSet S → HasSum (fun o => b * A o c (π ⁻¹' S)) (M S)) →
        (∀ S, MeasurableSet S → HasSum (fun o => b * C o c (π ⁻¹' S)) (N S)) →
        ∀ k, pairGroupHasSum G c k (p180Read pos M k) (p180Read pos N k) := by
  intro μ
  have hv := fun c => p180Marked_mass_of_historyMass π hπ b A C c (hm c)
  obtain ⟨R, hi, hcount, hs, hf⟩ := p180Groups_of_variation pos hp
    (p180Part τ μ) (partitionMass τ μ hv)
  refine ⟨R, hi, hcount, hs, hf, ?_⟩
  intro c M N hM hN ha hc k
  exact p180PartitionCalibration_of_setwise (p180Groups pos hp R) τ μ c (hv c) M N
    (p180Marked_setwise_of_full_pure π hπ b A C c M N ha hc) k (fun t => hf k t c)

local notation "Z" => (ℤ × ℤ)
local notation "Slots" => ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)

/-- The two ordered source slots survive even when they belong to one endpoint. -/
def p180Offset (chart : ℝ × ℝ → X) (z : Slots) : X :=
  chart (z (.inr 0) - z (.inr 1))

omit [AddZeroClass X] in
theorem p180Offset_measurable (chart : ℝ × ℝ → X) (h : Measurable chart) :
    Measurable (p180Offset chart) :=
  h.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))

omit [AddZeroClass X] in
theorem p180Read_zero (pos : X → P) (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] :
    p180Read pos μ 0 = 2 * μ univ := by
  simp [p180Read, packet8ForwardPhase, VectorMeasure.integral_const]

omit [AddZeroClass X] in
theorem p180Read_map (pos : X → P) (hp : Measurable pos)
    (π : Y → X) (hπ : Measurable π) (μ : ComplexMeasure Y) [IsFiniteMeasure μ.variation]
    (k : P) : p180Read pos (μ.map π) k = p180Read (pos ∘ π) μ k := by
  have hf := phaseMeas pos hp k
  unfold p180Read
  rw [VectorMeasure.integral_map hπ hf.aestronglyMeasurable
    (Integrable.of_bound (hf.comp hπ).aestronglyMeasurable 1
      (ae_of_all _ fun y => (Complex.norm_exp_I_mul_ofReal _).le))]
  rfl

/-- The density of the unpolarized lattice row has the factor one half. -/
theorem p180Read_lattice_of_integrable (f : Z → ℂ) (hf : Integrable f Measure.count)
    (k : P) : p180Read packet9ScalarLatticePosition
      (Measure.count.withDensityᵥ (fun z => f z / 2)) k = latticeMultiplier f k := by
  let F := fun z => packet8ForwardPhase k (packet9ScalarLatticePosition z)
  have fm : Measurable F := measurable_of_countable _
  have fn (z) : ‖F z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hphase (z : Z) : F z = heightTestPhase k (-z) := by
    simp [F, packet8ForwardPhase, packet9ScalarLatticePosition, heightTestPhase, heightTestAngle,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
    all_goals ring_nf
  have hi : Integrable (fun z => F z * f z) Measure.count :=
    hf.bdd_mul (c := 1) fm.aestronglyMeasurable (ae_of_all _ fun z => (fn z).le)
  unfold p180Read
  rw [referenceDensity_integral_withDensityVec _ _ (hf.div_const 2) F fm 1 (fun z => (fn z).le),
    ← integral_const_mul]
  have he : (fun z => 2 * (F z * (f z / 2))) = fun z => F z * f z := by
    funext z
    ring
  rw [he, integral_countable hi]
  simp only [count_real_singleton, one_smul, hphase, latticeMultiplier]

open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG

omit [AddZeroClass X] in
/-- Apply the actual fixed-history vertex telescope before partitioning the torus rows. -/
theorem p180TorusMarked_apply_of_inputs
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U V : SelectedPlaneWords) (c : Colour) (o : Occ)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput o.1 U c i).variation]
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput o.1 V c i).variation]
    (π : Slots → X) (hπ : Measurable π) (b : ℂ) (S : Set X) (hS : MeasurableSet S) :
    let d := o.1
    let A := selectedPlaneVertexInput d U c
    let C := selectedPlaneVertexInput d V c
    let T := fun W o' c' => selectedP180LatticeOccurrenceTerm D g j L W c' (.inr 1) o'
    p180Marked π b (T U) (T V) o c S =
      b * ∑ i : Fin (d.r + 1),
        (nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
          (selectedPlaneOccurrenceFamily d) d.pick o.2 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots (.inr 1)
          (fun k => if k = i then A k - C k else if k < i then A k else C k)
          (selectedPlaneOccurrenceFactor d)) (π ⁻¹' S) := by
  intro d A C T
  have ht := selectedP180LatticeHistoryRowT_sub_eq_vertexSum D g j hL o.1 o.2 (.inr 1)
    (selectedPlaneVertexInput o.1 U c) (selectedPlaneVertexInput o.1 V c)
  change T U o c - T V o c = _ at ht
  rw [p180Marked, smul_apply, smul_eq_mul, VectorMeasure.map_apply _ hπ hS, ht]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rfl

omit [AddZeroClass X] in
/-- Apply the actual fixed-history vertex telescope before partitioning the plane rows. -/
theorem p180PlaneMarked_apply_of_inputs
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (U V : SelectedPlaneWords) (c : Colour) (o : Occ)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput o.1 U c i).variation]
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput o.1 V c i).variation]
    (hMajorant : ∃ M : (Fin o.2.1.val.toList.length → ℝ × ℝ) → ℝ,
      Integrable M (Measure.pi fun _ : Fin o.2.1.val.toList.length =>
        (volume : Measure (ℝ × ℝ))) ∧
      ∀ p : (∀ i : Fin (o.1.r + 1),
          (Fin (o.1.fields i) ⊕ Fin (o.1.sources i)) → ℝ × ℝ) ×
          (Fin o.2.1.val.toList.length → ℝ × ℝ),
        ‖selectedPlaneOccurrenceFactor o.1 *
          planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily o.1) o.1.pick
            (selectedPlaneBlackColour o.1) (selectedPlaneWhiteColour o.1)
            (fun i k => selectedPlaneDirections (o.1.legs i k))
            o.2.1.val o.2.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily o.1) o.1.pick o.2 0
              p.1 p.2)‖ ≤ M p.2)
    (π : Slots → X) (hπ : Measurable π) (b : ℂ) (S : Set X) (hS : MeasurableSet S) :
    let d := o.1
    let A := selectedPlaneVertexInput d U c
    let C := selectedPlaneVertexInput d V c
    let T := fun W o' c' => selectedP180PlaneOccurrenceTerm D g j W c' (.inr 1) o'
    p180Marked π b (T U) (T V) o c S =
      b * ∑ i : Fin (d.r + 1),
        (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
          (selectedPlaneOccurrenceFamily d) d.pick o.2 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots (.inr 1)
          (fun k => if k = i then A k - C k else if k < i then A k else C k)
          (selectedPlaneOccurrenceFactor d)) (π ⁻¹' S) := by
  intro d A C T
  have ht := selectedP180PlaneHistoryRow_sub_eq_vertexSum D g j hz o.1 o.2 (.inr 1)
    (selectedPlaneVertexInput o.1 U c) (selectedPlaneVertexInput o.1 V c) hMajorant
  change T U o c - T V o c = _ at ht
  rw [p180Marked, smul_apply, smul_eq_mul, VectorMeasure.map_apply _ hπ hS, ht]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rfl

open Filter Topology

/-- Identify an independently selected group by finite shape cutoffs.
The cutoff sequence only needs to tend to the full family of finite subsets. -/
theorem p180GivenGroup_of_shapeLimit
    (G : Packet9ScalarGroups 1 X) (t : Fin G.count) (c : Colour)
    (hi : Integrable (G.row t c).density (G.row t c).base)
    (μ : Occ → ComplexMeasure X) (hm : (∑' o, (μ o).variation univ) ≠ ⊤)
    (cut : ℕ → Finset SelectedP180ScalarShape) (hex : Tendsto cut atTop atTop)
    (hl : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun m => ∑ d ∈ cut m, ∑ H : SelectedP180WickOccurrence d, μ ⟨d,H⟩ S)
        atTop (𝓝 (∫ u in packet9ScalarFinOneEquiv X ⁻¹' S,
          (G.row t c).density u ∂(G.row t c).base))) :
    (∀ S : Set X, MeasurableSet S → HasSum (fun o : Occ => μ o S)
      (∫ u in packet9ScalarFinOneEquiv X ⁻¹' S, (G.row t c).density u ∂(G.row t c).base)) ∧
    ∀ k, HasSum (fun o : Occ => p180Read G.position (μ o) k) (pairRowFourier G c t k) := by
  obtain ⟨M, hs, hf⟩ := sumPairMeasures μ hm
  let e := packet9ScalarFinOneEquiv X
  let R := G.row t c
  have hid (S : Set X) (hS : MeasurableSet S) :
      M S = ∫ u in e ⁻¹' S, R.density u ∂R.base := by
    have h : HasSum (fun d : SelectedP180ScalarShape =>
        ∑ H : SelectedP180WickOccurrence d, μ ⟨d,H⟩ S) (M S) :=
      (hs S).sigma (fun d => hasSum_fintype (fun H => μ ⟨d,H⟩ S))
    have ht : Tendsto (fun s : Finset SelectedP180ScalarShape =>
        ∑ d ∈ s, ∑ H : SelectedP180WickOccurrence d, μ ⟨d,H⟩ S) atTop (𝓝 (M S)) := h
    exact tendsto_nhds_unique (ht.comp hex) (hl S hS)
  have he : M = (R.base.withDensityᵥ R.density).map e := by
    apply VectorMeasure.ext
    intro S hS
    rw [VectorMeasure.map_apply _ e.measurable hS, withDensityᵥ_apply hi (e.measurable hS)]
    exact hid S hS
  constructor
  · intro S hS
    rw [← hid S hS]
    exact hs S
  · intro k
    let F := fun x => packet8ForwardPhase k (G.position x)
    have fm : Measurable F := phaseMeas G.position G.position_measurable k
    have fn (x) : ‖F x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have h := (hf F fm fn).mul_left (2 : ℂ)
    rw [he, VectorMeasure.integral_map_equiv] at h
    change HasSum _ (2 * ∫ u, (F ∘ e) u * R.density u ∂R.base)
    rw [← referenceDensity_integral_withDensityVec _ _ hi _ (fm.comp e.measurable)
      1 (fun u => (fn (e u)).le)]
    exact h

/-- A full unpolarized occurrence expansion from a shape cutoff limit and absolute mass. -/
theorem p180Full_of_shapeLimit
    (μ : Occ → ComplexMeasure Y)
    (hm : (∑' d : SelectedP180ScalarShape, ∑ H : SelectedP180WickOccurrence d,
      (μ ⟨d,H⟩).variation univ) ≠ ⊤)
    (cut : ℕ → Finset SelectedP180ScalarShape) (hex : Tendsto cut atTop atTop)
    (S : Set Y) (b a : ℂ)
    (hl : Tendsto (fun m => b * ∑ d ∈ cut m,
      (∑ H : SelectedP180WickOccurrence d, μ ⟨d,H⟩) S) atTop (𝓝 a)) :
    HasSum (fun o => b * μ o S) a := by
  have hv : (∑' o, (μ o).variation univ) ≠ ⊤ := by
    rw [ENNReal.tsum_sigma' (fun o : Occ => (μ o).variation univ)]
    simpa only [tsum_fintype] using hm
  obtain ⟨M, hs, _⟩ := sumPairMeasures μ hv
  have h : HasSum (fun d : SelectedP180ScalarShape =>
      ∑ H : SelectedP180WickOccurrence d, μ ⟨d,H⟩ S) (M S) :=
    (hs S).sigma (fun d => hasSum_fintype (fun H => μ ⟨d,H⟩ S))
  have ht : Tendsto (fun s : Finset SelectedP180ScalarShape =>
      ∑ d ∈ s, ∑ H : SelectedP180WickOccurrence d, μ ⟨d,H⟩ S) atTop (𝓝 (M S)) := h
  simp only [FunLike.coe_sum, Finset.sum_apply] at hl
  have ht' : Tendsto (fun m => b * ∑ d ∈ cut m, ∑ H : SelectedP180WickOccurrence d,
      μ ⟨d,H⟩ S) atTop (𝓝 (b * M S)) := (ht.comp hex).const_mul b
  have he : b * M S = a := tendsto_nhds_unique ht' hl
  rw [← he]
  exact (hs S).mul_left b

/-- A single pair of shape exhaustions suffices. No separate group limits are needed. -/
theorem p180Shell_of_shapeLimits [MeasurableSingletonClass X] [MeasurableAdd₂ X]
    (pos : X → P) (hp : Measurable pos) (τ : Occ → Colour → Fin n)
    (π : Y → X) (hπ : Measurable π) (b : ℂ) (A C : Occ → Colour → ComplexMeasure Y)
    (M N : Colour → ComplexMeasure X)
    (hM : ∀ c, IsFiniteMeasure (M c).variation) (hN : ∀ c, IsFiniteMeasure (N c).variation)
    (ha : ∀ c, (∑' d : SelectedP180ScalarShape, ∑ H : SelectedP180WickOccurrence d,
      (A ⟨d,H⟩ c).variation univ) ≠ ⊤)
    (hc : ∀ c, (∑' d : SelectedP180ScalarShape, ∑ H : SelectedP180WickOccurrence d,
      (C ⟨d,H⟩ c).variation univ) ≠ ⊤)
    (cut : ℕ → Finset SelectedP180ScalarShape) (hex : Tendsto cut atTop atTop)
    (la : ∀ c S, MeasurableSet S → Tendsto (fun m => b * ∑ d ∈ cut m,
      (∑ H : SelectedP180WickOccurrence d, A ⟨d,H⟩ c) (π ⁻¹' S)) atTop (𝓝 (M c S)))
    (lc : ∀ c S, MeasurableSet S → Tendsto (fun m => b * ∑ d ∈ cut m,
      (∑ H : SelectedP180WickOccurrence d, C ⟨d,H⟩ c) (π ⁻¹' S)) atTop (𝓝 (N c S))) :
    let μ := p180Part τ (p180Marked π b A C)
    ∃ R : Fin n → Colour → Packet9PlaneMeasure (Fin 1 → X),
      let G := p180Groups pos hp R
      (∀ t c, Integrable (G.row t c).density (G.row t c).base) ∧
      (Countable X → ∀ t c, (G.row t c).base = Measure.count) ∧
      (∀ S : Set X, MeasurableSet S → ∀ t c, HasSum (fun o : Occ => μ t o c S)
        (∫ u in packet9ScalarFinOneEquiv X ⁻¹' S, (G.row t c).density u ∂(G.row t c).base)) ∧
      (∀ k t c, HasSum (fun o : Occ => p180Read pos (μ t o c) k)
        (pairRowFourier G c t k)) ∧
      ∀ k c, pairGroupHasSum G c k (p180Read pos (M c) k) (p180Read pos (N c) k) := by
  intro μ
  have hm (c : Colour) : (∑' d : SelectedP180ScalarShape, ∑ H : SelectedP180WickOccurrence d,
      ((A ⟨d,H⟩ c).variation univ + (C ⟨d,H⟩ c).variation univ)) ≠ ⊤ := by
    simp only [Finset.sum_add_distrib, ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨ha c, hc c⟩
  obtain ⟨R, hi, hb, hs, hr, hg⟩ := p180Partition_of_historyMass pos hp τ π hπ b A C hm
  refine ⟨R, hi, hb, hs, hr, fun k c => hg c (M c) (N c) (hM c) (hN c) ?_ ?_ k⟩
  · exact fun S hS => p180Full_of_shapeLimit (fun o => A o c) (ha c) cut hex
      (π ⁻¹' S) b (M c S) (la c S hS)
  · exact fun S hS => p180Full_of_shapeLimit (fun o => C o c) (hc c) cut hex
      (π ⁻¹' S) b (N c S) (lc c S hS)

/-- Apply at the selected height transfer and at zero. The plane argument is reflected. -/
theorem p180TwoShell_of_spatialRows {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (L : Packet9ScalarGroups 1 Z) (V : Packet9ScalarGroups 1 P)
    (l : Fin L.count → Occ → Colour → P → ℂ) (v : Fin V.count → Occ → Colour → P → ℂ)
    (N : Colour → ComplexMeasure Z) (A C : Colour → ComplexMeasure P) (k : P) :
    let f := fun (c : Colour) (z : Z) => T.shellPair j ![(z, c 0), (0, c 1)]
    let r : P := WithLp.toLp 2 ![(packet8Refl k).1, (packet8Refl k).2]
    (∀ c, Integrable (f c) Measure.count) →
    (∀ t c, HasSum (fun o => l t o c k) (pairRowFourier L c t k)) →
    (∀ t c, HasSum (fun o => v t o c r) (pairRowFourier V c t r)) →
    (∀ c, pairGroupHasSum L c k
      (p180Read packet9ScalarLatticePosition (Measure.count.withDensityᵥ (fun z => f c z / 2)) k)
      (p180Read packet9ScalarLatticePosition (N c) k)) →
    (∀ c, pairGroupHasSum V c r (p180Read id (A c) r) (p180Read id (C c) r)) →
    HasSum (fun a : SelectedP180GroupColourIndex L.count Occ => l a.2.1 a.2.2 a.1 k)
      ((∑ c, latticeMultiplier (f c) k) - ∑ c, p180Read packet9ScalarLatticePosition (N c) k) ∧
    HasSum (fun a : SelectedP180GroupColourIndex V.count Occ => v a.2.1 a.2.2 a.1 r)
      ((∑ c, p180Read id (A c) r) - ∑ c, p180Read id (C c) r) := by
  intro f r hi hl hv gl gv
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine selectedP180GroupColourOccurrenceSum_eq_full_of_pairGroups L l k
      (fun c => latticeMultiplier (f c) k)
      (fun c => p180Read packet9ScalarLatticePosition (N c) k) hl ?_
    intro c
    rw [← p180Read_lattice_of_integrable (f c) (hi c) k]
    exact gl c
  · rw [← Finset.sum_sub_distrib]
    exact selectedP180GroupColourOccurrenceSum_eq_full_of_pairGroups V v r
      (fun c => p180Read id (A c) r) (fun c => p180Read id (C c) r) hv gv

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
