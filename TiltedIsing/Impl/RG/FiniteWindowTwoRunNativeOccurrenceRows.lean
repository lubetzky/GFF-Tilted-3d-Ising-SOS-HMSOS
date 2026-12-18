-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunPerGroupOccurrence
public import TiltedIsing.Impl.RG.SignedLatticeReadout
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import TiltedIsing.Impl.RG.JetKernelOrderedAbsoluteSums
import TiltedIsing.Impl.RG.ReferenceDensityVectorDensityIntegral
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Height
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
noncomputable section

local notation "Z" => (ℤ × ℤ)
local notation "Colour" => (Fin 2 → Fin 3)
local notation "Idx" => SourceRGRunningVacuumIndex

/-- Even a countable collection of lifts has zero one-line mass. -/
theorem p180Line_null (R : ℝ) (lift : Z → ℝ × ℝ) :
    (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) (range lift) = 0 := by
  rw [Measure.restrict_apply (countable_range lift).measurableSet]
  exact measure_mono_null inter_subset_left ((countable_range lift).measure_zero volume)

/-- The same history factor works at the native covariance, before any spatial sum. -/
theorem p180NativeChannel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory q S.toList.length) :
    renormalizedVertexBBFChannel a C S h = nativePositionHistoryDensity a C S h := by
  rw [renormalizedVertexBBFChannel, renormalizedExternalVectors_monomial]
  simp [Module.Basis.coord_apply, nativePositionHistoryDensity]

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
  (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)

/-- A single signed native summand, prior to taking the two source derivatives. -/
def p180NativeTerm (u : Idx) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    ℂ :=
  sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField j A u

/-- Density for counting measure, with the second edge at zero and the Taylor factorial included. -/
def p180NativeDensity (u : Idx) (c : Colour) (z : Z) : ℂ :=
  coefficientRgSourceTupleReadout (p180NativeTerm T j u) ![(z, c 0), (0, c 1)]

/-- This uses the row majorant on just the support of the actual ordered pair. -/
theorem p180NativeDensity_hasSum_of_majorant (c : Colour) (z : Z) :
    let e : Fin 2 → CoefficientRgEdge := ![(z, c 0), (0, c 1)]
    let E := coefficientRgSourceTupleSupport e
    ∀ {L R : ℝ}, 0 < R → 0 ≤ L → L * (E.card : ℝ) * R ≤ 1 / 2 →
    (∀ u, AnalyticOnNhd ℂ (p180NativeTerm T j u E) (Metric.ball 0 R)) →
    (∀ (m : ℕ) (v : Fin m → E),
      let a u := ‖coefficientRgSourceTaylorReadout (p180NativeTerm T j u E) v‖
      Summable a ∧ ∑' u, a u ≤ L ^ m) →
    HasSum (fun u => p180NativeDensity T j u c z) (T.shellPair j e / 2) := by
  intro e E L R hR hL hp ha hm
  let v : Fin 2 → E := fun i => ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hs := sourceRGSourceOnlyScaleTerm_hasPowerSeries_of_basisMajorant
    T.native T.shells T.prescription T.compensated (E := E) T.sourceField j hR hL hp ha hm
  rw [T.shellPair_eq_two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  exact (hm 2 v).1.of_norm.hasSum_iff.mpr (hs.2 2 v).symm

/-- After fixing the other variables, an injective relative displacement
hits a countable chart only on a null set, even after torus wrapping. -/
theorem p180WrappedLine_null {I : Type} (L R : ℝ) [Fact (0 < L)]
    (a b : I) (x : ℝ × ℝ → I → ℝ × ℝ)
    (h : Function.Injective fun t => x t a - x t b) (chart : Z → ℝ × ℝ) :
    (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))
      {t | referenceUV_wrapReanchor L b (x t) a ∈ range chart} = 0 := by
  let g (p : Z × Z) := chart p.1 - referenceUV_imageDisplacement L p.2
  refine measure_mono_null ?_ (((countable_range g).preimage h).measure_zero
    (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
  rintro t ⟨z, hz⟩
  refine ⟨(z, referenceUV_liftImageIndex L (x t a - x t b)
    (referenceUV_wrapReanchor L b (x t) a)), ?_⟩
  exact sub_eq_iff_eq_add.mpr (hz.trans (referenceUV_wrapReanchor_apply_eq_add_image L b (x t) a))

/-- The native row separates into the history factors at integer field positions
and the ordered allocations. Both directions may land on the same child. -/
theorem p180NativeDensity_eq_histories_of_analytic (u : Idx) (c : Colour) (z : Z) :
    let e : Fin 2 → CoefficientRgEdge := ![(z, c 0), (0, c 1)]
    let E := coefficientRgSourceTupleSupport e
    let v : Fin 2 → E := fun i => ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      (T.sourceField (E := E)) j
    let ⟨r, a, M, w⟩ := u
    let y := jetKernelOneStepOccurrences w (fun i => (Fin.cast a.vacuum i).elim0)
      (fun i => (Fin.cast a.vacuum i).elim0)
    let V (i : Fin (r + 1)) (A : CoefficientRgFiniteSource E) :=
      sourceRGRawMaskedInput a.family a.mask (fun k =>
        if k ∈ M.val then δ A
        else (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value) i
        (fun k => (y ((a.family.words i).get k)).1) (fun k => (y ((a.family.words i).get k)).2)
    let C := jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value w
    let B := ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
      ∑ h ∈ compatibleContractionHistories S.toList a.family.blackVertex a.family.whiteVertex,
        nativePositionHistoryDensity a.family C S h
    (∀ n l p, AnalyticAt ℂ (fun A => δ A n l p) 0) →
    p180NativeDensity T j u c z =
      ((2 : ℕ).factorial : ℂ)⁻¹ * (((r + 1).factorial : ℂ)⁻¹ *
        (jetKernelOneStepDatumNormalization a.family * B)) *
      ∑ owner ∈ Finset.univ.filter (fun owner : Fin 2 → Fin (r + 1) =>
        ∀ i, i ∈ M.val ↔ ∃ k, owner k = i), ∏ i,
        sourceDirectionalDerivative
          (sourceAllocatedDirections owner (fun k => Pi.single (v k) (1 : ℂ)) i) (V i) 0 := by
  rcases u with ⟨r, a, M, w⟩
  intro e E v δ
  have hs := sourceRGRunningVacuumTerm_taylorReadout_eq_sourceAllocations
    T.native T.shells T.prescription T.compensated T.sourceField (T.sourceField_zero E)
    j ⟨r, a, M, w⟩ v
  simp only [p180NativeChannel] at hs
  exact hs

/-- The absolute mass before summing positions gives both setwise and Fourier sums.
Here f is the polarized shell and each a u is already a Taylor coefficient. -/
theorem p180CountRows_of_joint {I : Type} (a : I → Z → ℂ) (f : Z → ℂ)
    (hm : Summable fun p : I × Z => ‖a p.1 p.2‖)
    (hs : ∀ z, HasSum (fun u => a u z) (f z / 2)) :
    let μ := fun u => Measure.count.withDensityᵥ (a u)
    (∀ u, Integrable (a u) Measure.count) ∧ Integrable f Measure.count ∧
    (∀ S : Set Z, HasSum (fun u => μ u S)
      (Measure.count.withDensityᵥ (fun z => f z / 2) S)) ∧
    ∀ k, HasSum (fun u => p180Read packet9ScalarLatticePosition (μ u) k)
      (latticeMultiplier f k) := by
  classical
  intro μ
  have ha (u) : Integrable (a u) Measure.count := integrable_count_iff.mpr (hm.prod_factor u)
  have hb : Integrable (fun z => f z / 2) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [fun z => (hs z).tsum_eq] using jetOrdered_norm_tsum_summable a hm
  have hf : Integrable f Measure.count := by
    simpa using hb.mul_const (2 : ℂ)
  have test (P : Z → ℂ) (hP : ∀ z, ‖P z‖ ≤ 1) :
      HasSum (fun u => ∫ z, P z * a u z ∂Measure.count)
        (∫ z, P z * (f z / 2) ∂Measure.count) := by
    let b (p : I × Z) := P p.2 * a p.1 p.2
    have h : Summable b := Summable.of_norm <| hm.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun p => by
        dsimp only [b]
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hP _))
    have htop : HasSum (fun z => P z * (f z / 2)) (∑' p, b p) := by
      apply ((Equiv.prodComm Z I).hasSum_iff.mpr h.hasSum).prod_fiberwise
      intro z
      exact (hs z).mul_left _
    have hbot := h.hasSum.prod_fiberwise (g := fun u => ∑' z, P z * a u z)
      (fun u => (h.prod_factor u).hasSum)
    have hi (g : Z → ℂ) (hg : Summable g) :
        (∫ z, g z ∂Measure.count) = ∑' z, g z := by
      rw [integral_countable (integrable_count_iff.mpr hg.norm)]
      simp only [count_real_singleton, one_smul]
    rw [hi _ htop.summable, htop.tsum_eq]
    exact hbot.congr_fun fun u => hi _ (h.prod_factor u)
  refine ⟨ha, hf, ?_, ?_⟩
  · intro S
    have hS : MeasurableSet S := (Set.to_countable S).measurableSet
    have h := test (S.indicator (fun _ => (1 : ℂ))) (fun z => by
      by_cases hz : z ∈ S <;> simp [hz])
    have hi (g : Z → ℂ) (hg : Integrable g Measure.count) :
        (∫ z, S.indicator (fun _ => (1 : ℂ)) z * g z ∂Measure.count) =
          Measure.count.withDensityᵥ g S := by
      rw [withDensityᵥ_apply hg hS, ← integral_indicator hS]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by by_cases hz : z ∈ S <;> simp [hz]
    rw [hi _ hb] at h
    exact h.congr_fun fun u => (hi _ (ha u)).symm
  · intro k
    let P := fun z => packet8ForwardPhase k (packet9ScalarLatticePosition z)
    have hp : Measurable P := measurable_of_countable _
    have hn (z) : ‖P z‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
    rw [← p180Read_lattice_of_integrable f hf, p180Read,
      referenceDensity_integral_withDensityVec _ _ hb P hp 1 hn]
    refine ((test P hn).mul_left 2).congr_fun fun u => ?_
    exact congrArg (fun w : ℂ => 2 * w)
      (referenceDensity_integral_withDensityVec _ _ (ha u) P hp 1 hn)

end
