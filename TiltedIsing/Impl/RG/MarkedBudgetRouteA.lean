-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunCountableOccurrenceRows
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunPlaneGroupOccurrence
public import TiltedIsing.Impl.Reference.Geometric
public import TiltedIsing.Impl.RG.NativeLatticeInputs
public import TiltedIsing.Impl.RG.MarkedWeightedBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSteinerJoin
import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport
import TiltedIsing.Impl.RG.MatchedSourceReference
import all TiltedIsing.Impl.RG.FiniteWindowTwoRunNativeGroups
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import TiltedIsing.Impl.Reference.C3QuarticIncrementRate
import TiltedIsing.Impl.Reference.C3QuarticRestartCausalMemory
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserve
import TiltedIsing.Impl.RG.CriticalFlowReferenceMemory
import TiltedIsing.Impl.RG.RunningCurvatureSourceNode
import TiltedIsing.Impl.RG.FiniteWindowHistoryMarksProof
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumWeightedArity
import Mathlib.Tactic

/-! # The weighted marked budget from one selected cost estimate 

The block below is the reduction, taken over verbatim except that the
definition of `Packet8MarkedWeightedBudget` is imported from `MarkedWeightedBudget`
instead of being restated. Source: §5.7.1 [`sec:sharp-source-flow`] of the pinned
 (`eq:smooth-source-kernel-comparison`
and the paragraph preceding it). The tree-level ingredients are the occurrence rows
(`FiniteWindowTwoRunNativeOccurrenceRows`, `...CountableOccurrenceRows`,
`...PlaneGroupOccurrence`), whose modules must be present in the tree to build this file.

`p180MarkedBudget_of_selectedCost` returns both marked expansions and the weighted budget on the
same rows, from `hl`, `hv`, `he` and the cost estimate `hm`; `p180SelectedCost_of_path` turns the
convolution estimate `hpath` into `hm`. Both are conditional on their stated hypotheses. The
weak budget chain of `AtomicMarkedWeakBudget` consumes the conclusion. -/

@[expose] public section
open MeasureTheory Set TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal NNReal
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
noncomputable section
local notation "E" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

local notation "Col" => (Fin 2 → Fin 3)
local notation "Idx" => SourceRGRunningVacuumIndex
local notation "Occ" => SelectedP180ShapeHistory
local notation "Y" => ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)

/-- Sum variations after the cancellation inside each occurrence. -/
def p180PairCost {X I : Type} [MeasurableSpace X] (pos : X → E) (a s : ℝ)
    (μ : I → Col → ComplexMeasure X) : ℝ≥0∞ :=
  ∑ c, ∑' i, ∫⁻ x, ENNReal.ofReal (packet8ConnectingWeight a s (pos x)) ∂(μ i c).variation

/-- Pass a setwise occurrence sum to the weighted density without losing contact mass. -/
theorem p180RowCost_le_of_setwise {X I : Type} [MeasurableSpace X] [Countable I]
    (pos : X → E) (hp : Measurable pos) (a s : ℝ) (μ : I → ComplexMeasure X)
    (R : Packet9PlaneMeasure (Fin 1 → X)) (hi : Integrable R.density R.base)
    (hs : ∀ S : Set X, MeasurableSet S → HasSum (fun i => μ i S)
      (∫ u in packet9ScalarFinOneEquiv X ⁻¹' S, R.density u ∂R.base)) :
    (∫⁻ u, ENNReal.ofReal (packet8ConnectingWeight a s (pos (u 0))) *
      ‖R.density u‖ₑ ∂R.base) ≤
    ∑' i, ∫⁻ x, ENNReal.ofReal (packet8ConnectingWeight a s (pos x)) ∂(μ i).variation := by
  let e := packet9ScalarFinOneEquiv X
  let v := R.base.withDensityᵥ R.density
  let W := fun x => ENNReal.ofReal (packet8ConnectingWeight a s (pos x))
  have hW : Measurable (fun u => W (e u)) := by
    unfold W packet8ConnectingWeight
    have he := e.measurable
    fun_prop
  have hv : (v.map e).variation ≤ Measure.sum (fun i => (μ i).variation) := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro S hS
    rw [Measure.sum_apply _ hS, VectorMeasure.map_apply _ e.measurable hS]
    unfold v
    rw [withDensityᵥ_apply hi (e.measurable hS), ← (hs S hS).tsum_eq]
    exact enorm_tsum_le_tsum_enorm.trans
      (ENNReal.tsum_le_tsum fun _ => VectorMeasure.enorm_measure_le_variation _ _)
  have h := lintegral_mono' hv (le_refl W)
  rw [lintegral_sum_measure, e.measurableEmbedding.variation_map, lintegral_map_equiv] at h
  unfold v at h
  rw [Measure.variation_withDensityᵥ hi,
    lintegral_withDensity_eq_lintegral_mul _ R.measurable_density.enorm hW] at h
  simpa only [Pi.mul_apply, mul_comm, W, e, packet9ScalarFinOneEquiv_apply] using h

/-- Group once, retaining every ordered Fourier sum and the positive budget together. -/
theorem p180PairGroup_of_cost {X I : Type} [MeasurableSpace X] [AddZeroClass X]
    [Countable I] [MeasurableSingletonClass X] [MeasurableAdd₂ X]
    (pos : X → E) (hp : Measurable pos) {a s : ℝ} (ha : 0 < a)
    (μ : I → Col → ComplexMeasure X) (h : p180PairCost pos a s μ ≠ ⊤) :
    ∃ G : Packet9ScalarGroups 1 X, G.position = pos ∧
      (Countable X → ∀ n c, (G.row n c).base = Measure.count) ∧
      G.mass a s ≤ p180PairCost pos a s μ ∧
      (∀ c p b q, HasSum (fun i => p180Read pos (μ i c) p) (b - q) →
        pairGroupHasSum G c p b q) ∧
      ∀ c (M N : ComplexMeasure X), IsFiniteMeasure M.variation → IsFiniteMeasure N.variation →
        (∀ S, MeasurableSet S → HasSum (fun i => μ i c S) (M S - N S)) →
        ∀ p, pairGroupHasSum G c p (p180Read pos M p) (p180Read pos N p) := by
  have hm (c : Col) : (∑' i, (μ i c).variation univ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top h
    unfold p180PairCost
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ c))
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_one]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  obtain ⟨R, hi, hc, hs, hf⟩ := p180CountableGroups_of_variation (n := 1) pos hp
    (fun _ => μ) (fun _ => hm)
  refine ⟨p180Groups pos hp R, rfl, hc, ?_, ?_, ?_⟩
  · change (∑ t : Fin 1, ∑ c : Col, ∫⁻ u, ENNReal.ofReal (Real.exp (a * Real.sqrt
        (s * Metric.diam (insert 0 (Set.range (pos ∘ u)))))) *
        ‖(R t c).density u‖ₑ ∂(R t c).base) ≤ _
    rw [Fin.sum_univ_one]
    simp only [packet9ScalarSingletonWeight_eq_connectingWeight]
    exact Finset.sum_le_sum fun c _ =>
      p180RowCost_le_of_setwise pos hp a s (fun i => μ i c) (R 0 c) (hi (0 : Fin 1) c)
        (fun S hS => hs S hS 0 c)
  · intro c p b q hq
    change HasSum (fun t : Fin 1 => pairRowFourier (p180Groups pos hp R) c t p) _
    rw [hq.unique (hf p 0 c)]
    simpa only [Fin.sum_univ_one] using
      (hasSum_fintype fun t : Fin 1 => pairRowFourier (p180Groups pos hp R) c t p)
  · intro c M N hM hN hset p
    let G := p180Groups pos hp R
    refine p180CountablePartitionCalibration_of_setwise G (fun _ _ => (0 : Fin 1))
      μ c (hm c) M N hset p ?_
    intro t
    have ht : t = (0 : Fin 1) := Fin.eq_zero _
    subst t
    simpa only [G, p180Groups, p180CountablePart, ite_true] using hf p 0 c

/-- The raw nonnegative sum prevents zero by nonintegrability of a count density. -/
def p180CountCost {I : Type} (a s : ℝ) (f : I → Col → Z → ℂ) : ℝ≥0∞ :=
  ∑ c, ∑' p : I × Z, ‖f p.1 c p.2‖ₑ *
    ENNReal.ofReal (packet8ConnectingWeight a s (packet9ScalarLatticePosition p.2))

/-- Recover joint absolute summability and retain the identical weighted cost. -/
theorem p180Joint_of_countCost {I : Type} [Countable I] {a s : ℝ} (ha : 0 < a)
    (f : I → Col → Z → ℂ) (h : p180CountCost a s f ≠ ⊤) :
    (∀ c, Summable fun p : I × Z => ‖f p.1 c p.2‖) ∧
    p180PairCost packet9ScalarLatticePosition a s
      (fun i c => Measure.count.withDensityᵥ (f i c)) = p180CountCost a s f := by
  have hj (c : Col) : Summable fun p : I × Z => ‖f p.1 c p.2‖ := by
    refine (Summable.of_enorm (f := fun p : I × Z => f p.1 c p.2) ?_).norm
    apply ne_top_of_le_ne_top h
    unfold p180CountCost
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ c))
    refine ENNReal.tsum_le_tsum fun p => le_mul_of_one_le_right bot_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  refine ⟨hj, Finset.sum_congr rfl fun c _ => ?_⟩
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun i => ?_
  have hi : Integrable (f i c) Measure.count := integrable_count_iff.mpr ((hj c).prod_factor i)
  have hf : Measurable (f i c) := measurable_of_countable _
  simp only [Measure.variation_withDensityᵥ hi]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf.enorm (measurable_of_countable _),
    lintegral_count]
  rfl

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
  (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The subtracted lattice summand includes the Taylor factorial on both terms. -/
def p180NativeRest (A : ℕ → Idx → Col → Z → ℂ) (j : ℕ) (u : Idx) (c : Col) (z : Z) : ℂ :=
  p180NativeDensity T j u c z - A j u c z

/-- Project on the physical displacement and keep the half-factor of the plane row. -/
def p180PlaneRest (D : AdaptedInfraredCutoffData) (g : ℝ) (V : PlaneContract.State)
    (C : ℕ → Occ → Col → ComplexMeasure Y) (j : ℕ) : Occ → Col → ComplexMeasure E :=
  p180Marked (PlaneContract.displacement D) (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2)
    (selectedPlaneRunOccurrenceMeasure D g V j) (C j)

/-- The actual order-two sum to bound before grouping, with both cuts fixed. -/
def p180SelectedCost (g a : ℝ) (V : PlaneContract.State)
    (A : ℕ → Idx → Col → Z → ℂ) (C : ℕ → Occ → Col → ComplexMeasure Y) (j : ℕ) : ℝ≥0∞ :=
  let s := infraredScale T.native.shell j
  p180CountCost a s (p180NativeRest T A j) +
    p180PairCost id a s (p180PlaneRest T.native g V C j)

/-- Recover the full minus excluded Fourier readout from pointwise sums.
Only the difference needs an absolute bound joint in the two indices. -/
theorem p180NativeRest_read_of_rows {I : Type} (f : I → Z → ℂ) (L H : Z → ℂ)
    (hj : Summable fun p : I × Z => ‖f p.1 p.2‖) (hl : Summable fun z => ‖L z‖)
    (hs : ∀ z, HasSum (fun i => f i z) ((L z - H z) / 2)) (p : E) :
    HasSum (fun i => p180Read packet9ScalarLatticePosition (Measure.count.withDensityᵥ (f i)) p)
      (latticeMultiplier L p - latticeMultiplier H p) := by
  have h := p180CountRows_of_joint f (L - H) hj hs
  have hh : Integrable H Measure.count := by
    simpa only [sub_sub_cancel] using (integrable_count_iff.mpr hl).sub h.2.1
  have hw (b : Z → ℂ) (hb' : Summable fun z => ‖b z‖) :
      Summable fun z => heightTestPhase p (-z) * b z := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_heightTestPhase, one_mul] using hb'
  have he : latticeMultiplier (L - H) p = latticeMultiplier L p - latticeMultiplier H p := by
    unfold latticeMultiplier
    simp only [Pi.sub_apply, mul_sub]
    exact (hw L hl).tsum_sub (hw H (integrable_count_iff.mp hh))
  rw [← he]
  exact h.2.2.2 p

/-- The plane cut is taken on the same ordered occurrences as the full plane step. -/
def p180PlaneSplit (D : AdaptedInfraredCutoffData) (g : ℝ) (V : PlaneContract.State)
    (C : ℕ → Occ → Col → ComplexMeasure Y) (M N : ℕ → Col → ComplexMeasure E) : Prop :=
  PlaneContract.setwiseStep D g V ∧
  ∀ j c, IsFiniteMeasure (M j c).variation ∧ IsFiniteMeasure (N j c).variation ∧
    ∀ S, MeasurableSet S →
      M j c S = PlaneContract.pairSet D (V j 0 2 Fin.elim0 c) S ∧
      HasSum (fun o => PlaneContract.pairSet D (C j o c) S) (N j c S)

theorem p180PlaneRest_setwise_of_split {D g V C M N} (h : p180PlaneSplit D g V C M N)
    (j : ℕ) (c : Col) (S : Set E) (hS : MeasurableSet S) :
    HasSum (fun o => p180PlaneRest D g V C j o c S) (M j c S - N j c S) := by
  have hπ : Measurable (PlaneContract.displacement D) :=
    (PlaneContract.physical D).continuous.measurable.comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))
  refine p180Marked_setwise_of_full_pure _ hπ _ (selectedPlaneRunOccurrenceMeasure D g V j)
    (C j) c (M j c) (N j c) ?_ (fun R hR => ((h.2 j c).2.2 R hR).2) S hS
  intro R hR
  rw [((h.2 j c).2.2 R hR).1]
  exact PlaneContract.colourSum_of_setwiseStep h.1 j R hR c

/-- The lattice cut includes all terms removed on the band, with H polarized. -/
def p180NativeSplit (A : ℕ → Idx → Col → Z → ℂ) (H : ℕ → Col → Z → ℂ) : Prop :=
  ∀ j c z, HasSum (fun u => p180NativeDensity T j u c z)
    (T.shellPair j ![(z, c 0), (0, c 1)] / 2) ∧
    HasSum (fun u => A j u c z) (H j c z / 2)

/-- Only the two ordered identities on the ball are required. -/
def p180SplitOnBand (r : ℝ) (H : ℕ → Col → Z → ℂ)
    (M N : ℕ → Col → ComplexMeasure E) (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) : Prop :=
  ∀ j i t (p : E), p ∈ Metric.ball 0 r →
    let k := packet8Refl p
    let q : E := WithLp.toLp 2 ![k.1, k.2]
    p180Read id (M j ![i,t]) q = U j i t k ∧
    p180Read id (N j ![i,t]) q = latticeMultiplier (H j ![i,t]) p

/-- A positive estimate and calibration on the same two cuts suffice. -/
theorem p180MarkedBudget_of_selectedCost {g r a : ℝ} {c : Fin 3 → Bool → ℂ}
    {A : ℕ → Idx → Col → Z → ℂ} {C : ℕ → Occ → Col → ComplexMeasure Y}
    {V : PlaneContract.State} {H : ℕ → Col → Z → ℂ} {M N : ℕ → Col → ComplexMeasure E}
    {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ} (B : ℝ≥0) (ha : 0 < a) (hr : 0 < r)
    (hlat : T.ShellPointwise)
    (hpl : Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c U)
    (hl : p180NativeSplit T A H) (hv : p180PlaneSplit T.native g V C M N)
    (he : p180SplitOnBand r H M N U)
    (hm : ∀ j, p180SelectedCost T g a V A C j ≤
      ENNReal.ofReal ((B : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128))) :
    ∃ (L : ℕ → Packet9ScalarGroups 1 Z) (P : ℕ → Packet9ScalarGroups 1 E)
      (Q : ℕ → Fin 3 → Fin 3 → E → ℂ), 0 < r ∧
      selectedLatticeMarkedExpansion T r L Q ∧ selectedPlaneMarkedExpansion T g r c U P Q ∧
      Packet8MarkedWeightedBudget T.native.shell a B L P := by
  let : Countable Idx := countableSourceRGRunningVacuumIndex
  let : Countable Occ := selectedP180ShapeHistory_countable
  let s := infraredScale T.native.shell
  let f := p180NativeRest T A
  let μ := p180PlaneRest T.native g V C
  have hL (j) : p180CountCost a (s j) (f j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_of_nonneg_right bot_le).trans (hm j))
  have hP (j) : p180PairCost id a (s j) (μ j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_of_nonneg_left bot_le).trans (hm j))
  have hj (j : ℕ) := p180Joint_of_countCost ha (f j) (hL j)
  choose L hpos hbase hcost hread _ using fun j => p180PairGroup_of_cost
    packet9ScalarLatticePosition (measurable_of_countable _) ha
    (fun u col => Measure.count.withDensityᵥ (f j u col)) ((hj j).2.trans_ne (hL j))
  choose P hid _ hp _ hset using fun j =>
    p180PairGroup_of_cost id measurable_id ha (μ j) (hP j)
  refine ⟨L, P, fun j i t => latticeMultiplier (H j ![i,t]), hr,
    ⟨fun j => ⟨hpos j, hbase j inferInstance⟩, ?_⟩, ⟨hpl, hid, ?_⟩, ?_⟩
  · intro j i t p _
    apply hread j
    refine p180NativeRest_read_of_rows (fun u => f j u ![i,t]) _ _
      ((hj j).1 ![i,t]) (hlat.summable j i t) ?_ p
    intro z
    rw [sub_div]
    exact (hl j ![i,t] z).1.sub (hl j ![i,t] z).2
  · intro j i t p hball
    obtain ⟨hfull, hpure⟩ := he j i t p hball
    dsimp only
    rw [← hfull, ← hpure]
    exact hset j ![i,t] _ _ (hv.2 j ![i,t]).1 (hv.2 j ![i,t]).2.1
      (p180PlaneRest_setwise_of_split hv j ![i,t]) _
  · intro j
    exact (add_le_add ((hcost j).trans (hj j).2.le) (hp j)).trans (hm j)

/-- R0 gives the common limit. The two quantitative reference estimates remain inputs. -/
theorem p180History_of_increment_and_ratio
    {ν : StationaryErgodicLozengeLaw} {m : Packet8NativeSelectedMemberAt ν T}
    {R : Packet8ReferenceDensityHistory T.native} {K : ℝ}
    (md : Packet8NativeSelectedDensityAt m R K) {A Z₀ : ℝ}
    (hi : ∀ l, let q := R.quartic (R.coupling T.quarticLimit)
               ‖q (l+1) - q l‖ ≤ A * criticalTailRatio ^ l)
    (hz : ∀ l, ‖(T.normalization.z (l+1) : ℂ) -
      nativeStepRatio T.native (R.coupling T.quarticLimit) (l+1)‖ ≤ Z₀ * criticalTailRatio ^ l)
    (l : ℕ) :
    let g := R.coupling T.quarticLimit
    |T.history.lambda l - R.quartic g l| +
      ‖(T.normalization.z (l+1) : ℂ) - nativeStepRatio T.native g (l+1)‖ ≤
    (criticalFlowHistoryDecayConstant * ‖T.coordinates.2.2‖ +
      A * (1 - criticalTailRatio)⁻¹ + Z₀) * criticalTailRatio ^ l := by
  intro g
  have hp : |T.history.lambda l - T.quarticLimit| ≤
      criticalFlowHistoryDecayConstant * ‖T.coordinates.2.2‖ * criticalTailRatio ^ l :=
    criticalHistoryQuartic_tail_le _ _ _
  have hq := matchedReferenceHistoryTail_of_incrementBound _ _ md.quartic_match
    criticalTailRatio_pos.le criticalTailRatio_lt_one hi l
  rw [Real.norm_eq_abs] at hq
  refine (add_le_add ((abs_sub_le _ T.quarticLimit _).trans (add_le_add hp hq))
    (hz l)).trans ?_
  exact le_of_eq (by ring)

/-- The path estimate may spend up to 3/128 of the exponent in total. -/
theorem p180SelectedCost_of_path {g a loss : ℝ} {V : PlaneContract.State}
    {A : ℕ → Idx → Col → Z → ℂ} {C : ℕ → Occ → Col → ComplexMeasure Y}
    (K : ℝ≥0) (hloss : loss ≤ 3/128)
    (hpath : ∀ j, p180SelectedCost T g a V A C j ≤ ENNReal.ofReal
      ((K : ℝ) * (2 : ℝ) ^ (loss * (j : ℝ)) * (decay (1/4)^j +
        ∑ l ∈ Finset.range (j+1), decay (1/4)^(j-l) * decay (1/32)^l))) :
    ∃ B : ℝ≥0, ∀ j, p180SelectedCost T g a V A C j ≤
      ENNReal.ofReal ((B : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128)) := by
  have hq := decay_pos (1/32)
  have ht := decay_pos (1/4)
  have hlt : decay (1/4) < decay (1/32) := by
    rw [← div_lt_one hq, decay_div]
    exact decay_lt_one (by norm_num)
  let D := 1 - decay (1/4) / decay (1/32)
  have hd : 0 < D := sub_pos.mpr ((div_lt_one hq).mpr hlt)
  let B : ℝ≥0 := ⟨K * (1 + 1 / D), by positivity⟩
  refine ⟨B, fun j => (hpath j).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc
    _ ≤ (K : ℝ) * (2 : ℝ) ^ (loss * (j : ℝ)) *
        (decay (1/32)^j + decay (1/32)^j / D) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ ht.le hlt.le j)
        (geometric_convolution_le hq ht.le hlt j)) (by positivity)
    _ = (B : ℝ) * ((2 : ℝ) ^ (loss * (j : ℝ)) * decay (1/32)^j) := by
      change _ = (K : ℝ) * (1 + 1 / D) * _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ B.property
      rw [decay_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg (α := ℝ) j)]

/-- Compare the outgoing ratios via the causal quartic history, at index l+1 on both sides. -/
theorem p180Ratio_of_causalMemory (hm : T.IsMatched) (g : ℝ) (q : ℕ → ℂ)
    {K A B : ℝ} (hK : 0 ≤ K)
    (hq : ∀ k, ‖(T.history.lambda k : ℂ) - q k‖ ≤ A * criticalTailRatio ^ k)
    (hseed : ∀ l, ‖nativeStepRatio T.native g (l+1) -
      criticalComplexScalarHistory T.native q (l+1)‖ ≤ B * criticalTailRatio ^ l)
    (hmem : ∀ l, ‖criticalComplexScalarHistory T.native (fun k => (T.history.lambda k : ℂ))
      (l+1) - criticalComplexScalarHistory T.native q (l+1)‖ ≤
        ∑ k ∈ Finset.range (l+1), K * decay (3/4)^(l-k) * ‖(T.history.lambda k : ℂ) - q k‖)
    (l : ℕ) :
    ‖(T.normalization.z (l+1) : ℂ) - nativeStepRatio T.native g (l+1)‖ ≤
      (K * A / (1 - decay (3/4) / criticalTailRatio) + B) * criticalTailRatio ^ l := by
  obtain ⟨_, _, hz⟩ := hm.ratios
  have ha : 0 ≤ A := by simpa using (norm_nonneg _).trans (hq 0)
  have ht := decay_pos (3/4)
  have hlt : decay (3/4) < criticalTailRatio := by
    unfold decay criticalTailRatio criticalHistoryExponent
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hsum :
      (∑ k ∈ Finset.range (l+1), K * decay (3/4)^(l-k) * ‖(T.history.lambda k : ℂ) - q k‖) ≤
      K * A * ∑ k ∈ Finset.range (l+1), decay (3/4)^(l-k) * criticalTailRatio ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    exact (mul_le_mul_of_nonneg_left (hq k)
      (mul_nonneg hK (pow_nonneg ht.le _))).trans_eq (by ring)
  rw [← (hz (l+1)).1]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (criticalComplexScalarHistory T.native q (l+1))
    _).trans ?_
  rw [norm_sub_rev (criticalComplexScalarHistory T.native q (l+1)) (nativeStepRatio _ _ _)]
  refine (add_le_add ((hmem l).trans (hsum.trans (mul_le_mul_of_nonneg_left
    (geometric_convolution_le criticalTailRatio_pos ht.le hlt l) (mul_nonneg hK ha))))
    (hseed l)).trans_eq ?_
  ring

/-- On the native chart the two-point path pays the full Euclidean weight. -/
theorem p180LatticeWeight_le_steiner {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (z : Z) :
    packet8ConnectingWeight a s (packet9ScalarLatticePosition z) ≤
      Real.exp (a * referenceUV_steinerLength (Packet3.wickSteinerSites s ![z,0])) := by
  classical
  let x : Fin 2 → Z := ![z,0]
  have hx (i : Fin 2) : s • jetShellSite (x i) ∈ Packet3.wickSteinerSites s x :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have h := referenceUV_sqrt_dist_le_steinerLength (hx 0) (hx 1)
  rw [Packet3.wickSteiner_scaledEdge_eq s hs, conditionalRGScaledEdgeLength] at h
  unfold packet8ConnectingWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha
  have he : referencePairCoordinates (packet9ScalarLatticePosition z) =
      ((z.1 : ℝ), (z.2 : ℝ)) := rfl
  rw [← referencePairCoordinates_norm, he]
  simpa [x] using h

/-- The cap pays the actual plane chart norm, uniformly in the shell. -/
theorem p180PlaneWeight_le_steiner (D : AdaptedInfraredCutoffData) {a κ : ℝ}
    (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hcap : a * Real.sqrt (D.shell.dStar.val *
      ‖(PlaneContract.physical D).toContinuousLinearMap‖) ≤ 2 * κ)
    (j : ℕ) (y : Y) :
    ENNReal.ofReal (packet8ConnectingWeight a (infraredScale D.shell j)
      (PlaneContract.displacement D y)) ≤ referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y) := by
  classical
  let B := (PlaneContract.physical D).toContinuousLinearMap
  let R := ((2 : ℝ)^j)⁻¹
  let x : Y := R • y
  let X := Finset.univ.image x
  have hx (i) : x i ∈ X := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hdist := referenceUV_sqrt_dist_le_steinerLength (hx (.inr 0)) (hx (.inr 1))
  have hd := D.shell.dStar.property
  have hR : 0 ≤ R := by unfold R; positivity
  have hscale : infraredScale D.shell j * ‖PlaneContract.displacement D y‖ ≤
      (D.shell.dStar.val * ‖B‖) * dist (x (.inr 0)) (x (.inr 1)) := by
    rw [dist_eq_norm, show x (.inr 0) - x (.inr 1) = R • (y (.inr 0) - y (.inr 1)) by
          simp only [x, Pi.smul_apply, smul_sub],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
    calc
      _ ≤ infraredScale D.shell j * (‖B‖ * ‖y (.inr 0) - y (.inr 1)‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm (y (.inr 0) - y (.inr 1)))
          (show 0 ≤ infraredScale D.shell j from (div_pos hd (by positivity)).le)
      _ = _ := by unfold infraredScale R; ring
  unfold referencePlanar_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (a * Real.sqrt (infraredScale D.shell j * ‖PlaneContract.displacement D y‖)) ≤ (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 *
    Real.exp (2 * κ * referenceUV_steinerLength X)
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_nonneg _)
    (one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg)))
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hscale) ha).trans ?_
  rw [Real.sqrt_mul (mul_nonneg hd.le (norm_nonneg _)), ← mul_assoc]
  exact mul_le_mul hcap hdist (Real.sqrt_nonneg _) (by positivity)

/-- Unprojected signed history variation suffices with the exact prefactor. -/
theorem p180PlaneCost_le_steiner (D : AdaptedInfraredCutoffData) (g : ℝ)
    (V : PlaneContract.State) (C : ℕ → Occ → Col → ComplexMeasure Y)
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hcap : a * Real.sqrt (D.shell.dStar.val *
      ‖(PlaneContract.physical D).toContinuousLinearMap‖) ≤ 2 * κ) (j : ℕ) :
    p180PairCost id a (infraredScale D.shell j) (p180PlaneRest D g V C j) ≤
    ∑ c, ∑' o, ‖(((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2 : ℂ)‖ₑ *
      ∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y)
        ∂(selectedPlaneRunOccurrenceMeasure D g V j o c - C j o c).variation := by
  have hπ : Measurable (PlaneContract.displacement D) :=
    (PlaneContract.physical D).continuous.measurable.comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))
  let W := fun x : E => ENNReal.ofReal (packet8ConnectingWeight a (infraredScale D.shell j) x)
  have hw : Measurable W := by unfold W packet8ConnectingWeight; fun_prop
  refine Finset.sum_le_sum fun c _ => ENNReal.tsum_le_tsum fun o => ?_
  let v := selectedPlaneRunOccurrenceMeasure D g V j o c - C j o c
  have h : (∫⁻ x, W x ∂(v.map (PlaneContract.displacement D)).variation) ≤
      ∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y) ∂v.variation := by
    refine (lintegral_mono' VectorMeasure.variation_map_le (le_refl W)).trans ?_
    rw [lintegral_map hw hπ]
    exact lintegral_mono (p180PlaneWeight_le_steiner D ha hκ hcap j)
  unfold p180PlaneRest p180Marked
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  exact mul_le_mul' le_rfl h

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
