-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetRouteA
import Mathlib.Tactic

/-! # The four route-A hypotheses on the actual run 

Route A (`MarkedBudgetRouteA.lean`, `p180MarkedBudget_of_selectedCost`) consumes four
inputs, `hl`, `hv`, `he`, `hm`, on a lattice subtraction family `A`, a plane subtraction family
`C` and the two sums `H`, `N` of the two pure local trees. The source is §5.7.1 [`sec:sharp-source-flow`]
(`eq:smooth-source-kernel-comparison` and the paragraph preceding it): the common local trees are
identified on the band by Poisson summation and then removed before the variation is taken.

This file proves the parts of `hl`, `hv` and `he` that do not depend on the choice of the pure
trees (`p180NativeSplit_of_rows`, `p180PlaneSplit_of_pure`, `p180SplitOnBand_of_readouts`), and
assembles them with route A into `p180MarkedBudget_of_pureTrees`. What is not proved is stated
as named hypotheses: the lattice occurrence expansion `NativeRows` (a conclusion of
`p180NativeDensity_hasSum_of_majorant`), the full plane readout `FullReadout` (the
multiplier is the Fourier readout of the run's pair measure), the pure agreement
`PureAgree` (`lem:all-order-reference-sampling`) and the weighted path
estimate `hpath` of `p180SelectedCost_of_path`. -/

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

/-- The pair measure of the plane: push the signed occurrence measure to the displacement and
multiply by the scale `(r₀/2)²/2` of `PlaneContract.pairSet`. -/
def p180PairPush (D : AdaptedInfraredCutoffData) (μ : ComplexMeasure Y) : ComplexMeasure E :=
  ((((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) • μ.map (PlaneContract.displacement D))

theorem measurable_displacement (D : AdaptedInfraredCutoffData) :
    Measurable (PlaneContract.displacement D) :=
  (PlaneContract.physical D).continuous.measurable.comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

theorem pairSet_eq_pairPush (D : AdaptedInfraredCutoffData) (μ : ComplexMeasure Y) {S : Set E}
    (hS : MeasurableSet S) :
    PlaneContract.pairSet D μ S = p180PairPush D μ S := by
  simp only [PlaneContract.pairSet, p180PairPush, smul_apply,
    VectorMeasure.map_apply _ (measurable_displacement D) hS, smul_eq_mul]

theorem p180PairPush_variation_le (D : AdaptedInfraredCutoffData) (μ : ComplexMeasure Y) :
    (p180PairPush D μ).variation univ ≤
      ‖(((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2)‖ₑ * μ.variation univ :=
  (referencePlanar_variation_smul_univ_le _ _).trans
    (mul_le_mul' le_rfl (referencePlanar_variation_map_univ_le _ (measurable_displacement D)))

/-- **`hv`.** On the actual plane run `V` with its setwise step, the full pair measure of the
 pair row and the sum `N` of the pure occurrences `C` exist, with the exact setwise splitting
`p180PlaneSplit`; `M` is the pair measure of the run, and every unit-bounded test passes through
the occurrence sum. The inputs are the finiteness of the total variation of the run's pair row (a
field of `PlaneContract.shellIdentification`) and of the pure occurrences; no choice of the
pure family is made. -/
theorem p180PlaneSplit_of_pure (D : AdaptedInfraredCutoffData) (g : ℝ) (V : PlaneContract.State)
    (C : ℕ → Occ → Col → ComplexMeasure Y) (hstep : PlaneContract.setwiseStep D g V)
    (hV : ∀ j c, IsFiniteMeasure (V j 0 2 Fin.elim0 c).variation)
    (hC : ∀ j c, (∑' o, (C j o c).variation univ) ≠ ⊤) :
    ∃ N : ℕ → Col → ComplexMeasure E,
      p180PlaneSplit D g V C (fun j c => p180PairPush D (V j 0 2 Fin.elim0 c)) N ∧
      ∀ j c (F : E → ℂ), Measurable F → (∀ y, ‖F y‖ = 1) →
        HasSum (fun o => ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; p180PairPush D (C j o c)])
          (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; N j c]) := by
  let _ : Countable Occ := selectedP180ShapeHistory_countable
  have hfin (j c) : (∑' o, (p180PairPush D (C j o c)).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (show ‖(((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2)‖ₑ ≠ ⊤ from
        enorm_ne_top) (hC j c)) ?_
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun o => p180PairPush_variation_le D _
  choose N hN hF using fun j c =>
    p180CountableSumPairMeasures (fun o => p180PairPush D (C j o c)) (hfin j c)
  refine ⟨N, ⟨hstep, fun j c => ⟨?_, ?_, fun S hS => ⟨?_, ?_⟩⟩⟩, fun j c F hm hn => hF j c F hm hn⟩
  · refine ⟨lt_of_le_of_lt (p180PairPush_variation_le D _)
      (ENNReal.mul_lt_top enorm_lt_top ?_)⟩
    exact (hV j c).measure_univ_lt_top
  · have hv : (N j c).variation ≤ Measure.sum (fun o => (p180PairPush D (C j o c)).variation) := by
      apply VectorMeasure.variation_le_of_forall_enorm_le
      intro S hS
      rw [Measure.sum_apply _ hS, ← (hN j c S).tsum_eq]
      exact enorm_tsum_le_tsum_enorm.trans
        (ENNReal.tsum_le_tsum fun _ => VectorMeasure.enorm_measure_le_variation _ _)
    refine ⟨lt_of_le_of_lt ((Measure.le_iff'.mp hv univ).trans_eq (Measure.sum_apply _ .univ))
      (lt_top_iff_ne_top.mpr (hfin j c))⟩
  · exact (pairSet_eq_pairPush D _ hS).symm
  · simpa only [pairSet_eq_pairPush D _ hS] using hN j c S

/-- The lattice occurrence expansion of the native shell pair, row by row: the two source
derivatives at the pair of edges `(z, c 0)`, `(0, c 1)` are the sum of the actual running-vacuum
occurrence densities (`p180NativeDensity`). -/
def P180NativeRows {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  ∀ j (c : Col) (z : Z), HasSum (fun u : Idx => p180NativeDensity T j u c z)
    (T.shellPair j ![(z, c 0), (0, c 1)] / 2)

/-- The Taylor majorant of the running-vacuum occurrence rows at each pair of edges: an analytic
radius `R`, a degree constant `L` with `L |E| R ≤ 1/2` and the summable ordered rows bounded by
`L^m`.  It is the hypothesis of `p180NativeDensity_hasSum_of_majorant`; its producer is the
weighted-arity bound `sourceRGRunningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets`, whose
instantiation at the native trajectory is not proved here. -/
def P180NativeMajorant {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  ∀ j (c : Col) (z : Z),
    let e : Fin 2 → CoefficientRgEdge := ![(z, c 0), (0, c 1)]
    let S := coefficientRgSourceTupleSupport e
    ∃ L R : ℝ, 0 < R ∧ 0 ≤ L ∧ L * (S.card : ℝ) * R ≤ 1 / 2 ∧
      (∀ u, AnalyticOnNhd ℂ (p180NativeTerm T j u S) (Metric.ball 0 R)) ∧
      ∀ (m : ℕ) (v : Fin m → S),
        let a u := ‖coefficientRgSourceTaylorReadout (p180NativeTerm T j u S) v‖
        Summable a ∧ ∑' u, a u ≤ L ^ m

theorem p180NativeRows_of_majorant {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d) (h : P180NativeMajorant T) :
    P180NativeRows T := by
  intro j c z
  obtain ⟨L, R, hR, hL, hLR, ha, hm⟩ := h j c z
  exact p180NativeDensity_hasSum_of_majorant T j c z hR hL hLR ha hm

/-- **`hl`.**  Given the occurrence expansion of the full shell and a summable lattice subtraction
family `A`, put `H = 2 ∑' A`; the two clauses of `p180NativeSplit` hold. -/
theorem p180NativeSplit_of_rows {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hrows : P180NativeRows T)
    (A : ℕ → Idx → Col → Z → ℂ) (hA : ∀ j c z, Summable fun u : Idx => A j u c z) :
    p180NativeSplit T A (fun j c z => 2 * ∑' u : Idx, A j u c z) := by
  intro j c z
  refine ⟨hrows j c z, ?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  exact (hA j c z).hasSum

/-- The full plane readout: on the band, the Fourier readout at the native momentum `k = R p` of the
pair measure of the run's pair row is the multiplier `U` (`Packet8PlaneShellMultiplier`). It
is the vector-measure form of `packet8PlaneShellMultiplier_of_labelled` combined with
`PlaneContract.shellIdentification` and `plane_eqOn_of_two_readouts`. This statement is
not proved here. -/
def P180FullReadout (D : AdaptedInfraredCutoffData) (V : PlaneContract.State) (r : ℝ)
    (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) : Prop :=
  ∀ j i t (p : E), p ∈ Metric.ball 0 r →
    let k := packet8Refl p
    let q : E := WithLp.toLp 2 ![k.1, k.2]
    p180Read id (p180PairPush D (V j 0 2 Fin.elim0 ![i, t])) q = U j i t k

/-- The agreement of the two pure local sums on the band (§5.7.1 [`sec:sharp-source-flow`],
`lem:all-order-reference-sampling`): the occurrence-wise plane readouts of the pure measures `C`
sum, at the reflected momentum, to the lattice multiplier of the pure lattice sum `2 ∑' A`.  This
is the Poisson summation identification of the common local trees; it is not proved here. -/
def P180PureAgree (D : AdaptedInfraredCutoffData) (C : ℕ → Occ → Col → ComplexMeasure Y)
    (A : ℕ → Idx → Col → Z → ℂ) (r : ℝ) : Prop :=
  ∀ j i t (p : E), p ∈ Metric.ball 0 r →
    let k := packet8Refl p
    let q : E := WithLp.toLp 2 ![k.1, k.2]
    HasSum (fun o : Occ => p180Read id (p180PairPush D (C j o ![i, t])) q)
      (latticeMultiplier (fun z : Z => 2 * ∑' u : Idx, A j u ![i, t] z) p)

/-- **`he`.**  The full readout and the pure agreement give `p180SplitOnBand` for the measures
`M`, `N` of `p180PlaneSplit_of_pure`, with `H = 2 ∑' A`. -/
theorem p180SplitOnBand_of_readouts (D : AdaptedInfraredCutoffData) {r : ℝ}
    (V : PlaneContract.State) (C : ℕ → Occ → Col → ComplexMeasure Y)
    (A : ℕ → Idx → Col → Z → ℂ) (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (N : ℕ → Col → ComplexMeasure E)
    (hN : ∀ j c (F : E → ℂ), Measurable F → (∀ y, ‖F y‖ = 1) →
      HasSum (fun o => ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; p180PairPush D (C j o c)])
        (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; N j c]))
    (hfull : P180FullReadout D V r U) (hagree : P180PureAgree D C A r) :
    p180SplitOnBand r (fun j c z => 2 * ∑' u : Idx, A j u c z)
      (fun j c => p180PairPush D (V j 0 2 Fin.elim0 c)) N U := by
  intro j i t p hp
  refine ⟨hfull j i t p hp, ?_⟩
  dsimp only
  have hc : Continuous (packet8ForwardPhase (WithLp.toLp 2 ![(packet8Refl p).1, (packet8Refl p).2] : E)) := by
    unfold packet8ForwardPhase; fun_prop
  have h := (hN j ![i, t] _ hc.measurable (fun y => Complex.norm_exp_I_mul_ofReal _)).mul_left 2
  exact h.unique (hagree j i t p hp)

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
  (T : Packet8NativeTrajectoryAt hb hx w d)

/-- **Route A on the actual run, conditional on four named inputs.** The structural parts of
`hl`, `hv`, `he` and `hm` are discharged (`p180NativeSplit_of_rows`, `p180PlaneSplit_of_pure`,
`p180SplitOnBand_of_readouts`, `p180SelectedCost_of_path`). The remaining inputs are
`NativeRows T`, `FullReadout`, `PureAgree` and the weighted path estimate `hpath`;
the pure families `A`, `C` are arbitrary with summable rows, finite plane mass and these four
properties. This is a conditional result, not the budget itself. -/
theorem p180MarkedBudget_of_pureTrees {g r a loss : ℝ} {c : Fin 3 → Bool → ℂ}
    {A : ℕ → Idx → Col → Z → ℂ} {C : ℕ → Occ → Col → ComplexMeasure Y}
    {V : PlaneContract.State} {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (ha : 0 < a) (hr : 0 < r) (hlat : T.ShellPointwise)
    (hpl : Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c U)
    (hrows : P180NativeRows T) (hA : ∀ j c z, Summable fun u : Idx => A j u c z)
    (hstep : PlaneContract.setwiseStep T.native g V)
    (hV : ∀ j c, IsFiniteMeasure (V j 0 2 Fin.elim0 c).variation)
    (hC : ∀ j c, (∑' o, (C j o c).variation univ) ≠ ⊤)
    (hfull : P180FullReadout T.native V r U) (hagree : P180PureAgree T.native C A r)
    (K : ℝ≥0) (hloss : loss ≤ 3/128)
    (hpath : ∀ j, p180SelectedCost T g a V A C j ≤ ENNReal.ofReal
      ((K : ℝ) * (2 : ℝ) ^ (loss * (j : ℝ)) * (decay (1/4)^j +
        ∑ l ∈ Finset.range (j+1), decay (1/4)^(j-l) * decay (1/32)^l))) :
    ∃ (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (P : ℕ → Packet9ScalarGroups 1 E)
      (Q : ℕ → Fin 3 → Fin 3 → E → ℂ), 0 < r ∧
      selectedLatticeMarkedExpansion T r L Q ∧ selectedPlaneMarkedExpansion T g r c U P Q ∧
      Packet8MarkedWeightedBudget T.native.shell a B L P := by
  obtain ⟨N, hv, hN⟩ := p180PlaneSplit_of_pure T.native g V C hstep hV hC
  obtain ⟨B, hB⟩ := p180SelectedCost_of_path T K hloss hpath
  obtain ⟨L, P, Q, h⟩ := p180MarkedBudget_of_selectedCost T B ha hr hlat hpl
    (p180NativeSplit_of_rows T hrows A hA) hv
    (p180SplitOnBand_of_readouts T.native V C A U N hN hfull hagree) hB
  exact ⟨B, L, P, Q, h⟩

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
