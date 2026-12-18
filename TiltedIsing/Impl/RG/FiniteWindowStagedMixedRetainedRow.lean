-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedHistoryDensity
public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedVertices
public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOccurrenceTest
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass

/-! # Outgoing measures of histories with several fixed direction vertices -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoRun

noncomputable section

/-- Place each input word at its own kernel positions and translate only
the specified ordinary words. -/
@[expose] def stagedMixedHistoryPlacement {w : Window} {r p : ℕ}
    (tt : Fin r → StagedTerm w) (o : Fin p ↪ Fin r)
    (y : ∀ i, Pos (tt i).f 0) (a : Fin p → ReferenceUVSquareTorus (stagedTorus w))
    (l : Σ i, Fin (tt i).f) : ℝ × ℝ :=
  letI : Fact (0 < stagedTorus w) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  y l.1 (.inl l.2) + referenceUV_squareCellLift (stagedTorus w) (stagedOrdinaryShift o a l.1)

/-- The position of each affected field occurrence is measurable in the
input positions and the independent ordinary shifts. -/
theorem stagedMixedHistoryPlacement_measurable {w : Window} {r p : ℕ}
    (tt : Fin r → StagedTerm w) (o : Fin p ↪ Fin r) (l : Σ i, Fin (tt i).f) :
    Measurable (fun x : (∀ i, Pos (tt i).f 0) × (Fin p → ReferenceUVSquareTorus (stagedTorus w)) =>
      stagedMixedHistoryPlacement tt o x.1 x.2 l) := by
  classical
  letI : Fact (0 < stagedTorus w) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let X := (∀ i, Pos (tt i).f 0) × (Fin p → ReferenceUVSquareTorus (stagedTorus w))
  have hi : Measurable (fun x : X => x.1 l.1) :=
    (measurable_pi_apply l.1 : Measurable (fun y : ∀ i, Pos (tt i).f 0 => y l.1)).comp measurable_fst
  have hy : Measurable (fun x : X => x.1 l.1 (.inl l.2)) :=
    (measurable_pi_apply ((Sum.inl l.2) : Fin (tt l.1).f ⊕ Fin 0)).comp hi
  have ha : Measurable (fun x : X => stagedOrdinaryShift o x.2 l.1) := by
    unfold stagedOrdinaryShift
    split
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact measurable_const
  exact hy.add ((referenceUV_squareCellLift_measurable _).comp ha)

/-- The signed density of the original Wick history on the mixed placement. -/
@[expose] def stagedMixedRetainedHistoryDensity_atPrescribedRatio (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (factor : ℂ) (x : (∀ i, Pos (tt i).f 0) × (Fin p → ReferenceUVSquareTorus (stagedTorus w))) : ℂ :=
  let b (l : Fin K.pairs) := K.pick (.inl l)
  let e (l : Fin K.pairs) := K.pick (.inr (.inl l))
  let χ (l : Fin K.pairs) := ((tt (b l).1).β (b l).2).1
  let ψ (l : Fin K.pairs) := ((tt (e l).1).β (e l).2).1
  let d (l : Fin K.pairs) := (tt (b l).1).dirs (b l).2
  let f (l : Fin K.pairs) := (tt (e l).1).dirs (e l).2
  let place := stagedMixedHistoryPlacement tt o x.1 x.2
  factor * nativePositionHistoryDensity K.occurrences
    (torusCovarianceAtRatio w.D ζ j w.L χ ψ (place ∘ b) (place ∘ e) d f) h.1.val h.2.val

/-- The signed history density specialized to the selected finite-window ratio. -/
@[expose] def stagedMixedRetainedHistoryDensity (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (factor : ℂ) (x : (∀ i, Pos (tt i).f 0) × (Fin p → ReferenceUVSquareTorus (stagedTorus w))) : ℂ :=
  let b (l : Fin K.pairs) := K.pick (.inl l)
  let e (l : Fin K.pairs) := K.pick (.inr (.inl l))
  let χ (l : Fin K.pairs) := ((tt (b l).1).β (b l).2).1
  let ψ (l : Fin K.pairs) := ((tt (e l).1).β (e l).2).1
  let d (l : Fin K.pairs) := (tt (b l).1).dirs (b l).2
  let f (l : Fin K.pairs) := (tt (e l).1).dirs (e l).2
  let place := stagedMixedHistoryPlacement tt o x.1 x.2
  factor * nativePositionHistoryDensity K.occurrences
    (torusCovarianceAtRatio w.D (zAt w g j) j w.L χ ψ (place ∘ b) (place ∘ e) d f) h.1.val h.2.val

/-- Keep the absolute positions of the labelled retained occurrences. -/
@[expose] def stagedMixedRetainedHistoryPositions {w : Window} {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (x : (∀ i, Pos (tt i).f 0) × (Fin p → ReferenceUVSquareTorus (stagedTorus w))) : Pos K.degree 0 :=
  Sum.elim (fun l => stagedMixedHistoryPlacement tt o x.1 x.2 (K.pick (.inr (.inr l)))) Fin.elim0

/-- The retained measure for one Wick history of the mixed tuple. Each
ordinary vertex is integrated against its own Haar shift. -/
@[expose] def stagedMixedRetainedHistoryRow_atPrescribedRatio (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (factor : ℂ) : VM K.degree 0 :=
  let T := stagedTorus w
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let μ := referenceUV_coefficientProduct (fun i => (tt i).kernel)
  let m : Measure (Fin p → ReferenceUVSquareTorus T) := Measure.pi fun _ => volume
  pinnedHistoryPushforward μ m (stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o K h factor)
    (stagedMixedRetainedHistoryPositions tt o K)

/-- The outgoing retained history measure on the selected finite-window ratio. -/
@[expose] def stagedMixedRetainedHistoryRow (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (factor : ℂ) : VM K.degree 0 :=
  let T := stagedTorus w
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let μ := referenceUV_coefficientProduct (fun i => (tt i).kernel)
  let m : Measure (Fin p → ReferenceUVSquareTorus T) := Measure.pi fun _ => volume
  pinnedHistoryPushforward μ m (stagedMixedRetainedHistoryDensity w g j tt o K h factor)
    (stagedMixedRetainedHistoryPositions tt o K)

/-- Testing the mixed history row pulls the test back to the same labelled
positions. Its total variation is bounded by the absolute density. -/
theorem stagedMixedRetainedHistoryRow_spec_atPrescribedRatio (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (factor : ℂ) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let μ := referenceUV_coefficientProduct (fun i => (tt i).kernel)
    let m : Measure (Fin p → ReferenceUVSquareTorus T) := Measure.pi fun _ => volume
    let out := stagedMixedRetainedHistoryPositions tt o K
    let ρ := stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o K h factor
    let row := stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o K h factor
    Measurable ρ ∧ IsFiniteMeasure row.variation ∧
      row.variation Set.univ ≤ ∫⁻ y, ∫⁻ a, ‖ρ (y,a)‖ₑ ∂m ∂μ.variation ∧
      ∀ (F : Pos K.degree 0 → ℂ), Measurable F → ∀ B : ℝ, (∀ z, ‖F z‖ ≤ B) →
        (∫ᵛ z, F z ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
          ∫ᵛ y, (∫ a, F (out (y,a)) * ρ (y,a) ∂m)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro T μ m out ρ row
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI : ∀ i, IsFiniteMeasure (tt i).kernel.variation := fun i => (tt i).finite_variation
  letI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  letI : IsFiniteMeasure m := by dsimp only [m]; infer_instance
  have hout : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact stagedMixedHistoryPlacement_measurable tt o _
    | inr l => exact l.elim0
  let b (l : Fin K.pairs) := K.pick (.inl l)
  let e (l : Fin K.pairs) := K.pick (.inr (.inl l))
  let χ (l : Fin K.pairs) := ((tt (b l).1).β (b l).2).1
  let ψ (l : Fin K.pairs) := ((tt (e l).1).β (e l).2).1
  let d (l : Fin K.pairs) := (tt (b l).1).dirs (b l).2
  let f (l : Fin K.pairs) := (tt (e l).1).dirs (e l).2
  let pos (x : (∀ i, Pos (tt i).f 0) × (Fin p → ReferenceUVSquareTorus T)) :=
    ((fun l => stagedMixedHistoryPlacement tt o x.1 x.2 (b l)),
      (fun l => stagedMixedHistoryPlacement tt o x.1 x.2 (e l)))
  letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  obtain ⟨hCov, A, hA, hCovIn⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L ζ j χ ψ d f
  have hpos : Measurable pos :=
    (Measurable.of_eval fun l => stagedMixedHistoryPlacement_measurable tt o (b l)).prodMk
      (Measurable.of_eval fun l => stagedMixedHistoryPlacement_measurable tt o (e l))
  let density (M : Matrix (Fin K.pairs) (Fin K.pairs) ℂ) :=
    factor * nativePositionHistoryDensity K.occurrences M h.1.val h.2.val
  have hDensity : Continuous density :=
    (continuous_nativePositionHistoryDensity K.occurrences h.1.val h.1.property h.2.val).const_mul factor
  change Continuous (fun z : (Fin K.pairs → ℝ × ℝ) × (Fin K.pairs → ℝ × ℝ) =>
    torusCovarianceAtRatio w.D ζ j w.L χ ψ z.1 z.2 d f) at hCov
  let cov (x : (∀ i, Pos (tt i).f 0) × (Fin p → ReferenceUVSquareTorus T)) :=
    torusCovarianceAtRatio w.D ζ j w.L χ ψ (pos x).1 (pos x).2 d f
  have hcov : Measurable cov := hCov.measurable.comp hpos
  have hρ : Measurable ρ := hDensity.measurable.comp hcov
  have hρI : Integrable ρ (μ.variation.prod m) :=
    finiteWindowHistoryDensity_integrable _ cov hcov density hDensity A hA
      (fun x => hCovIn (pos x))
  have hSpec := pinnedHistoryPushforward_spec μ m ρ hρ hρI out hout
  refine ⟨hρ, hSpec.1, ?_, hSpec.2.2⟩
  rw [← lintegral_prod _ hρ.enorm.aemeasurable]
  have hBound := hSpec.2.1 (fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at hBound
  exact hBound

/-- The retained history read and variation price on the selected ratio. -/
theorem stagedMixedRetainedHistoryRow_spec (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
    (factor : ℂ) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let μ := referenceUV_coefficientProduct (fun i => (tt i).kernel)
    let m : Measure (Fin p → ReferenceUVSquareTorus T) := Measure.pi fun _ => volume
    let out := stagedMixedRetainedHistoryPositions tt o K
    let ρ := stagedMixedRetainedHistoryDensity w g j tt o K h factor
    let row := stagedMixedRetainedHistoryRow w g j tt o K h factor
    Measurable ρ ∧ IsFiniteMeasure row.variation ∧
      row.variation Set.univ ≤ ∫⁻ y, ∫⁻ a, ‖ρ (y,a)‖ₑ ∂m ∂μ.variation ∧
      ∀ (F : Pos K.degree 0 → ℂ), Measurable F → ∀ B : ℝ, (∀ z, ‖F z‖ ≤ B) →
        (∫ᵛ z, F z ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
          ∫ᵛ y, (∫ a, F (out (y,a)) * ρ (y,a) ∂m)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  stagedMixedRetainedHistoryRow_spec_atPrescribedRatio w (zAt w g j) j tt o K h factor

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
