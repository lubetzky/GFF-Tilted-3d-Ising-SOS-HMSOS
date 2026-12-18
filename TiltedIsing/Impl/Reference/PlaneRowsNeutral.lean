-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFlavourConservation
public import TiltedIsing.Impl.Reference.PlaneRowsZero
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import Mathlib.Tactic

/-! # The flavour neutrality invariant of the plane shell rows

Step (b4-leaf), flavour charge conservation. A family of rows is `PlaneRowsNeutral` if
every row either has flavour neutral colours or is the zero measure. The invariant passes through
one plane shell step `nativePositionShellCoefficients` (`planeRowsNeutral_shellCoefficients`): a
carried row is a Taylor trim of an input row; a contracted tuple has a neutral retained word by the
conservation of the flavour charge along the contracted pairs
(`NativePositionRetainedSubset.coefficient_eq_zero_of_not_neutral`), or a vanishing incoming
coefficient; the local contacts are supplied. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Every row of a labelled family either has flavour neutral colours or vanishes. -/
@[expose] def PlaneRowsNeutral (D : AdaptedInfraredCutoffData) {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (U : NativePositionWords labels) : Prop :=
  ∀ m (i : I m), PlaneFlavourNeutral D (labels.colors m i) ∨ U m i = 0

/-- The finite mass of the placed history densities of a retained subset: each placed density is
integrable against the incoming variation and the line displacements. -/
@[expose] def PlaneHistoryMass (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r : ℕ}
    {f src : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r + 1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) : Prop :=
  ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
    Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
        (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
        (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
        H.1.val H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct U).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))

section

variable {r : ℕ} {f src : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}

/-- For flavour neutral incoming blocks, the plane coefficient of a retained subset with
non-neutral colours vanishes. -/
theorem NativePositionRetainedSubset.coefficient_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (K : NativePositionRetainedSubset f β) (root : Fin (r + 1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r + 1) → ℂ) (orderFactor : ℂ)
    (hblocks : ∀ v, PlaneFlavourNeutral D (β v)) (hK : ¬ PlaneFlavourNeutral D K.colors)
    (hint : PlaneHistoryMass D g j K root dirs U
      (orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2))) :
    K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale
      orderFactor = 0 :=
  K.planeHistoryRowSum_eq_zero_of_not_neutral D g j hz hblocks hK root dirs keepSource
    (.inl ⟨0, K.degree_pos⟩) U _ hint

/-- The plane coefficient of a retained subset vanishes if an incoming coefficient does. -/
theorem NativePositionRetainedSubset.coefficient_eq_zero_of_exists_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {m : ℕ} (K : NativePositionRetainedSubset f β)
    (root : Fin (r + 1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r + 1) → ℂ) (orderFactor : ℂ) (v : Fin (r + 1)) (hv : U v = 0) :
    K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale
      orderFactor = 0 :=
  planeHistoryRowSum_eq_zero_of_exists_zero D g j K.occurrences K.pick root _ _ dirs keepSource
    (.inl ⟨0, K.degree_pos⟩) U _ v hv

end

section Shell

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
  (contacts : NativePositionWordLabels C)

/-- The scalar factor of a contracted tuple in `nativePositionShellCoefficients`: the order factor
and the input field scalings. -/
@[expose] noncomputable def planeShellWickInputScale (markedInputDivisor : ℂ) (m : Fin 2) {r : ℕ}
    (i : Fin (r + 1)) : ℂ :=
  if nativePositionTupleSector m i = 0 then (1 : ℂ) else markedInputDivisor⁻¹

/-- One plane shell step preserves the flavour neutrality invariant.  The hypotheses are the finite
variation of the incoming rows, the finite mass of the placed history densities of the contracted
tuples of flavour neutral rows whose retained word is not neutral, the invariant for the incoming
rows, and the invariant for the local contact rows. -/
theorem planeRowsNeutral_shellCoefficients
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (trimGeometry : NativePositionTrimGeometry) (markedInputDivisor ordinaryOutputDivisor : ℂ)
    (U : NativePositionWords labels) (localRows : NativePositionWords contacts)
    [hfin : ∀ m i, IsFiniteMeasure (U m i).variation]
    (hU : PlaneRowsNeutral D labels U) (hloc : PlaneRowsNeutral D contacts localRows)
    (hint : ∀ (m : Fin 2) (r : ℕ) (p : NativePositionShellTuple I m r)
      (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))),
      (∀ i, PlaneFlavourNeutral D (labels.colors _ (p i))) → ¬ PlaneFlavourNeutral D K.colors →
        PlaneHistoryMass D g j K 0 (fun i => labels.directions _ (p i))
          (fun i => U _ (p i))
          ((if m = 0 then ((r + 1 : ℕ) : ℂ)⁻¹ else 1) * (r.factorial : ℂ)⁻¹ *
            ∏ i, planeShellWickInputScale markedInputDivisor m i ^ (labels.degree _ (p i) / 2))) :
    PlaneRowsNeutral D (nativePositionShellWordLabels labels contacts)
      (nativePositionShellCoefficients labels contacts (nativePositionShellGeometryP D g j)
        trimGeometry markedInputDivisor ordinaryOutputDivisor U localRows) := by
  intro m l
  cases l with
  | carry i b =>
    rcases hU m i with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change _ • (nativePositionCarryTrim labels i).measure trimGeometry _ b = 0
      rw [h, smul_zero, NativePositionTrim.measure_zero _ _ b, smul_zero]
  | wick r p K contracted b =>
    by_cases hK : PlaneFlavourNeutral D K.colors
    · exact Or.inl hK
    · refine Or.inr ?_
      change _ • (K.trim _ _).measure trimGeometry (K.coefficient (nativePositionShellGeometryP D g j)
        0 (fun i => labels.directions _ (p i)) nativePositionTupleSource (fun i => U _ (p i))
        (planeShellWickInputScale markedInputDivisor m)
        (if m = 0 then ((r + 1 : ℕ) : ℂ)⁻¹ else 1)) b = 0
      have hcoef : K.coefficient (nativePositionShellGeometryP D g j) 0
          (fun i => labels.directions _ (p i)) nativePositionTupleSource (fun i => U _ (p i))
          (planeShellWickInputScale markedInputDivisor m)
          (if m = 0 then ((r + 1 : ℕ) : ℂ)⁻¹ else 1) = 0 := by
        by_cases hall : ∀ i, PlaneFlavourNeutral D (labels.colors _ (p i))
        · exact K.coefficient_eq_zero_of_not_neutral D g j hz 0 _ _ _ _ _ hall hK
            (hint m r p K hall hK)
        · obtain ⟨i, hi⟩ := not_forall.mp hall
          exact K.coefficient_eq_zero_of_exists_zero D g j 0 _ _ _ _ _ i
            ((hU _ (p i)).resolve_left hi)
      rw [hcoef, NativePositionTrim.measure_zero _ _ b, smul_zero]
  | contact i => exact hloc m i

end Shell

end TiltedIsing.Impl.Reference.Packet7R1
