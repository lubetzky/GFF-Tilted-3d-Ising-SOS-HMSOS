-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicQuotientCarrier
public import TiltedIsing.Impl.Interface.FirstFiberHistoryReference
public import TiltedIsing.Impl.Lozenge.FootprintBase

/-! # Actual periodic HMSOS activities on the transverse torus

See the proof of Proposition 3.10 [`prop:periodic-witness`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The configurations are actual periodic
one-step fibers with the two transverse HMSOS monotonicities. The
unconditional quotient activity theorem controls this constrained fiber
by dropping the extra monotonicities. No support-cardinality model is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
noncomputable section
open scoped Classical

/-- The actual physical reference in sorting-last coordinates. -/
def PeriodicFootprintReference.sortSpin {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : Cube → Bool :=
  fun c => φ.spin (footprintSortCube c)

/-- Rotation of the reference preserves coordinate monotonicity. -/
theorem PeriodicFootprintReference.sortSpin_monotone {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : Monotone3 φ.sortSpin := by
  intro c i hc
  fin_cases i
  · simpa [sortSpin,footprintSortCube,TiltedIsing.unitVec,Prod.sub_def] using
      φ.monotone (footprintSortCube c) 1 hc
  · simpa [sortSpin,footprintSortCube,TiltedIsing.unitVec,Prod.sub_def] using
      φ.monotone (footprintSortCube c) 2 hc
  · simpa [sortSpin,footprintSortCube,TiltedIsing.unitVec,Prod.sub_def] using
      φ.monotone (footprintSortCube c) 0 hc

/-- The sorting fibers keep their prescribed ends. -/
theorem PeriodicFootprintReference.sortSpin_ends {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : HasFiberEnds 2 φ.sortSpin := by
  intro c
  change HasEnds (fun z => φ.spin (z,c.1,c.2.1))
  exact φ.ends 0 (footprintSortCube c)

/-- The graph height is the actual sorting height of the reference. -/
theorem PeriodicFootprintReference.sortSpin_graph {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : IsGraphConfiguration φ.sortSpin := by
  apply graphConfiguration_of_verticalAntitone _ φ.sortSpin_ends
  intro c
  have hm := φ.sortSpin_monotone (stepCube c 2) 2
  have he : stepCube c 2 - TiltedIsing.unitVec 2 = c := by
    simp [stepCube,setCubeCoord,cubeCoord,TiltedIsing.unitVec,Prod.sub_def]
  rw [he] at hm
  cases h₁ : φ.sortSpin (stepCube c 2) <;> cases h₂ : φ.sortSpin c <;>
    simp_all

/-- All actual physical periods become precisely the generic quotient
periods; this is independent of the history radius. -/
theorem PeriodicFootprintReference.sortSpin_periodic {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (p : (periodicFootprintQuotient n Θ₁ Θ₂).periods) (c : Cube) :
    φ.sortSpin (c + quotientPhysicalPeriod (periodicFootprintQuotient n Θ₁ Θ₂) p) =
      φ.sortSpin c := by
  obtain ⟨a,rfl⟩ := (transversePeriodEquiv n Θ₁ Θ₂).surjective p
  have he : footprintSortCube (c + quotientPhysicalPeriod (periodicFootprintQuotient n Θ₁ Θ₂)
      (transversePeriodEquiv n Θ₁ Θ₂ a)) =
      footprintSortCube c + physicalPeriods n Θ₁ Θ₂ a := by
    rw [← footprintSortCube_period n Θ₁ Θ₂ a]
    rfl
  change φ.spin (footprintSortCube _) = _
  rw [he]
  exact φ.periodic _ _ ⟨a,rfl⟩

/-- The actual height-offset reference on the existing transverse torus. -/
def PeriodicFootprintReference.quotientHeight {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    QuotientPeriodicHeight (periodicFootprintQuotient n Θ₁ Θ₂) :=
  quotientHeightOfGraph _ φ.sortSpin φ.sortSpin_graph φ.sortSpin_periodic

/-- The quotient reference represents exactly the physical reference. -/
theorem PeriodicFootprintReference.quotientHeight_spin {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    sosSpin φ.quotientHeight.val = φ.sortSpin :=
  sosSpin_quotientHeightOfGraph _ _ _ _

/-- Actual excess-weighted periodic HMSOS defect activity, including
noncontractible and whole-transverse-torus supports (the proof of Proposition 3.12 [`prop:mixed-envelopes`]).
The indicator restricts the actual quotient fiber to the two source
transverse monotonicities on its entire covering lattice. -/
def periodicHmsosDefectActivity {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : ENNReal :=
  ∑' σ : {s : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
      quotientFiberDefectSupport (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s =
        (D : Set (TransverseTorus n Θ₁ Θ₂))},
    if HMSOSLocalMonotonicity σ.val.val then
      ENNReal.ofReal (quotientFiberBoltzmannWeight β _ φ.quotientHeight σ.val) else 0

/-- Removing only the extra coordinate monotonicities bounds the actual
periodic HMSOS activity by the actual quotient one-step activity. -/
theorem periodicHmsosDefectActivity_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicHmsosDefectActivity φ β D ≤
      quotientDefectActivity β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight (D : Set (TransverseTorus n Θ₁ Θ₂)) := by
  apply ENNReal.tsum_le_tsum
  intro σ
  split_ifs <;> simp

/-- The source uniform quotient activity estimate applies to every
actual periodic HMSOS defect, without a radius-to-systole premise. -/
theorem periodicHmsosDefectActivity_bound :
    ∃ βₐ : ℝ, ∀ (β : ℝ), βₐ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂) (D : Finset (TransverseTorus n Θ₁ Θ₂)),
      periodicHmsosDefectActivity φ β D ≤ ENNReal.ofReal
        (2 * Real.exp (2 * Real.exp (-β / 64) *
          (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight D : ℝ) - β * D.card)) := by
  obtain ⟨βₐ,h⟩ := quotientOneStep_estimates_node.2.2.2.1
  exact ⟨βₐ,fun β hβ n Θ₁ Θ₂ φ D =>
    (periodicHmsosDefectActivity_le φ β D).trans (h β (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight D hβ)⟩

end
end TiltedIsing.Impl.Lozenge
