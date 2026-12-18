-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TiltedIsing.Impl.Transfer.PhysicalSosPalmWeights
public import TiltedIsing.Impl.Transfer.PhysicalPalmLimit
public import TiltedIsing.Impl.Transfer.PhysicalSosJointStationarity
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # Common-root physical SOS laws

§6.4 [`sec:sos-physical-limit`]. The three stages are observed
using the same vertical translation. The finite-volume law is the
pushforward of the original physical Gibbs atoms.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The physical SOS history in the source order, final, intermediate, reference. -/
abbrev SosPhysicalTriple := Fin 3 → HexCoord → ℤ

/-- The actual atom in the common reference-rooted section. -/
def sosPhysicalTripleOfAtom {n Θ₁ Θ₂ : ℕ+} (S : PhysicalSosRoot n Θ₁ Θ₂) :
    SosPhysicalTriple :=
  physicalSosHistoryHeights (physicalSosPalmCommonRoot S).1.1

/-- The actual common-rooted Gibbs law for the three physical fields. -/
def sosPhysicalTripleMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Measure SosPhysicalTriple :=
  TiltedIsing.gibbsLaw (TiltedIsing.sosHeights n Θ₁ Θ₂)
    (fun S => (physicalHmsosExcessEnergy n Θ₁ Θ₂ S : ℝ))
    (fun S => physicalSosHistoryHeights
      (physicalHmsosTranslate (0, 0, -physicalSosFinalHeight S 0) S)) β

theorem sosPhysicalTripleMeasure_isProbabilityMeasure (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) : IsProbabilityMeasure (sosPhysicalTripleMeasure β n Θ₁ Θ₂) :=
  TiltedIsing.gibbsLaw_isProbabilityMeasure_of_summable _ _ _ β
    (physicalSos_partition_summable β hβ n Θ₁ Θ₂)
    (TiltedIsing.sosHeights_nonempty n Θ₁ Θ₂)

/-- The common-rooted finite-volume law as a probability measure. -/
def sosPhysicalTripleLaw (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    ProbabilityMeasure SosPhysicalTriple :=
  ⟨sosPhysicalTripleMeasure β n Θ₁ Θ₂, sosPhysicalTripleMeasure_isProbabilityMeasure β hβ n Θ₁ Θ₂⟩

/-- Recover the final height rooted at its own origin, Theorem 6.2 [`thm:sos-gff-complete`]. -/
def sosPhysicalSelfRoot (p : SosPhysicalTriple) : HexCoord → ℤ :=
  fun z => p 0 z - p 0 0

theorem sosPhysicalSelfRoot_measurable : Measurable sosPhysicalSelfRoot := by
  unfold sosPhysicalSelfRoot
  fun_prop

/-- The source final-height Gibbs law is exactly the self-rooted marginal
of the common-rooted triple, at each finite volume. -/
theorem sosPhysicalTripleMeasure_selfRoot (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    (sosPhysicalTripleMeasure β n Θ₁ Θ₂).map sosPhysicalSelfRoot = physicalSosLaw β n Θ₁ Θ₂ := by
  unfold sosPhysicalTripleMeasure physicalSosLaw TiltedIsing.gibbsLaw
  simp only [Measure.map_smul _ sosPhysicalSelfRoot_measurable.aemeasurable,
    Measure.map_sum sosPhysicalSelfRoot_measurable.aemeasurable,
    Measure.map_dirac' sosPhysicalSelfRoot_measurable]
  congr 2
  funext S
  congr 2
  funext z
  have hzero := S.2.1
  change S.1 (z.1 - 0, z.2 - 0) + -physicalSosFinalHeight S.1 0 -
    (S.1 (0, 0) + -physicalSosFinalHeight S.1 0) = S.1 z
  simpa only [sub_zero, Prod.mk.eta, add_sub_add_right_eq_sub, sub_eq_self] using hzero

/-- Physical shift with the reference height subtracted from all stages,
§6.4 [`sec:sos-physical-limit`]; Theorem 6.2 [`thm:sos-gff-complete`]. -/
def sosPhysicalTripleShift (v : HexCoord) (p : SosPhysicalTriple) : SosPhysicalTriple :=
  fun j z => p j (z + v) - p 2 v

theorem sosPhysicalTripleShift_measurable (v : HexCoord) :
    Measurable (sosPhysicalTripleShift v) := by
  unfold sosPhysicalTripleShift
  fun_prop

/-- Applying the common-root atom subtracts the same original reference
height from all three stage heights. -/
theorem sosPhysicalTripleOfAtom_apply {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) (j : Fin 3) (z : HexCoord) :
    sosPhysicalTripleOfAtom S j z = physicalSosHistoryHeights S.1 j z -
      physicalSosFinalHeight S.1 0 := by
  change physicalSosHistoryHeights
    (physicalHmsosTranslate (0, 0, -physicalSosFinalHeight S.1 0) S.1) j z = _
  rw [physicalSosHistoryHeights_translate n Θ₁ Θ₂ S.1 S.2.2]
  simp [physicalHmsosTranslate, sub_eq_add_neg]

/-- Physical rerooting of Gibbs atoms induces the common shift of their
three fields, with the original reference height removed. -/
theorem sosPhysicalTripleOfAtom_reroot {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) (v : HexCoord) :
    sosPhysicalTripleOfAtom (physicalSosReroot v S) =
      sosPhysicalTripleShift v (sosPhysicalTripleOfAtom S) := by
  have he : (physicalSosReroot v S).1 =
      physicalHmsosTranslate (-v.1, -v.2, -S.1 v) S.1 := by
    funext z
    simp [physicalSosReroot_apply, physicalHmsosTranslate, Prod.add_def, sub_eq_add_neg]
  funext j z
  simp only [sosPhysicalTripleShift, sosPhysicalTripleOfAtom_apply]
  rw [he, physicalSosHistoryHeights_translate n Θ₁ Θ₂ S.1 S.2.2]
  have href := (physicalSosSorting_translate n Θ₁ Θ₂ S.1 S.2.2 (-v.1, -v.2, -S.1 v)).2
  change physicalSosFinalHeight (physicalHmsosTranslate (-v.1, -v.2, -S.1 v) S.1) =
    physicalHmsosTranslate (-v.1, -v.2, -S.1 v) (physicalSosFinalHeight S.1) at href
  rw [href]
  have hj : physicalSosHistoryHeights S.1 2 = physicalSosFinalHeight S.1 := rfl
  rw [hj]
  simp only [physicalHmsosTranslate, Prod.fst_zero, Prod.snd_zero, sub_neg_eq_add,
    zero_add, Prod.add_def, Prod.mk.eta]
  omega

/-- Finite-volume stationarity of the actual common-rooted SOS law
under physical shifts, §6.4 [`sec:sos-physical-limit`]. -/
theorem sosPhysicalTripleMeasure_stationary (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (v : HexCoord) :
    MeasurePreserving (sosPhysicalTripleShift v)
      (sosPhysicalTripleMeasure β n Θ₁ Θ₂) (sosPhysicalTripleMeasure β n Θ₁ Θ₂) := by
  classical
  have hv := sosPhysicalTripleShift_measurable v
  refine ⟨hv, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hv hE]
  have h := hE.preimage hv
  let w (S : PhysicalSosRoot n Θ₁ Θ₂) := ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ S)
  have hsum (D : Set SosPhysicalTriple) (hD : MeasurableSet D) :
      sosPhysicalTripleMeasure β n Θ₁ Θ₂ D =
        (∑' S, w S)⁻¹ * ∑' S : PhysicalSosRoot n Θ₁ Θ₂,
          if sosPhysicalTripleOfAtom S ∈ D then w S else 0 := by
    unfold sosPhysicalTripleMeasure TiltedIsing.gibbsLaw
    simp only [Measure.smul_apply, Measure.sum_apply _ hD, Measure.dirac_apply' _ hD,
      smul_eq_mul, Set.indicator]
    congr 1
    apply tsum_congr
    intro S
    change w S * (if sosPhysicalTripleOfAtom S ∈ D then 1 else 0) = _
    split <;> simp_all
  rw [hsum _ h, hsum _ hE]
  congr 1
  let e : PhysicalSosRoot n Θ₁ Θ₂ ≃ PhysicalSosRoot n Θ₁ Θ₂ := physicalSosRerootEquiv v
  refine (tsum_congr fun S => ?_).trans
    (e.tsum_eq (fun S => if sosPhysicalTripleOfAtom S ∈ E then w S else 0))
  change (if sosPhysicalTripleShift v (sosPhysicalTripleOfAtom S) ∈ E then w S else 0) =
    if sosPhysicalTripleOfAtom (physicalSosReroot v S) ∈ E then w (physicalSosReroot v S) else 0
  rw [sosPhysicalTripleOfAtom_reroot]
  simp [w, physicalSosReroot_weight]

/-- Physical observations on a fixed finite base window, §6.4 [`sec:sos-physical-limit`]. -/
def sosPhysicalTripleWindow (F : Finset HexCoord) (p : SosPhysicalTriple) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ × ℤ :=
  fun z => (p 0 z.1, p 1 z.1, p 2 z.1)

theorem sosPhysicalTripleWindow_continuous (F : Finset HexCoord) :
    Continuous (sosPhysicalTripleWindow F) := by
  unfold sosPhysicalTripleWindow
  fun_prop

/-- Local convergence of the actual rooted triples for every winding
sequence and every fixed window, §6.4 [`sec:sos-physical-limit`]. -/
def SosPhysicalTripleLocalLimit (β θ₁ θ₂ : ℝ) (μ : ProbabilityMeasure SosPhysicalTriple) : Prop :=
  ∀ hβ : 0 < β, ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    ∀ F : Finset HexCoord,
      Tendsto (fun k => (sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
        (sosPhysicalTripleWindow F))
        atTop (𝓝 (μ.map (sosPhysicalTripleWindow F)))

end
end TiltedIsing.Impl.Transfer
end
