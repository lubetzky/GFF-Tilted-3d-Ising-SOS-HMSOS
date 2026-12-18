-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusAnchorHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Torus measure of the bare fundamental cell

The restricted planar Haar measure used in the pinned bare construction
pushes to Haar measure on the continuum square torus. Re-pinning is
therefore compatible with this base law for all bare sites together.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The base measure before multiplication by the bare potentials or
the BBF density, using the same square as the bare selected coefficient. -/
@[expose] noncomputable def referenceUV_bareHaarOnLift {n : ℕ}
    (L : ℝ) (j : Fin n) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun i => if i = j then Measure.dirac 0 else
    volume.restrict (Metric.closedBall 0 (L/2))

theorem referenceUV_squareCell_measurePreserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (referenceUV_toSquareTorus L)
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))
      (volume : Measure (ReferenceUVSquareTorus L)) := by
  have h := AddCircle.measurePreserving_mk (T := L) (-L/2)
  have he : Set.Ioc (-L/2) (-L/2+L) = Set.Ioc (-L/2) (L/2) := by
    congr 1
    ring
  rw [he, restrict_Ioc_eq_restrict_Icc] at h
  have h' : MeasurePreserving ((↑) : ℝ → AddCircle L)
      (volume.restrict (Metric.closedBall (0 : ℝ) (L/2))) volume := by
    simpa [Real.closedBall_eq_Icc, neg_div] using h
  have hp := h'.prod h'
  rw [Measure.prod_restrict, closedBall_prod_same] at hp
  exact hp

/-- Every independently lifted non-pinned coordinate carries torus
Haar measure. The pinned coordinate remains at zero. -/
theorem referenceUV_bareHaarOnLift_map {n : ℕ} (L : ℝ) [Fact (0 < L)] (j : Fin n) :
    (referenceUV_bareHaarOnLift L j).map (fun x i => referenceUV_toSquareTorus L (x i)) =
       referenceUV_pinnedHaar (volume : Measure (ReferenceUVSquareTorus L)) j := by
  unfold referenceUV_bareHaarOnLift referenceUV_pinnedHaar
  let m : Fin n → Measure (ℝ × ℝ) :=
    fun i => if i = j then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have (i : Fin n) : IsFiniteMeasure (m i) := by
    by_cases hi : i = j
    · simp [m, hi]
      infer_instance
    · simpa [m, hi] using
        (isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℝ × ℝ) (L/2)).measure_ne_top)
  change (Measure.pi m).map _ = _
  rw [Measure.pi_map_pi (fun _ => (referenceUV_toSquareTorus_measurable L).aemeasurable)]
  congr 1
  funext i
  by_cases hi : i = j
  · simp [m, hi, Measure.map_dirac' (referenceUV_toSquareTorus_measurable L),
      referenceUV_toSquareTorus]
    rfl
  · simp [m, hi, (referenceUV_squareCell_measurePreserving L).map_eq]

/-- The actual bare law re-pins after projection to torus positions.
Each chart retains the same normalization of Haar measure. -/
theorem referenceUV_bareHaarOnLift_map_reanchor {n : ℕ} (L : ℝ) [Fact (0 < L)]
    (j k : Fin n) :
    (referenceUV_bareHaarOnLift L j).map (referenceUV_relativeTorusPositions L k) =
      (referenceUV_bareHaarOnLift L k).map (fun x i => referenceUV_toSquareTorus L (x i)) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have he : referenceUV_relativeTorusPositions L k =
        referenceUV_reanchor k ∘ (fun x i => referenceUV_toSquareTorus L (x i)) := rfl
    have hq : Measurable (fun (x : Fin (n+1) → ℝ × ℝ) i => referenceUV_toSquareTorus L (x i)) :=
      Measurable.of_eval fun i => (referenceUV_toSquareTorus_measurable L).comp
        (measurable_pi_apply i)
    rw [he, ← Measure.map_map (referenceUV_reanchor_measurable k) hq,
      referenceUV_bareHaarOnLift_map, referenceUV_bareHaarOnLift_map]
    have : (volume : Measure (ReferenceUVSquareTorus L)).IsAddRightInvariant := by
      change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
      infer_instance
    apply referenceUV_pinnedHaar_map_reanchor
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ]
    simp only [mul_ne_zero_iff]
    have hL : 0 < L := Fact.out
    exact ⟨by positivity, by positivity⟩

end TiltedIsing.Impl.RG
