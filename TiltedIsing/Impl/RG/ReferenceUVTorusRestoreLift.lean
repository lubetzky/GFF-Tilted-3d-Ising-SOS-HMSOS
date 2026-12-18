-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreHaar
import Mathlib.Tactic

/-! # Restoring translations in the antiperiodic lift

Restoring a common torus translation requires
putting the sites back into a shared square. The explicit image
indices record which fermionic signs the transport contributes.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Restore a common torus translation and choose central representatives. -/
@[expose] noncomputable def referenceUV_restoreLift {I : Type*} (L : ℝ)
    [Fact (0 < L)] (p : ReferenceUVSquareTorus L × (I → ℝ × ℝ)) : I → ℝ × ℝ :=
  fun i => referenceUV_squareCellLift L (referenceUV_toSquareTorus L (p.2 i) + p.1)

/-- The restoration map on all slots is measurable. -/
theorem referenceUV_restoreLift_measurable {I : Type*} (L : ℝ) [Fact (0 < L)] :
    Measurable (referenceUV_restoreLift (I := I) L) :=
  Measurable.of_eval fun i => (referenceUV_squareCellLift_measurable L).comp
    (((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply i).comp measurable_snd)).add measurable_fst)

/-- Period images used in restoration, measured from the ordinary
lift of the same translation. -/
@[expose] noncomputable def referenceUV_restoreLiftImages {I : Type*} (L : ℝ)
    [Fact (0 < L)] (p : ReferenceUVSquareTorus L × (I → ℝ × ℝ)) : I → ℤ × ℤ :=
  fun i => referenceUV_liftImageIndex L (p.2 i + referenceUV_squareCellLift L p.1)
    (referenceUV_restoreLift L p i)

theorem referenceUV_restoreLiftImages_measurable {I : Type*} (L : ℝ) [Fact (0 < L)] :
    Measurable (referenceUV_restoreLiftImages (I := I) L) :=
  Measurable.of_eval fun i => (referenceUV_liftImageIndex_measurable L).comp
    ((((measurable_pi_apply i).comp measurable_snd).add
      ((referenceUV_squareCellLift_measurable L).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (referenceUV_restoreLift_measurable L)))

/-- The restored representative is a literal common translation plus
the individual image displacement of that slot. -/
theorem referenceUV_restoreLift_apply_eq_add_image {I : Type*} (L : ℝ) [Fact (0 < L)]
    (p : ReferenceUVSquareTorus L × (I → ℝ × ℝ)) (i : I) :
    referenceUV_restoreLift L p i = p.2 i + referenceUV_squareCellLift L p.1 +
      referenceUV_imageDisplacement L (referenceUV_restoreLiftImages L p i) := by
  apply referenceUV_add_image_of_quotient_eq
  rw [referenceUV_restoreLift, referenceUV_squareCellLift_quotient]
  change _ = referenceUV_toSquareTorus L (p.2 i) +
    referenceUV_toSquareTorus L (referenceUV_squareCellLift L p.1)
  rw [referenceUV_squareCellLift_quotient]

/-- Integrating the common translation of the actual pinned bare
Haar law yields the full product of central square measures. -/
theorem referenceUV_restoreLift_measurePreserving (L : ℝ) [Fact (0 < L)]
    {n : ℕ} (j : Fin (n+1)) :
    MeasurePreserving (referenceUV_restoreLift L)
      ((volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L j))
      (Measure.pi fun _ : Fin (n+1) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))) := by
  let G := ReferenceUVSquareTorus L
  let m := (volume : Measure G)
  let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have : m.IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have : IsFiniteMeasure cell := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have : IsFiniteMeasure (referenceUV_bareHaarOnLift L j) := by
    unfold referenceUV_bareHaarOnLift
    have (i : Fin (n+1)) :
        IsFiniteMeasure (if i = j then Measure.dirac (0 : ℝ × ℝ) else cell) := by
      split_ifs <;> infer_instance
    infer_instance
  have hm : MeasurePreserving (fun (x : Fin (n+1) → ℝ × ℝ) i => referenceUV_toSquareTorus L (x i))
      (referenceUV_bareHaarOnLift L j) (referenceUV_pinnedHaar m j) :=
    ⟨Measurable.of_eval fun i => (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i),
      referenceUV_bareHaarOnLift_map L j⟩
  have hcell : MeasurePreserving
      (fun (x : Fin (n+1) → G) i => referenceUV_squareCellLift L (x i))
      (Measure.pi fun _ : Fin (n+1) => m)
      (Measure.pi fun _ : Fin (n+1) => cell) := by
    refine ⟨Measurable.of_eval fun i => (referenceUV_squareCellLift_measurable L).comp
      (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi (fun _ => (referenceUV_squareCellLift_measurable L).aemeasurable)]
    congr 1
    funext i
    exact (referenceUV_squareCellLift_preserving L).map_eq
  exact (hcell.comp (referenceUV_restorePinnedHaar_measurePreserving m j)).comp
    ((MeasurePreserving.id m).prod hm)

end TiltedIsing.Impl.RG
