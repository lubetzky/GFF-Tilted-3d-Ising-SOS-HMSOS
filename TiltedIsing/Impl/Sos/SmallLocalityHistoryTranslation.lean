-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFamilyTranslation
public import TiltedIsing.Impl.Sos.TwoStepHistoryAdmissibility
public import TiltedIsing.Impl.Sos.SmallLocalityPlanarHistory

/-! # Translation of complete two-step histories

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Both dependent defect families and their patch
identities are translated; the intermediate reference of the second
family is the translated intermediate surface.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem shift_graph_antitone (σ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) : AntitoneIn 2 σ := by
  intro c
  change σ (c.1,c.2.1,c.2.2+1) ≤ σ c
  rw [hσ (c.1,c.2.1) (c.2.2+1), hσ (c.1,c.2.1) c.2.2]
  by_cases hz : c.2.2+1 < TiltedIsing.columnHeight σ (c.1,c.2.1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1,c.2.1) := by omega
    simp [hz,hz']
  · simp [hz]

private theorem shift_hmsos_antitone1 (σ : Cube → Bool)
    (hσ : IsHMSOSSurface σ) : AntitoneIn 1 σ := by
  intro c
  have hh := hσ.2 c.1 c.2.1
  change σ (c.1,c.2.1+1,c.2.2) ≤ σ c
  rw [hσ.1 (c.1,c.2.1+1) c.2.2,hσ.1 (c.1,c.2.1) c.2.2]
  by_cases hz : c.2.2 < TiltedIsing.columnHeight σ (c.1,c.2.1+1)
  · have hz' := lt_of_lt_of_le hz hh
    simp [hz,hz']
  · simp [hz]

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every actual outer history defect retains vertical monotonicity. -/
theorem sosLocalityHistory_outerDefect_vertical
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ∀ d ∈ h.outerDefects, AntitoneIn 2 d.configuration := by
  intro d hd
  exact shift_graph_antitone _ ((twoStepHistory_perDefectAdmissible h).1 d hd).1

/-- Every actual inner history defect retains vertical monotonicity. -/
theorem sosLocalityHistory_innerDefect_vertical
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ∀ d ∈ h.innerDefects, AntitoneIn 2 d.configuration :=
  (twoStepHistory_perDefectAdmissible h).2

/-- Translate a complete actual two-step history, with both unordered
families and the actual dependent intermediate reference. -/
def sosLocalityHistoryShift (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    twoStepHistory n Θ₁ Θ₂ (sosLocalitySurfaceShift v φ)
      (sosLocalitySurfaceShift_monotone v φ hφ) where
  outerDefects := sosLocalityAxisFamilyShift v h.outerDefects (sosLocalityHistory_outerDefect_vertical h)
  outerSupportsNonempty := sosLocalityAxisFamilyShift_nonempty v _ _ h.outerSupportsNonempty
  outerSeparated := sosLocalityAxisFamilyShift_separated v _ _ h.outerSeparated
  intermediate := sosLocalitySpinShift v h.intermediate
  intermediatePeriodic := sosLocalitySpinShift_periodic v ⟨h.intermediate,h.intermediatePeriodic⟩
  intermediateHmsos := by
    let H : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨h.intermediate,h.intermediatePeriodic⟩
    let V := sosLocalitySurfaceShift v H
    apply sosSmallLocality_hmsos_of_orders
    · exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec V.2) 2
    · exact sosLocalitySpinShift_antitone v 1 _ (shift_hmsos_antitone1 _ h.intermediateHmsos)
    · exact sosLocalitySpinShift_antitone v 2 _ (shift_graph_antitone _ h.intermediateHmsos.1)
  intermediateIsPatch := by
    exact (congrArg (sosLocalitySpinShift v) h.intermediateIsPatch).trans
      (sosLocalityAxisFamilyShift_patch v h.outerDefects
        (sosLocalityHistory_outerDefect_vertical h) h.outerSeparated).symm
  outerTetris := by
    funext c
    unfold sosLocalitySpinShift
    rw [tetris_translate 0 h.intermediate
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.intermediatePeriodic) 0),
      h.outerTetris]
    rfl
  innerDefects := sosLocalityAxisFamilyShift v h.innerDefects (sosLocalityHistory_innerDefect_vertical h)
  innerSupportsNonempty := sosLocalityAxisFamilyShift_nonempty v _ _ h.innerSupportsNonempty
  innerSeparated := sosLocalityAxisFamilyShift_separated v _ _ h.innerSeparated
  finalSurface := sosLocalitySpinShift v h.finalSurface
  finalPeriodic := sosLocalitySpinShift_periodic v ⟨h.finalSurface,h.finalPeriodic⟩
  finalSos := sosLocalitySpinShift_antitone v 2 _ h.finalSos
  finalIsPatch := by
    exact (congrArg (sosLocalitySpinShift v) h.finalIsPatch).trans
      (sosLocalityAxisFamilyShift_patch v h.innerDefects
        (sosLocalityHistory_innerDefect_vertical h) h.innerSeparated).symm
  innerTetris := by
    funext c
    unfold sosLocalitySpinShift
    rw [tetris_translate 1 h.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.finalPeriodic) 1),
      h.innerTetris]

/-- Translation preserves the source's actual total excess. -/
theorem sosLocalityHistoryShift_excess (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosLocalityHistoryShift v h).excess = h.excess := by
  have hH := sosLocalitySurfaceShift_isingEnergy v
    (⟨h.intermediate,h.intermediatePeriodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
  have hF := sosLocalitySurfaceShift_isingEnergy v
    (⟨h.finalSurface,h.finalPeriodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
  have hbase := sosLocalitySurfaceShift_isingEnergy v φ
  unfold twoStepHistory.excess
  change ((TiltedIsing.isingEnergy n (sosLocalitySurfaceShift v
      ⟨h.intermediate,h.intermediatePeriodic⟩).1 : ℝ) -
      TiltedIsing.isingEnergy n (sosLocalitySurfaceShift v φ).1) +
    ((TiltedIsing.isingEnergy n (sosLocalitySurfaceShift v
      ⟨h.finalSurface,h.finalPeriodic⟩).1 : ℝ) -
      TiltedIsing.isingEnergy n (sosLocalitySurfaceShift v
        ⟨h.intermediate,h.intermediatePeriodic⟩).1) = _
  rw [hH,hF,hbase]

/-- Translate-back identification of reference-dependent history carriers. -/
def sosLocalityHistoryRebase {ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hψ : IsMonotoneSurface ψ.1} (he : φ = ψ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : twoStepHistory n Θ₁ Θ₂ ψ hψ := by
  subst ψ
  exact h

/-- Reference rebasing does not alter the intermediate surface. -/
theorem sosLocalityHistoryRebase_intermediate {ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hψ : IsMonotoneSurface ψ.1} (he : φ = ψ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosLocalityHistoryRebase (hψ := hψ) he h).intermediate = h.intermediate := by
  subst ψ
  rfl

/-- Reference rebasing does not alter the final surface. -/
theorem sosLocalityHistoryRebase_final {ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hψ : IsMonotoneSurface ψ.1} (he : φ = ψ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosLocalityHistoryRebase (hψ := hψ) he h).finalSurface = h.finalSurface := by
  subst ψ
  rfl

/-- Translate back and identify the resulting reference. -/
def sosLocalityHistoryShiftBack (v : Cube)
    (k : twoStepHistory n Θ₁ Θ₂ (sosLocalitySurfaceShift v φ)
      (sosLocalitySurfaceShift_monotone v φ hφ)) : twoStepHistory n Θ₁ Θ₂ φ hφ :=
  sosLocalityHistoryRebase
    (show sosLocalitySurfaceShift (-v) (sosLocalitySurfaceShift v φ) = φ by
      apply Subtype.ext; funext c; simp [sosLocalitySurfaceShift,sosLocalitySpinShift])
    (sosLocalityHistoryShift (-v) k)

/-- The reverse map has the inverse-translated intermediate surface. -/
theorem sosLocalityHistoryShiftBack_intermediate (v : Cube)
    (k : twoStepHistory n Θ₁ Θ₂ (sosLocalitySurfaceShift v φ)
      (sosLocalitySurfaceShift_monotone v φ hφ)) :
    (sosLocalityHistoryShiftBack (φ := φ) (hφ := hφ) v k).intermediate = sosLocalitySpinShift (-v) k.intermediate :=
  sosLocalityHistoryRebase_intermediate _ _

/-- The reverse map has the inverse-translated final surface. -/
theorem sosLocalityHistoryShiftBack_final (v : Cube)
    (k : twoStepHistory n Θ₁ Θ₂ (sosLocalitySurfaceShift v φ)
      (sosLocalitySurfaceShift_monotone v φ hφ)) :
    (sosLocalityHistoryShiftBack (φ := φ) (hφ := hφ) v k).finalSurface = sosLocalitySpinShift (-v) k.finalSurface :=
  sosLocalityHistoryRebase_final _ _

/-- Translating complete histories is a bijection. Equality of both complete
surfaces forces equality of their canonical unordered defect decompositions. -/
def sosLocalityHistoryShiftEquiv (v : Cube) :
    twoStepHistory n Θ₁ Θ₂ φ hφ ≃
      twoStepHistory n Θ₁ Θ₂ (sosLocalitySurfaceShift v φ)
        (sosLocalitySurfaceShift_monotone v φ hφ) where
  toFun := sosLocalityHistoryShift v
  invFun := sosLocalityHistoryShiftBack (φ := φ) (hφ := hφ) v
  left_inv h := by
    apply sosSmallLocality_history_eq_of_surfaces_eq
    · rw [sosLocalityHistoryShiftBack_intermediate]
      funext c
      simp [sosLocalityHistoryShift,sosLocalitySpinShift]
    · rw [sosLocalityHistoryShiftBack_final]
      funext c
      simp [sosLocalityHistoryShift,sosLocalitySpinShift]
  right_inv k := by
    apply sosSmallLocality_history_eq_of_surfaces_eq
    · change sosLocalitySpinShift v (sosLocalityHistoryShiftBack (φ := φ) (hφ := hφ) v k).intermediate = _
      rw [sosLocalityHistoryShiftBack_intermediate]
      funext c
      simp [sosLocalitySpinShift]
    · change sosLocalitySpinShift v (sosLocalityHistoryShiftBack (φ := φ) (hφ := hφ) v k).finalSurface = _
      rw [sosLocalityHistoryShiftBack_final]
      funext c
      simp [sosLocalitySpinShift]

end
end TiltedIsing.Impl.Sos
end
