-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityGasCarrier
public import TiltedIsing.Impl.Sos.TwoCopyBudget

/-! # Enhanced activities before summing complete SOS histories
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The thin test is evaluated on each full history.
After this internal sum the activity is exactly the enhanced thin
coefficient plus the fat coefficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance enhancedActivityTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

/-- The thin size of one actual complete component, retaining its label. -/
def sosComponentThinSize (d : SosOverlapComponent B φ hφ) : ℝ :=
  if sosEnlargedSummandIsThin β d.2.1 d.1 then d.1.card else 0

/-- Physical full-type activity enhanced by its actual thin size. -/
def sosEnhancedComponentActivity (A : ℝ) (d : SosOverlapComponent B φ hφ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-β * d.2.1.excess)) *
    ENNReal.ofReal (Real.exp (A * sosComponentThinSize B φ hφ d / 2))

set_option backward.isDefEq.respectTransparency false in
/-- The literal thin sum over contributing complete histories. -/
theorem sosContributingHistory_thin_sum (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∑' h : SosPeriodicContributingHistory B φ hφ P,
      if sosEnlargedSummandIsThin β h.1 P then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P := by
  let S : Set (twoStepHistory n Θ₁ Θ₂ φ hφ) := {h | sosEnlargedSummandIncluded B h P}
  let f := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ =>
    if sosEnlargedSummandIsThin β h P then ENNReal.ofReal (Real.exp (-β*h.excess)) else 0
  change (∑' h : S, f h.1) = _
  rw [tsum_subtype S f]
  unfold sosEnlargedThinCoefficient
  apply tsum_congr
  intro h
  dsimp only [S,f,Set.indicator]
  by_cases hi : sosEnlargedSummandIncluded B h P <;>
    by_cases ht : sosEnlargedSummandIsThin β h P <;>
    simp [SosPeriodicContributingHistory,sosEnlargedThinCoefficient,sosEnlargedCoefficientWeight,
      Set.indicator,hi,ht]

set_option backward.isDefEq.respectTransparency false in
/-- The literal fat sum over contributing complete histories. -/
theorem sosContributingHistory_fat_sum (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∑' h : SosPeriodicContributingHistory B φ hφ P,
      if ¬ sosEnlargedSummandIsThin β h.1 P then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P := by
  let S : Set (twoStepHistory n Θ₁ Θ₂ φ hφ) := {h | sosEnlargedSummandIncluded B h P}
  let f := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ =>
    if ¬ sosEnlargedSummandIsThin β h P then ENNReal.ofReal (Real.exp (-β*h.excess)) else 0
  change (∑' h : S, f h.1) = _
  rw [tsum_subtype S f]
  unfold sosEnlargedFatCoefficient
  apply tsum_congr
  intro h
  dsimp only [S,f,Set.indicator]
  by_cases hi : sosEnlargedSummandIncluded B h P <;>
    by_cases ht : sosEnlargedSummandIsThin β h P <;>
    simp [SosPeriodicContributingHistory,sosEnlargedFatCoefficient,sosEnlargedCoefficientWeight,
      Set.indicator,hi,ht]

set_option backward.isDefEq.respectTransparency false in
/-- Absolute summation over full component histories gives exactly the
source enhanced activity, with no unsummed internal label remaining. -/
theorem sosEnhancedComponentActivity_sum (A : ℝ) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∑' h : SosPeriodicContributingHistory B φ hφ P,
      sosEnhancedComponentActivity B φ hφ A ⟨P,h⟩) =
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P *
        ENNReal.ofReal (Real.exp (A * P.card / 2)) +
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P := by
  have he (h : SosPeriodicContributingHistory B φ hφ P) :
      sosEnhancedComponentActivity B φ hφ A ⟨P,h⟩ =
      (if sosEnlargedSummandIsThin β h.1 P then ENNReal.ofReal (Real.exp (-β*h.1.excess)) else 0) *
        ENNReal.ofReal (Real.exp (A*P.card/2)) +
      (if ¬ sosEnlargedSummandIsThin β h.1 P then ENNReal.ofReal (Real.exp (-β*h.1.excess)) else 0) := by
    by_cases ht : sosEnlargedSummandIsThin β h.1 P <;>
      simp [sosEnhancedComponentActivity,sosComponentThinSize,ht]
  simp_rw [he]
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,sosContributingHistory_thin_sum,
    sosContributingHistory_fat_sum]

end
end TiltedIsing.Impl.Sos
end
