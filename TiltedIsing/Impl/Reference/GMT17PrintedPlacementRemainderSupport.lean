-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementFieldBound
import Mathlib.Tactic

/-! # Support of a placed lattice remainder -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Every position in a grouped field lies within the specified radius
of its child's anchor. -/
def FieldWithin (x : Position) (R : ℝ) (F : PlaneField) : Prop :=
  ∀ a ∈ F.support, dist (realPosition x) (realPosition a.1) ≤ R

theorem FieldWithin.mono {x R S F} (h : FieldWithin x R F) (hRS : R ≤ S) :
    FieldWithin x S F :=
  fun a ha => (h a ha).trans hRS

theorem FieldWithin.at {x R} (a : Leg) (h : dist (realPosition x) (realPosition a.1) ≤ R) :
    FieldWithin x R (planeFieldAt a) := by
  classical
  intro b hb
  have he : b = a := by simpa [planeFieldAt] using hb
  simpa only [he] using h

theorem FieldWithin.add {x R F G} (hF : FieldWithin x R F) (hG : FieldWithin x R G) :
    FieldWithin x R (F + G) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (Finsupp.support_add ha) with ha | ha
  · exact hF a ha
  · exact hG a ha

theorem FieldWithin.sub {x R F G} (hF : FieldWithin x R F) (hG : FieldWithin x R G) :
    FieldWithin x R (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add (fun a ha => hG a (by simpa using ha))

theorem FieldWithin.smul {x R F} (hF : FieldWithin x R F) (c : ℂ) :
    FieldWithin x R (c • F) :=
  fun a ha => hF a (Finsupp.support_smul ha)

theorem FieldWithin.changeAnchor {x y R F} (hF : FieldWithin y R F) :
    FieldWithin x (dist (realPosition x) (realPosition y) + R) F :=
  fun a ha => (dist_triangle (realPosition x) (realPosition y) (realPosition a.1)).trans
    (add_le_add le_rfl (hF a ha))

private theorem realPosition_add (x y : Position) :
    realPosition (x + y) = realPosition x + realPosition y := by
  ext <;> simp [realPosition, Int.cast_add]

private theorem realPosition_sub (x y : Position) :
    realPosition (x - y) = realPosition x - realPosition y := by
  ext <;> simp [realPosition, Int.cast_sub]

private theorem fieldWithin_gradient {x y : Position} {R : ℝ}
    (h : dist (realPosition x) (realPosition y) ≤ R) (e : Position)
    (he : ‖realPosition e‖ ≤ 1) (c : Fin 4) :
    FieldWithin x (R + 1) (planeFieldGradient y e c) := by
  have h₁ : dist (realPosition y) (realPosition (y + e)) = ‖realPosition e‖ := by
    rw [realPosition_add, dist_eq_norm, sub_add_cancel_left, norm_neg]
  have h₂ : dist (realPosition y) (realPosition (y - e)) = ‖realPosition e‖ := by
    rw [realPosition_sub, dist_eq_norm, sub_sub_cancel]
  exact ((FieldWithin.at (y + e, c) ((dist_triangle _ _ _).trans (add_le_add h (h₁.trans_le he)))).sub
    (FieldWithin.at (y - e, c) ((dist_triangle _ _ _).trans (add_le_add h (h₂.trans_le he))))).smul _

/-- In the exact sine quadratic remainder of (6.10), p. 48, the only
new sites are unit translates of the first point. -/
theorem fieldWithin_quadraticRemainderWord {x : Position} {R : ℝ}
    (w : Fin 2 → Leg) (h : ∀ i, dist (realPosition x) (realPosition (w i).1) ≤ R) (i : Fin 2) :
    FieldWithin x (R + 1) (quadraticRemainderWord w i) := by
  fin_cases i
  · exact (FieldWithin.at _ (h 0)).mono (by linarith)
  · simp only [quadraticRemainderWord, Matrix.cons_val_one, planeFieldQuadraticRemainder, planeFieldJet]
    have hg₁ := fieldWithin_gradient (h 0) e₁ (by norm_num [realPosition, e₁, Prod.norm_def]) (w 1).2
    have hg₂ := fieldWithin_gradient (h 0) e₂ (by norm_num [realPosition, e₂, Prod.norm_def]) (w 1).2
    exact ((FieldWithin.at _ (h 1)).mono (by linarith)).sub
      ((((FieldWithin.at ((w 0).1, (w 1).2) (h 0)).mono (by linarith)).add (hg₁.smul _)).add
        (hg₂.smul _))

/-- The quartic remainder (6.55), p. 56, uses only positions from the
original word. -/
theorem fieldWithin_quarticRemainderWords {x : Position} {R : ℝ}
    (w : Fin 4 → Leg) (h : ∀ i, dist (realPosition x) (realPosition (w i).1) ≤ R)
    (i : Fin 3) (t : Fin 4) : FieldWithin x R (quarticRemainderWords w i t) := by
  have hw (l : Fin 4) : FieldWithin x R (planeFieldAt (w l)) := FieldWithin.at _ (h l)
  have h0 (l : Fin 4) : FieldWithin x R (planeFieldAt ((w 0).1, (w l).2)) := FieldWithin.at _ (h 0)
  fin_cases i <;> fin_cases t <;> first
  | exact (hw _).sub (h0 _)
  | exact hw _
  | exact h0 _

end TiltedIsing.Impl.Reference.GMT17Printed
