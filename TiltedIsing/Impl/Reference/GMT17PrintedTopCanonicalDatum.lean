-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopShape
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourAverage
import Mathlib.Tactic

/-! # Weights of the placed bare contour in the native Wick coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The native top Wick weight at a complete phased contour word in
(6.52), p. 54, before averaging its vertex permutations. Both sides
include the external factorial and preserve the fast complement.
The inverse vertex factorials arise from the determinants in (6.6),
p. 47. -/
theorem planeWickTerm_bare_on_contour {s d : ℕ}
    (a : ℝ) (endpoints : Fin (s + 1) → BareEndpoint) (x : Fin (s + 1) → Position)
    (color : PlaneSlot (fun i => (endpoints i).degree) → Fin 4)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree)) :
    let degree := fun i => (endpoints i).degree
    let v := fun b : PlaneSlot degree => (x b.1 + (endpoints b.1).sites b.2, color b)
    let q : PlaneTopContourDatum degree d := (v, e)
    let w := planeTopContourOutput q
    let D := planeTopContourWick q
    (∏ i, fermiPhase (w i).2 (w i).1) *
        planeWickTerm (planeCovariance 0 0) (planeBare a) w D =
      if (planeInternalSlots D).isEmpty then 0 else
        (((2 * (d + 1)).factorial : ℂ)⁻¹ *
          ∏ i : Fin (s + 1), ((2 * (degree i + 1)).factorial : ℂ)⁻¹) *
          planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D w *
          (∏ i : Fin (s + 1), (endpoints i).activity a) *
          ∏ b, constantSiteVector (v b).1 (v b).2 := by
  classical
  intro degree v q w D
  have hv : planeDatumLeg D w = v := planeTopContourWick_restore q
  unfold planeWickTerm
  simp only [hv]
  split_ifs
  · simp
  · have hvertex (i : Fin (s + 1)) :
        planeBare a (degree i) (fun b => v ⟨i, b⟩) *
          (∏ b : Fin (2 * (degree i + 1)), fermiPhase (v ⟨i,b⟩).2 (v ⟨i,b⟩).1) =
          ((2 * (degree i + 1)).factorial : ℂ)⁻¹ *
            ((endpoints i).activity a *
              ∏ b : Fin (2 * (degree i + 1)), constantSiteVector (v ⟨i,b⟩).1 (v ⟨i,b⟩).2) :=
      (endpoints i).nativeBare_on_sites a (x i) (fun b => color ⟨i,b⟩)
    have hphase :
        (∏ i, fermiPhase (w i).2 (w i).1) * (∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
    change (∏ i, fermiPhase (w i).2 (w i).1) *
      ((((2 * (d + 1)).factorial : ℂ)⁻¹ * ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) *
        planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D w *
        ∏ i : Fin (s + 1), planeBare a (degree i) (fun b => v ⟨i, b⟩) *
          ∏ b : Fin (2 * (degree i + 1)), fermiPhase (v ⟨i,b⟩).2 (v ⟨i,b⟩).1) = _
    simp_rw [hvertex]
    simp only [Finset.prod_mul_distrib]
    rw [Fintype.prod_sigma]
    linear_combination
      (hphase) * (((2 * (d + 1)).factorial : ℂ)⁻¹ * planeExternalSign D *
        planeConnectedPfaffian (planeCovariance 0 0) D w *
        (∏ i : Fin (s + 1), ((2 * (degree i + 1)).factorial : ℂ)⁻¹) *
        (∏ i : Fin (s + 1), (endpoints i).activity a) *
        (∏ i : Fin (s + 1), ∏ b : Fin (2 * (degree i + 1)),
          constantSiteVector (v ⟨i, b⟩).1 (v ⟨i, b⟩).2))

end TiltedIsing.Impl.Reference.GMT17Printed
