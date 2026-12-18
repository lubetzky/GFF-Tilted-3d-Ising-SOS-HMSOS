-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowWordExpansion
public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowBoxLimit
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.Tactic

/-! # The fixed-box contour summand as a signed plane contraction -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The positive even degree index of a contour, with inactive
lengths zero and one accounted for by their zero activity. -/
def TopBoxContour.pairDegree {N : ℕ} : TopBoxContour N → ℕ
  | .inl _ => 1
  | .inr (_, _, k) => k.val - 1

theorem TopBoxContour.degree_eq_of_activity_ne_zero {N : ℕ} (t : TopBoxContour N) (v : ℝ)
    (h : t.activity v ≠ 0) : t.degree = 2 * (t.pairDegree + 1) := by
  rcases t with _ | ⟨b, x, k⟩
  · rfl
  · change 2 * k.val = 2 * (k.val - 1 + 1)
    have hk : 3 ≤ k.val := by
      by_contra hn
      exact h (by simp [TopBoxContour.activity, hn])
    omega

private theorem topContour_ιMulti_cast {M : Type*} [AddCommGroup M] [Module ℂ M]
    {k l : ℕ} (h : k = l) (F : Fin k → M) :
    ExteriorAlgebra.ιMulti ℂ k F = ExteriorAlgebra.ιMulti ℂ l (fun j => F (j.cast h.symm)) := by
  subst l
  rfl

/-- The activity and both factorials multiply the signed selected
plane sum of the same contour tuple. -/
theorem topBoxPlaneContourCoefficient_eq_coloredSelections {N s m : ℕ}
    (v : ℝ) (σ : Fin (s + 1) → TopBoxContour N) (w : Fin (2 * (m + 1)) → Leg)
    (hσ : ∀ i, (σ i).activity v ≠ 0) :
    let degree := fun i => (σ i).pairDegree
    let p : PlaneSlot degree → Position := fun b =>
      (σ b.1).sites (b.2.cast ((σ b.1).degree_eq_of_activity_ne_zero v (hσ b.1)).symm)
    topBoxPlaneContourCoefficient v σ w =
      ((∏ i, (σ i).activity v) * (((2 * (m + 1)).factorial : ℂ)⁻¹ * ((s + 1).factorial : ℂ)⁻¹)) *
        ∑ u : PlaneTopColoredSelection (PlaneSlot degree) (2 * (m + 1)),
          if ∀ j, p (u.1 j) = (w j).1 then
            let D := planeTopColoredWickDatum p u
            (planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D w) *
              ∏ b, constantSiteVector (p b) (planeDatumLeg D w b).2
          else 0 := by
  classical
  intro degree p
  let J := Σ i : Fin (s + 1), Fin (σ i).degree × Fin 4
  let f := Fintype.equivFin J
  let a (k : Fin (Fintype.card J)) : Leg :=
    let j := f.symm k
    ((σ j.1).sites j.2.1, j.2.2)
  let idx (b : PlaneSlot degree) (c : Fin 4) :=
    f ⟨b.1, b.2.cast ((σ b.1).degree_eq_of_activity_ne_zero v (hσ b.1)).symm, c⟩
  have hidx (b : PlaneSlot degree) (c : Fin 4) : a (idx b c) = (p b, c) :=
    congrArg (fun t : J => ((σ t.1).sites t.2.1, t.2.2)) (f.symm_apply_apply _)
  have hskew := planeCovariance_skew_of_norm_lt_one 0 (z := 0) (by simp)
  have hsel := planeTopContourCoefficient_eq_coloredSelections degree p w
    (planeCovariance 0 0) hskew a idx hidx
  let F (i : Fin (s + 1)) (j : Fin (σ i).degree) :
      GeneratorSpace (Fintype.card J) × GeneratorSpace (m + 1) :=
    (∑ γ : Fin 4, constantSiteVector ((σ i).sites j) γ • duplicateMajorana (Fintype.card J)
      (Pi.single (f ⟨i, j, γ⟩) 1),
    fun t => if (σ i).sites j = (w t).1 then constantSiteVector ((σ i).sites j) (w t).2 else 0)
  let X (i : Fin (s + 1)) := ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j =>
    F i (j.cast ((σ i).degree_eq_of_activity_ne_zero v (hσ i)).symm))
  let Y (i : Fin (s + 1)) := ExteriorAlgebra.ιMulti ℂ (σ i).degree (F i)
  have hXY : Y = X := funext fun i =>
    topContour_ιMulti_cast ((σ i).degree_eq_of_activity_ne_zero v (hσ i)) (F i)
  let C : Matrix (Fin (Fintype.card J)) (Fin (Fintype.card J)) ℂ :=
    Matrix.of fun i j => planeCovariance 0 0 (a i) (a j) / 2
  let scal := (((2 * (m + 1)).factorial : ℂ)⁻¹ * ((s + 1).factorial : ℂ)⁻¹)
  let act := ∏ i, (σ i).activity v
  change act * (scal * topCoefficient (m + 1) (gaussianCovarianceJointCumulant C Y)) = _
  rw [hXY, ← mul_assoc act scal]
  change topCoefficient (m + 1) (gaussianCovarianceJointCumulant C X) = _ at hsel
  rw [hsel]

end TiltedIsing.Impl.Reference.GMT17Native
