-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorSourceCylinderBound
public import TiltedIsing.Impl.RG.CoefficientRgSectorDensity

/-! # Encode orientation cylinders at either triangle color by edge sources -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The prescribed triangle orientations determine the black anchor of
each specified edge. Repeated specifications of the same edge are
represented by one source coordinate. -/
@[expose] def coefficientRgCylinderSourceEdges (S : Finset HexVertex)
    (η : S → Fin 3) : Finset CoefficientRgEdge :=
  S.attach.image fun v =>
    (if v.val.2 then v.val.1 else (lozengeNeighbor v.val (η v)).1, η v)

/-- The source event on the chosen black anchors is exactly the full
orientation cylinder, including constraints at white triangles.
The same orientation is read at both ends of a matching edge
(eq. (5.56) [`eq:tuned-sector-source`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgTorusOrientationCylinder_iff_sourceEdges {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (S : Finset HexVertex) (η : S → Fin 3) :
    coefficientRgTorusOrientationCylinder M S η ↔
      ∀ e : coefficientRgCylinderSourceEdges S η,
        rgTorusPerfectMatchingOrientationAt M
          (quotientHex (rgPeriodLattice T.basis) (blackVertex e.val.1)) = e.val.2 := by
  let f (v : S) : CoefficientRgEdge :=
    (if v.val.2 then v.val.1 else (lozengeNeighbor v.val (η v)).1, η v)
  let L := rgTorusPerfectMatchingToPeriodic M hi
  have hdir (v : HexVertex) :
      L.val v = rgTorusPerfectMatchingOrientationAt M
        (quotientHex (rgPeriodLattice T.basis) v) :=
    rgTorusPerfectMatchingToPeriodic_orientation M hi v
  have hmate (v : HexVertex) (i : Fin 3) :
      L.val v = i ↔ L.val (lozengeNeighbor v i) = i := by
    constructor
    · intro he
      simpa only [he] using L.property.2 v
    · intro he
      simpa only [he, lozengeNeighbor_involutive i v] using L.property.2 (lozengeNeighbor v i)
  have hsource (v : S) : L.val v.val = η v ↔
      L.val (blackVertex (f v).1) = (f v).2 := by
    change L.val v.val = η v ↔
      L.val (blackVertex (if v.val.2 then v.val.1 else (lozengeNeighbor v.val (η v)).1)) = η v
    by_cases hb : v.val.2 = true
    · rw [ite_eq_left hb, show blackVertex v.val.1 = v.val from Prod.ext rfl hb.symm]
    · rw [ite_eq_right hb]
      have hc : (lozengeNeighbor v.val (η v)).2 = true := by
        simp [lozengeNeighbor, hb, blackVertex]
      rw [show blackVertex (lozengeNeighbor v.val (η v)).1 = lozengeNeighbor v.val (η v)
        from Prod.ext rfl hc.symm]
      exact hmate v.val (η v)
  constructor
  · intro h e
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp e.property
    rw [← hv, ← hdir]
    exact (hsource v).mp ((hdir v.val).trans (h v))
  · intro h v
    have hv : f v ∈ coefficientRgCylinderSourceEdges S η :=
      Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩
    rw [← hdir]
    exact (hsource v).mpr ((hdir _).trans (h ⟨f v, hv⟩))

open Classical in
/-- The fixed source comparison transfers to the cylinder mass used by
the canonical local limit, even when the triangle window has both
colors (eq. (5.56) [`eq:tuned-sector-source`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCanonicalCylinderMass_sub_le_of_sourceMgf
    {T₁ T₂ : RGTorusShape} (P : PMF (RGTorusPerfectEdgeMatching T₁))
    (Q : PMF (RGTorusPerfectEdgeMatching T₂))
    (hi₁ : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T₁.basis) v))
    (hi₂ : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T₂.basis) v))
    (S : Finset HexVertex) (η : S → Fin 3) {t ε : ℝ} (ht : 0 < t)
    (h : ∀ A : CoefficientRgFiniteSource (coefficientRgCylinderSourceEdges S η), ‖A‖ ≤ t →
      ‖coefficientRgPMFSourceMgf P _ A - coefficientRgPMFSourceMgf Q _ A‖ ≤ ε) :
    |coefficientRgCanonicalCylinderMass P S η - coefficientRgCanonicalCylinderMass Q S η| ≤
      (2 : ℝ) ^ (coefficientRgCylinderSourceEdges S η).card * ε /
        (Real.exp t - 1) ^ (coefficientRgCylinderSourceEdges S η).card := by
  classical
  let E := coefficientRgCylinderSourceEdges S η
  have hmass {T : RGTorusShape} (R : PMF (RGTorusPerfectEdgeMatching T))
      (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
      coefficientRgCanonicalCylinderMass R S η =
        letI : Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _
        coefficientRgPMFEventMass R (fun M => ∀ e : E,
          rgTorusPerfectMatchingOrientationAt M
            (quotientHex (rgPeriodLattice T.basis) (blackVertex e.val.1)) = e.val.2) := by
    unfold coefficientRgCanonicalCylinderMass coefficientRgPMFEventMass
    congr 1
    apply Finset.sum_congr (by ext M; simp)
    intro M _
    have he := coefficientRgTorusOrientationCylinder_iff_sourceEdges M hi S η
    by_cases h : coefficientRgTorusOrientationCylinder M S η
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun he' => h (he.mpr he'))]
  simpa only [← hmass P hi₁, ← hmass Q hi₂] using
    coefficientRgPMFCylinderMass_sub_le_of_sourceMgf P Q E ht h


end TiltedIsing.Impl.RG
