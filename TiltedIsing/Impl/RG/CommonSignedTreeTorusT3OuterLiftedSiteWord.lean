-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterImageShift
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingSiteMass

/-! # Signed lifted output words on the native UV occurrence fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Identify one quotient output and its image with its actual lifted
site. The white and black orientations use opposite image shifts. -/
noncomputable def physicalT3OuterSiteLiftEquiv (T : RGTorusShape) (colour : Fin 2)
    (o : Q[T] → HexCoord) (ho : ∀ q, (o q : Q[T]) = q) : Q[T] × Γ[T] ≃ HexCoord :=
  let e := outgoingSiteImageEquiv T o ho
  if colour = 0 then e else (Equiv.prodCongr (Equiv.refl Q[T]) (Equiv.neg Γ[T])).trans e

/-- An oriented lift represents the same quotient output site. -/
theorem physicalT3OuterSiteLiftEquiv_mk (T : RGTorusShape) (colour : Fin 2)
    (o : Q[T] → HexCoord) (ho : ∀ q, (o q : Q[T]) = q) (u : Q[T] × Γ[T]) :
    (physicalT3OuterSiteLiftEquiv T colour o ho u : Q[T]) = u.1 := by
  have he (γ : Γ[T]) : ((o u.1 + ((torusFirstStep_periodModeEquiv T).symm γ).val : HexCoord) :
      Q[T]) = u.1 := by
    rw [QuotientAddGroup.mk_add,
      (QuotientAddGroup.eq_zero_iff _).mpr ((torusFirstStep_periodModeEquiv T).symm γ).property,
      add_zero, ho]
  by_cases hc : colour = 0
  · rw [physicalT3OuterSiteLiftEquiv, ite_eq_left hc]
    exact he u.2
  · rw [physicalT3OuterSiteLiftEquiv, ite_eq_right hc]
    exact he (-u.2)

/-- The signed image coefficient at the original primitive endpoint is
the zero-image coefficient at the site given by the oriented inverse
maps. -/
theorem physicalT3_outerSiteLine_eq_lifted
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    (colour : Fin 2) (x : HexCoord) (o : Q[T] → HexCoord) (ho : ∀ q, (o q : Q[T]) = q)
    (u : Q[T] × Γ[T]) :
    physicalT3OuterSiteLine cut y r colour x (o u.1) u.2 =
      physicalT3OuterSiteLine (T := T) cut y r colour x (physicalT3OuterSiteLiftEquiv T colour o ho u) 0 := by
  have h := physicalT3_outerSiteLine_eq_zeroImage_shift cut y r colour x (o u.1) u.2
  by_cases hc : colour = 0
  · rw [physicalT3OuterSiteLiftEquiv, ite_eq_left hc]
    change _ = physicalT3OuterSiteLine (T := T) cut y r colour x
      (o u.1 + ((torusFirstStep_periodModeEquiv T).symm u.2).val) 0
    simpa only [ite_eq_left hc] using h
  · have he : physicalT3OuterSiteLiftEquiv T colour o ho u =
        o u.1 - ((torusFirstStep_periodModeEquiv T).symm u.2).val := by
      rw [physicalT3OuterSiteLiftEquiv, ite_eq_right hc]
      change o u.1 + ((torusFirstStep_periodModeEquiv T).symm (-u.2)).val = _
      rw [map_neg, AddSubgroup.coe_neg, sub_eq_add_neg]
    simpa only [he, ite_eq_right hc] using h

/-- The signed lifting equivalence for the entire emitted word preserves
the original occurrence in each slot. Its inverse retains both the
quotient output site and the image with the correct orientation. -/
@[expose] noncomputable def physicalT3OuterLiftedSiteWordEquiv
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n)
    (o : Q[T] → HexCoord) (ho : ∀ q, (o q : Q[T]) = q) :
    (Fin (physicalT3OuterEmittedDegree h) → Q[T] × Γ[T]) ≃
      (Fin (physicalT3OuterEmittedDegree h) → HexCoord) :=
  Equiv.piCongrRight fun i => physicalT3OuterSiteLiftEquiv T (physicalT3OuterEmittingLabel h i).2 o ho

/-- A finite window of lifted emitted words has exactly one native
preimage per word. The reindexing preserves its signed UV coefficient
before Fourier projection and exterior collection. -/
theorem physicalT3_outerAllocatedSiteAmplitude_sum_eq_liftedWindow
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
    (o : Q[T] → HexCoord) (ho : ∀ q, (o q : Q[T]) = q) (b : ℂ)
    (window : Finset (Fin (physicalT3OuterEmittedDegree h) → HexCoord)) :
    let e := physicalT3OuterLiftedSiteWordEquiv h o ho
    (∑ u ∈ window.map e.symm.toEmbedding, physicalT3OuterAllocatedSiteAmplitude cut y r h o b u) =
      ∑ x ∈ window, b * ∏ i, let p := physicalT3OuterEmittingLabel h i
        physicalT3OuterSiteLine (T := T) cut y r p.2 (o (rgBerezinCoordinateIndex T p.1)) (x i) 0 := by
  intro e
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  unfold physicalT3OuterAllocatedSiteAmplitude
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  let p := physicalT3OuterEmittingLabel h i
  let z := o (rgBerezinCoordinateIndex T p.1)
  let u := e.symm x i
  change physicalT3OuterSiteLine cut y r p.2 z (o u.1) u.2 =
    physicalT3OuterSiteLine (T := T) cut y r p.2 z (x i) 0
  have hpoint : physicalT3OuterSiteLiftEquiv T p.2 o ho u = x i :=
    congrFun (e.apply_symm_apply x) i
  exact (physicalT3_outerSiteLine_eq_lifted cut y r p.2 z o ho u).trans
    (congrArg (fun t => physicalT3OuterSiteLine (T := T) cut y r p.2 z t 0) hpoint)

end TiltedIsing.Impl.RG.Packet3
