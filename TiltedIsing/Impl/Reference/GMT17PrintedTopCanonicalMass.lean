-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopCanonicalDatum
public import TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourPositions
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourReadout
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # A fixed bare contour tuple inherits the native first-moment bound -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Retained embedding, complete assignment of Majorana colors,
and translations of the vertices relative to the first vertex.
These are the fixed-contour data in (6.58), pp. 58–59. -/
abbrev TopContourPlacement {s : ℕ} (endpoints : Fin (s + 1) → BareEndpoint) (d : ℕ) :=
  let slot := PlaneSlot (fun i => (endpoints i).degree)
  (Fin (2 * (d + 1)) ↪ slot) × ((slot → Fin 4) × (Fin s → Position))

/-- The complete input word with the first retained field at the origin. -/
def topContourPlacementWord {s d : ℕ} (endpoints : Fin (s + 1) → BareEndpoint)
    (u : TopContourPlacement endpoints d) :=
  planeTopRelativeContourEquiv (fun b => (endpoints b.1).sites b.2) (m := d) u

/-- The rooted output and native Wick datum of the placed contours. -/
def topContourPlacementDatum {s d : ℕ} (endpoints : Fin (s + 1) → BareEndpoint)
    (u : TopContourPlacement endpoints d) : RootedTopWord d × PlaneWickDatum (s + 1) d :=
  let q := topContourPlacementWord endpoints u
  (⟨planeTopContourOutput q.val, q.property.1⟩, planeTopContourWick q.val)

private theorem topContourPlacementDatum_injective {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) :
    Function.Injective (topContourPlacementDatum (d := d) endpoints) := by
  let degree := fun i => (endpoints i).degree
  let E := planeTopRelativeContourEquiv (degree := degree)
    (fun b => (endpoints b.1).sites b.2) (m := d)
  let g (u : TopContourPlacement endpoints d) :
      RootedTopWord d × {D : PlaneWickDatum (s + 1) d // D.degree = degree} :=
    let v := topContourPlacementDatum endpoints u
    (v.1, ⟨v.2, rfl⟩)
  have hg (u : TopContourPlacement endpoints d) :
      planeTopContourRestore Subtype.val (g u) = (E u).val := by
    let q := (E u).val
    have hc : planeTopContourOutput q ∈ Set.range
        (Subtype.val : RootedTopWord d → Fin (2 * (d + 1)) → Leg) :=
      ⟨⟨planeTopContourOutput q, (E u).property.1⟩, rfl⟩
    obtain ⟨i, hi⟩ := (planeTopContourRestore_mem_range Subtype.val q).mpr hc
    have hp : i.1 = (g u).1 := by
      apply Subtype.ext
      change i.1.val = planeTopContourOutput q
      exact (planeTopContourRestore_output Subtype.val i).symm.trans
        (congrArg (planeTopContourOutput (degree := degree)) hi)
    have hd : i.2 = (g u).2 := by
      apply Subtype.ext
      change i.2.val = planeTopContourWick q
      exact (planeTopContourRestore_wick Subtype.val i).symm.trans
        (congrArg (planeTopContourWick (degree := degree)) hi)
    rw [← Prod.ext hp hd]
    exact hi
  intro u v h
  have hp := congrArg (fun p : RootedTopWord d × PlaneWickDatum (s + 1) d => p.1) h
  have hd := congrArg (fun p : RootedTopWord d × PlaneWickDatum (s + 1) d => p.2) h
  have he : g u = g v := Prod.ext hp (Subtype.ext hd)
  exact E.injective (Subtype.ext ((hg u).symm.trans
    ((congrArg (planeTopContourRestore Subtype.val) he).trans (hg v))))

/-- The original-order normalized coefficient of the fixed bare tuple in
(6.52), p. 54, with the external phases restored. The normalizing vertex
factorials are used when reindexing the permutations of the bare kernel. -/
noncomputable def topCanonicalContourCoefficient (a : ℝ) {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (u : TopContourPlacement endpoints d) : ℂ :=
  let q := (planeTopRelativeContourEquiv (fun b => (endpoints b.1).sites b.2) (m := d) u).val
  let D := planeTopContourWick q
  let w := planeTopContourOutput q
  if (planeInternalSlots D).isEmpty then 0 else
    ((s + 1).factorial : ℂ)⁻¹ *
      (((2 * (d + 1)).factorial : ℂ)⁻¹ *
        ∏ i : Fin (s + 1), ((2 * ((endpoints i).degree + 1)).factorial : ℂ)⁻¹) *
      planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D w *
      (∏ i : Fin (s + 1), (endpoints i).activity a) *
      ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2

private theorem topCanonicalContourCoefficient_eq_native (a : ℝ) {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (u : TopContourPlacement endpoints d) :
    let v := topContourPlacementDatum endpoints u
    topCanonicalContourCoefficient a endpoints u =
      (∏ i, fermiPhase (v.1.val i).2 (v.1.val i).1) *
        ((s + 1).factorial : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 0 0) (planeBare a) v.1.val v.2 := by
  let offset := fun b : PlaneSlot (fun i => (endpoints i).degree) => (endpoints b.1).sites b.2
  let E := planeTopRelativeContourEquiv offset (m := d)
  obtain ⟨x, hx⟩ := (E u).property.2
  have hv : (E u).val.1 =
      fun b => (x b.1 + offset b, u.2.1 b) := by
    funext b
    exact Prod.ext (hx b) rfl
  have hq : (E u).val = (fun b => (x b.1 + offset b, u.2.1 b), u.1) :=
    Prod.ext hv rfl
  let R (q : PlaneTopContourDatum (fun i => (endpoints i).degree) d) :=
    let D := planeTopContourWick q
    let w := planeTopContourOutput q
    if (planeInternalSlots D).isEmpty then 0 else
      ((s + 1).factorial : ℂ)⁻¹ *
        (((2 * (d + 1)).factorial : ℂ)⁻¹ *
          ∏ i : Fin (s + 1), ((2 * ((endpoints i).degree + 1)).factorial : ℂ)⁻¹) *
        planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D w *
        (∏ i : Fin (s + 1), (endpoints i).activity a) *
        ∏ b, constantSiteVector (q.1 b).1 (q.1 b).2
  let P (q : PlaneTopContourDatum (fun i => (endpoints i).degree) d) :=
    let w := planeTopContourOutput q
    (∏ i, fermiPhase (w i).2 (w i).1) * ((s + 1).factorial : ℂ)⁻¹ *
      planeWickTerm (planeCovariance 0 0) (planeBare a) w (planeTopContourWick q)
  change R (E u).val = P (E u).val
  rw [hq]
  dsimp only [R, P, offset]
  conv_rhs => rw [mul_comm (∏ i, _) (((s + 1).factorial : ℂ)⁻¹), mul_assoc]
  have hn := planeWickTerm_bare_on_contour a endpoints x u.2.1 u.1
  dsimp only at hn
  rw [hn]
  split_ifs
  · rw [mul_zero]
  · ring

/-- Every fixed tuple of bare contours at the first shell has
summable canonical placement coefficients with the outgoing first
moment. This estimate precedes the averaging of the vertex
permutations and uses the signed connected datum of (6.52), p. 54. -/
theorem topCanonicalContourCoefficient_norm_summable {a : ℝ} {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint)
    (h : Summable (fun i : Σ k, RootedTopWord d × PlaneWickDatum (k + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖)) :
    Summable (fun u : TopContourPlacement endpoints d =>
      ‖rootedTopWeight (topContourPlacementDatum endpoints u).1 *
        topCanonicalContourCoefficient a endpoints u‖) := by
  refine ((h.sigma_factor s).comp_injective (topContourPlacementDatum_injective endpoints)).congr ?_
  intro u
  let v := topContourPlacementDatum endpoints u
  change ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight s v‖ = _
  rw [topCanonicalContourCoefficient_eq_native]
  simp only [planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare,
    norm_mul, norm_prod, norm_fermiPhase_eq_one, Finset.prod_const_one, one_mul, mul_assoc]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
