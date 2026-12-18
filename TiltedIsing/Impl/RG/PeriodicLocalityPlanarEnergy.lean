-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarEdges

/-! # Energy preservation in the embedded fiber correspondence

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Both the dot sum and the incident-edge sum are reindexed
on their actual carriers. Direction-labelled quotient edge orbits are
preserved, rather than replacing them by an unlabelled quotient graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem sum_ite_eq_subtype {α : Type*} [Fintype α] (p : α → Prop)
    (f : α → ℕ) [Fintype {x // p x}] : (∑ x, if p x then f x else 0) = ∑ x : {x // p x}, f x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) f

/-- Quotient and planar local excesses coincide if the supported chart and
its collar have the same columns. -/
theorem quotientExcess_eq_planar_of_chart (Q : FiniteTransverseQuotient)
    (S : Finset Square) (hS : EmbeddedSupportChart Q S)
    (σ τ : Cube → Bool) (hper : IsQuotientPeriodicConfig Q σ)
    (hcol : ∀ x ∈ nbhd1 (S : Set Square), column σ x = column τ x) :
    quotientPreimageExcessOn Q σ
      ((QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) =
        preimageExcessOn τ S := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let D := (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)
  letI : Fintype (S : Set Square) := Finset.Subtype.fintype S
  letI : Fintype D := Fintype.ofFinite D
  letI : Fintype {e : Square × Square // e ∈ incidentEdges (S : Set Square) S.finite_toSet} :=
    Finset.Subtype.fintype _
  let ev : (S : Set Square) ≃ D := Equiv.Set.imageOfInjOn
    (QuotientAddGroup.mk (s := Q.periods)) (S : Set Square)
    (fun _ hx _ hy he => hS (support_mem_nbhd1 S hx) (support_mem_nbhd1 S hy) he)
  let ee := quotientPlanarIncidentEquiv Q S hS
  have hdots (x : (S : Set Square)) :
      dots σ (quotientSiteRepresentative Q (ev x)) = dots τ x.val := by
    have he : QuotientAddGroup.mk (s := Q.periods)
        (quotientSiteRepresentative Q (ev x)) = QuotientAddGroup.mk x.val :=
      quotientSiteRepresentative_spec Q (ev x)
    rw [quotientConfig_dots_eq_of_class Q σ hper _ _ he]
    simp only [dots, dotLevels, hcol x.val (support_mem_nbhd1 S x.property)]
  have harr (e : {e : Square × Square // e ∈ incidentEdges (S : Set Square) S.finite_toSet}) :
      arrMin σ (quotientEdgeLift Q (ee e).val) = arrMin τ e.val := by
    have hdir := planarIncident_direction S e.property
    have he : QuotientAddGroup.mk (s := Q.periods)
        (quotientSiteRepresentative Q (projectPlanarIncident Q e.val).1) =
          QuotientAddGroup.mk e.val.1 :=
      quotientSiteRepresentative_spec Q (projectPlanarIncident Q e.val).1
    change arrMin σ (quotientSiteRepresentative Q (projectPlanarIncident Q e.val).1,
      quotientSiteRepresentative Q (projectPlanarIncident Q e.val).1 +
        quotientDirectionVector (planarIncidentAxis e.val)) = _
    rw [quotientConfig_arrMin_eq_of_class Q σ hper _ _ _ he, ← hdir]
    obtain ⟨hx,hy⟩ := incidentEdges_endpoints_nbhd1 S e.property
    simp only [arrMin, arrows, arrowLevels, hcol _ hx, hcol _ hy]
  have hdotSum : (∑ v : TransverseQuotientSites Q,
      if v ∈ D then dots σ (quotientSiteRepresentative Q v)-1 else 0) =
      ∑ x ∈ S, (dots τ x-1) := by
    rw [sum_ite_eq_subtype]
    calc
      _ = ∑ x : (S : Set Square), (dots τ x.val-1) := by
        exact (Fintype.sum_equiv ev (fun x => dots τ x.val-1)
          (fun v => dots σ (quotientSiteRepresentative Q v.val)-1)
          (fun x => congrArg (fun k : ℕ => k-1) (hdots x).symm)).symm
      _ = _ := (Finset.sum_subtype S (fun _ => Iff.rfl) (fun x => dots τ x-1)).symm
  have hedgeSum : (∑ e : QuotientEdgeOrbit Q,
      if quotientEdgeTouchesSupport D e then arrMin σ (quotientEdgeLift Q e) else 0) =
      ∑ e ∈ incidentEdges (S : Set Square) S.finite_toSet, arrMin τ e := by
    rw [sum_ite_eq_subtype]
    calc
      _ = ∑ e : {e : Square × Square // e ∈ incidentEdges (S : Set Square) S.finite_toSet},
          arrMin τ e.val := by
        exact (Fintype.sum_equiv ee (fun e => arrMin τ e.val)
          (fun e => arrMin σ (quotientEdgeLift Q e.val)) (fun e => (harr e).symm)).symm
      _ = _ := (Finset.sum_subtype _ (fun _ => Iff.rfl) (fun e => arrMin τ e)).symm
  exact congrArg₂ (fun a b : ℕ => a+2*b) hdotSum hedgeSum

/-- The actual fixed-support fiber equivalence preserves the complete
quotient excess exactly. -/
theorem quotientPlanarFiberEquiv_excess (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (hS : EmbeddedSupportChart Q S)
    (s : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)}) :
    quotientFiberExcess Q h s.val =
      preimageExcessOn (quotientPlanarFiberEquiv Q h S hS s).val S := by
  unfold quotientFiberExcess
  rw [s.property]
  change quotientPreimageExcessOn Q s.val.val
    ((QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) =
      preimageExcessOn (replaceDefectExterior h.val S s.val.val) S
  have hc : ∀ x ∈ nbhd1 (S : Set Square), column s.val.val x =
      column (replaceDefectExterior h.val S s.val.val) x := by
    intro x hx
    funext z
    change s.val.val (x.1, x.2, z) =
      replaceDefectExterior h.val S s.val.val (x.1, x.2, z)
    exact (quotientFiber_planarIsolation_agrees Q h S hS s.val s.property
      (x.1, x.2, z) hx).symm
  exact quotientExcess_eq_planar_of_chart Q S hS s.val.val _ s.val.property.1 hc

end
end TiltedIsing.Impl.RG

