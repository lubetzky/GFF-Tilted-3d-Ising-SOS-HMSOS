-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawGerm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
import Mathlib.Tactic

/-! # Exact transport of the signed native vacuum rows through labelled coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem allWord_filterMap_ite_eq_filter_map
    {X Y : Type*} (xs : List X) (p : X → Bool) (f : X → Y) :
    xs.filterMap (fun x => if p x then some (f x) else none) = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : p a <;> simp [h,ih]

private theorem allWordSubword_sublist {X : Type*} (m : ℕ) (v : Fin m → X) (mask : Fin m → Bool) :
    (List.ofFn (allWordSubword m mask v)).Sublist (List.ofFn v) := by
  rw [allWordSubword_filterMap,allWord_filterMap_ite_eq_filter_map]
  have h := (List.filter_sublist (p := Prod.fst)
    (l := List.ofFn fun i => (mask i,v i))).map Prod.snd
  rw [List.map_ofFn] at h
  exact h

private theorem allWord_subword_sublist (u : SourceWord) {r : ℕ}
    (owner : Fin u.length → Fin r) (i : Fin r) : (subword u owner i).Sublist u := by
  unfold subword
  have hFilter : (fun v : Fin r × CoefficientRgEdge => if v.1 = i then some v.2 else none) =
      (fun v => if decide (v.1 = i) then some v.2 else none) := by
    funext v
    by_cases h : v.1 = i <;> simp [h]
  rw [hFilter,allWord_filterMap_ite_eq_filter_map]
  have h := (List.filter_sublist (p := fun t : Fin r × CoefficientRgEdge => decide (t.1 = i))
    (l := List.ofFn fun j => (owner j,u.get j))).map Prod.snd
  rw [List.map_ofFn] at h
  change List.Sublist _ (List.ofFn u.get) at h
  simpa only [List.ofFn_get] using h

/-- Every signed vacuum row of a finite labelled Taylor input maps to
the original row with the same allocations, positions and Wick history. -/
theorem allWord_nativeVacuumRow_eq_of_labelMap
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    {m : ℕ} (U : SourceWord → Raw) (w labels : Fin m → CoefficientRgEdge)
    (h : Function.Injective labels) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hf : f ∘ labels = w) (e : SourceWord) (he : e.Sublist (List.ofFn labels))
    (i : BulkVacuumRowIndex e.length) :
    let T := vacuumPlanarSpatialTaylorInput (allWordRawGerm U w) (allWordRawGermDirection labels) 0
    bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V T) e i =
      bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) (e.map f)
        (cast (congrArg BulkVacuumRowIndex (List.length_map (as := e) f).symm) i) := by
  intro T
  have hT (u : SourceWord) (hu : u.Sublist (List.ofFn labels)) : T u = U (u.map f) := by
    obtain ⟨mask,hm⟩ := allWordSubword_exists_of_sublist m labels u hu
    rw [← hm,List.map_ofFn,← allWordSubword_comp,hf]
    exact allWordRawGerm_taylor_subword U w labels h mask
  rcases i with ⟨r,d,owner,z,his⟩
  have hcast :
      cast (congrArg BulkVacuumRowIndex (List.length_map (as := e) f).symm)
        (⟨r,d,owner,z,his⟩ : BulkVacuumRowIndex e.length) =
      ⟨r,d,(fun j => owner (Fin.cast (List.length_map (as := e) f) j)),z,his⟩ := by
    have hc {q k : ℕ} (h : q = k) (owner' : Fin k → Fin (r+1)) :
        cast (congrArg BulkVacuumRowIndex h.symm)
          (⟨r,d,owner',z,his⟩ : BulkVacuumRowIndex k) =
          ⟨r,d,(fun j => owner' (Fin.cast h j)),z,his⟩ := by
      subst q
      rfl
    exact hc (List.length_map (as := e) f) owner
  rw [hcast]
  have hm (j : Fin (r+1)) :
      subword (e.map f) (fun k => owner (Fin.cast (List.length_map (as := e) f) k)) j =
        (subword e owner j).map f := subword_map f e owner j
  have hU (j : Fin (r+1)) : (vacuumPlanarSpatialRestrict V T) (subword e owner j) =
      (vacuumPlanarSpatialRestrict V U) ((subword e owner j).map f) := by
    funext n a x
    unfold vacuumPlanarSpatialRestrict
    rw [hT _ ((allWord_subword_sublist e owner j).trans he)]
  simp only [bulkVacuumBBFRow,hm,List.length_map,hU]

/-- The original signed rows of every selected physical subword have
the same absolute mass as their synthetic coordinate representation. -/
theorem allWord_nativeVacuumRows_summable_of_labelMap
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    {m : ℕ} (U : SourceWord → Raw) (w labels : Fin m → CoefficientRgEdge)
    (h : Function.Injective labels) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hf : f ∘ labels = w) (mask : Fin m → Bool)
    (hMass : let word := List.ofFn (allWordSubword m mask w)
      Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) word i‖)) :
    let e := List.ofFn (allWordSubword m mask labels)
    let T := vacuumPlanarSpatialTaylorInput (allWordRawGerm U w) (allWordRawGermDirection labels) 0
    Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V T) e i‖) := by
  intro e T
  have he : e.map f = List.ofFn (allWordSubword m mask w) := by
    unfold e
    rw [List.map_ofFn,← allWordSubword_comp,hf]
  let e' : BulkVacuumRowIndex e.length ≃ BulkVacuumRowIndex (e.map f).length :=
    Equiv.cast (congrArg BulkVacuumRowIndex (List.length_map (as := e) f).symm)
  have hS : Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) (e.map f) i‖) :=
    he.symm ▸ hMass
  apply (hS.comp_injective e'.injective).congr
  intro i
  exact congrArg norm (allWord_nativeVacuumRow_eq_of_labelMap g V U w labels h f hf e
    (allWordSubword_sublist m labels mask) i).symm

end TiltedIsing.Impl.RG.Packet3

