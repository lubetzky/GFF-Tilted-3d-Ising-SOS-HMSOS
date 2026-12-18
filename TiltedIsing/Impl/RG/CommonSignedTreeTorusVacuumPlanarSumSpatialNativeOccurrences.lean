-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeColors
import Mathlib.Tactic

/-! # Native vacuum occurrences on the original Wick carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_vacuumAppend_eq_cast
    {L X : Type*} {q n : ℕ} (h : n = 0)
    (z : Fin (q+q) → L × X) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepOccurrences z α x =
      fun j => z (Fin.cast (by omega : q+q+n = q+q) j) := by
  subst n
  funext j
  let i : Fin (q+q) := Fin.cast (Nat.add_zero _) j
  have he : Fin.castAdd 0 i = j := Fin.ext rfl
  calc
    _ = jetKernelOneStepOccurrences z α x (Fin.castAdd 0 i) :=
      congrArg (jetKernelOneStepOccurrences z α x) he.symm
    _ = z i := Fin.append_left _ _ _
    _ = _ := rfl

private theorem vacuumPlanarSpatial_vacuumDatum_word_get
    {r : ℕ} (d : SourceRGVacuumColorDatum (r+1)) (i : Fin (r+1))
    (j : Fin (d.family.words i).length) :
    let slot := jetKernelOneStepInputEnum (fun k => d.degree k + 2)
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let σ := firstTreeBalancedRoleEnum role d.balanced
    (d.family.words i).get j = σ.symm (slot ⟨i, Fin.cast (d.length i) j⟩) := by
  intro slot role σ
  let F (k : Fin (d.degree i+2)) := slot ⟨i,k⟩
  let W (k : Fin (d.degree i+2)) := σ.symm (F k)
  have hw : d.family.words i = List.ofFn W :=
    (List.ofFn_comp' F σ.symm).symm
  have get_eq {D : Type} {k : ℕ} (l : List D) (a : Fin k → D)
      (h : l = List.ofFn a) (hl : l.length = k) (t : Fin l.length) :
      l.get t = a (Fin.cast hl t) := by
    subst l
    exact List.get_ofFn a t
  exact get_eq (d.family.words i) W hw (d.length i) j

/-- On one vacuum colour datum the complete finite slot assignment
runs over exactly the finite-section native Wick words. Neither
coincident positions nor equal labels identify any occurrence slots. -/
theorem vacuumPlanarSpatial_nativeDatum_choiceSum_eq_occurrences
    {r m j : ℕ} {p : Fin 2 → ℝ × ℝ} (d : SourceRGVacuumColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (v : JetLeg × V → GeneratorSpace j)
    (K : (i : Fin (r+1)) → (Fin (d.family.words i).length → JetLeg) →
      (Fin (d.family.words i).length → Pt) → ℂ) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i k =>
      g.value ((ix i).1,(ix i).2.val) ((ix k).1,(ix k).2.val)
    let slot := jetKernelOneStepInputEnum (fun i => d.degree i+2)
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    (∑ y : (i : Fin (r+1)) → Fin (d.degree i+2) → JetLeg × V,
      let coord := fun k => y (slot.symm k).1 (slot.symm k).2
      (∏ i, K i (fun k => (y i (Fin.cast (d.length i) k)).1)
        (fun k => (y i (Fin.cast (d.length i) k)).2.val)) *
      grassmannScalarPart j (finiteVolumeBBFChoicePolynomial C
        (jetKernelOneStepInputFamily (fun i => d.degree i+2))
        role d.balanced (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord))) =
      ∑ y : Fin (q+q) → JetLeg × V,
        let z : BulkVacuumOccurrences d := fun k => ((y k).1,(y k).2.val)
        let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
          (fun i => (Fin.cast d.vacuum i).elim0)
        jetKernelOneStepInputProduct d.family K occ *
          gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
            (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial _) := by
  classical
  intro C slot role q
  let σ := firstTreeBalancedRoleEnum role d.balanced
  let n := firstTreeRoleCount role .external
  have hn : n = 0 := d.vacuum
  let A := (i : Fin (r+1)) → Fin (d.degree i+2) → JetLeg × V
  let Z := Fin (q+q) → JetLeg × V
  let E := vacuumPlanarSpatialVacuumOccurrenceEquiv d (JetLeg × V)
  let c (k : Fin (q+q+n)) := Fin.cast (by omega : q+q+n = q+q) k
  have hE (z : Z) (i : Fin (r+1)) (k : Fin (d.degree i+2)) :
      E.symm z i k = z (c (σ.symm (slot ⟨i,k⟩))) := rfl
  rw [← E.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  let z : BulkVacuumOccurrences d := fun k => ((y k).1,(y k).2.val)
  have hz (k) : (z k).2 ∈ V := (y k).2.property
  let b := vacuumPlanarSpatial_nativeSectionIndex d V ix z hz
  let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
    (fun i => (Fin.cast d.vacuum i).elim0)
  let coord := fun k => E.symm y (slot.symm k).1 (slot.symm k).2
  let coord' := occ ∘ σ.symm
  have hOcc (k : Fin (q+q+n)) : occ k = z (c k) :=
    congrFun (vacuumPlanarSpatial_vacuumAppend_eq_cast hn z
      (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)) k
  have hcoord (k) : coord k = y (c (σ.symm k)) := by
    unfold coord
    rw [hE, slot.apply_symm_apply]
  have hb : ix.symm ∘ coord = b ∘ coord' := by
    funext k
    simp only [Function.comp_apply, hcoord, coord', hOcc, b, vacuumPlanarSpatial_nativeSectionIndex,
      dite_eq_left (hz _)]
    rfl
  have hK :
      (∏ i, K i (fun k => (E.symm y i (Fin.cast (d.length i) k)).1)
        (fun k => (E.symm y i (Fin.cast (d.length i) k)).2.val)) =
        jetKernelOneStepInputProduct d.family K occ := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    · funext k
      rw [hE, vacuumPlanarSpatial_vacuumDatum_word_get, hOcc]
    · funext k
      rw [hE, vacuumPlanarSpatial_vacuumDatum_word_get, hOcc]
  let v' (a : JetLeg × Pt) := v (ix (b a))
  have hv : v ∘ coord = v' ∘ coord' := by
    funext k
    change v (coord k) = v (ix ((b ∘ coord') k))
    rw [← hb]
    exact congrArg v (ix.apply_symm_apply (coord k)).symm
  have hGaussian := vacuumPlanarSpatial_vacuumDatum_scalar d g C b b v' z (by
      intro i k
      simp only [C, b, vacuumPlanarSpatial_nativeSectionIndex, dite_eq_left (hz _),
        Equiv.apply_symm_apply])
  change (∏ i, K i (fun k => (E.symm y i (Fin.cast (d.length i) k)).1)
      (fun k => (E.symm y i (Fin.cast (d.length i) k)).2.val)) *
    grassmannScalarPart j (finiteVolumeBBFChoicePolynomial C
      (jetKernelOneStepInputFamily (fun i => d.degree i+2))
      role d.balanced (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord)) = _
  rw [hK, hb, hv]
  exact congrArg (fun c : ℂ => jetKernelOneStepInputProduct d.family K occ * c) hGaussian

end TiltedIsing.Impl.RG.Packet3

