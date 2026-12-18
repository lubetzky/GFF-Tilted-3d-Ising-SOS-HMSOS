-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneDegreeReadTransport
import all TiltedIsing.Impl.RG.RouteBReferenceFixedWordPick
import TiltedIsing.Impl.RG.RouteBReferenceContractedPickFinite
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout

/-! # Signed plane comparison within a contracted degree fibre -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The fixed-word portion of a contracted degree fibre has the signed
receiver read of its retained subsets, with the vertex factorial. -/
theorem routeB_planeDegreeFixedWordSum_eq_datum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ} (hf : 0 < f)
    (k : RouteBContractedDegreeKey)
    (legs : ∀ v, Fin (k.2.val v+2) → SelectedPlaneLeg)
    (owner : Fin m → Fin (k.1+1))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3) :
    let E := routeB_planeOccurrenceDegreeFibreEquiv f m k
    let μ : Slots f m → Plane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    (∑' p, let d := (E.symm ⟨legs, owner, p⟩).val
      ∑ ξ : Equiv.Perm (Fin f), (ξ.sign : ℂ) *
        if Prod.fst ∘ d.1 = (planeColourOfLabel D ∘ α) ∘ ξ then
          routeB_retainedExteriorRead D g j d.2 B col
            (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
        else 0) =
      ((k.1+1).factorial : ℂ)⁻¹ *
        ∑' p : RouteBFixedWordPick f legs,
          routeB_fixedWordPlaneDatumRead D g j legs k.2.property (routeBItem5OrderedKeep owner)
            (routeBItem5OrderedKeep_strictMono owner) α u η B col p := by
  intro E μ
  let S := {K : NativePositionRetainedSubset (fun v => k.2.val v+2)
    (fun v l => (legs v l).1) // K.degree = f ∧ (k.1 = 0 → 0 < K.pairs)}
  let keep := routeBItem5OrderedKeep owner
  let hord := routeBItem5OrderedKeep_strictMono owner
  let P := routeBFixedWordContractedPickEquiv k.2.property hf (fun v l => (legs v l).1)
  let L (x : S) := finiteWindowRetainedPickFibreEquiv k.2.property
    (fun v => Nat.zero_lt_succ (k.2.val v+1)) legs x.val keep hord
  let T : (Σ x : S, Equiv.Perm (Fin x.val.degree)) ≃ RouteBFixedWordPick f legs :=
    { toFun := fun x => ⟨⟨x.1.val, L x.1 x.2⟩, x.1.property⟩
      invFun := fun x => ⟨⟨x.val.1, x.property⟩, (L ⟨x.val.1,x.property⟩).symm x.val.2⟩
      left_inv := by
        rintro ⟨x,p⟩
        exact congrArg (Sigma.mk x) ((L x).symm_apply_apply p)
      right_inv := by rintro ⟨⟨x,p⟩,hx⟩; simp }
  let read (a : RouteBFixedWordContractedPick (fun v => k.2.val v+2)
      (fun v l => (legs v l).1) f) :=
    let d := (E.symm ⟨legs, owner, a⟩).val
    ∑ ξ : Equiv.Perm (Fin f), (ξ.sign : ℂ) *
      if Prod.fst ∘ d.1 = (planeColourOfLabel D ∘ α) ∘ ξ then
        routeB_retainedExteriorRead D g j d.2 B col (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
      else 0
  let datum (a : RouteBFixedWordPick f legs) :=
    routeB_fixedWordPlaneDatumRead D g j legs k.2.property keep hord α u η B col a
  change (∑' p, read p) = _ * ∑' p, datum p
  rw [← (T.trans P).tsum_eq read, ← T.tsum_eq datum]
  let := Fintype.ofFinite S
  rw [tsum_fintype, tsum_fintype, Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with ⟨K,hdeg,hK⟩
  subst f
  let shape (p : Equiv.Perm (Fin K.degree)) :=
    finiteWindowRetainedShape k.2.property (fun v => Nat.zero_lt_succ (k.2.val v+1))
      legs K keep hord p
  let signedRead (d : Σ β : ReceiverLegs K.degree, SelectedPlaneShape (m := m) β) :=
    ∑ ξ : Equiv.Perm (Fin K.degree), (ξ.sign : ℂ) *
      if Prod.fst ∘ d.1 = (planeColourOfLabel D ∘ α) ∘ ξ then
        routeB_retainedExteriorRead D g j d.2 B col (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
      else 0
  calc
    _ = ∑ p : Equiv.Perm (Fin K.degree), signedRead ⟨_, shape p⟩ := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact congrArg signedRead (routeB_planeOccurrenceDegreeFibre_symm_retainedShape k legs owner K hK p)
    _ = _ := by
      unfold signedRead
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact routeB_exteriorSum_eq_fixedWordPlaneDatumSum D g j legs K k.2.property keep hord hK B col α u η

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
