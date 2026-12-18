-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorLocalJet
import TiltedIsing.Impl.RG.JetKernelQuarticRelativeRows
import Mathlib.Tactic

/-! # Reindexing the undifferentiated quadratic words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The undifferentiated quadratic part is exactly the sum over ordered
flavour labels and positions measured relative to the anchor. The
reindexing preserves the signed rows and uses all flavour pairs. -/
theorem witnessEndpoint_sampledSum_bilinearIndex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (anchor : Q[Γ]) {M : Type*} [AddCommMonoid M]
    (f : FiniteVolumeBBFSiteWordIndex Γ n → M) :
    (∑ j, if witnessEndpointSampledIsQuadraticJet j then f j else 0) =
      ∑ α : Fin 2 → Fin 4, ∑ p : Fin 2 → Q[Γ],
        f (witnessEndpointSampledBilinearIndex Γ hn α anchor p) := by
  let I := FiniteVolumeBBFSiteWordIndex Γ n
  let S := (Finset.univ : Finset I).filter witnessEndpointSampledIsQuadraticJet
  let J (v : (Fin 2 → Fin 4) × (Fin 2 → Q[Γ])) :=
    witnessEndpointSampledBilinearIndex Γ hn v.1 anchor v.2
  have hcoord (v : (Fin 2 → Fin 4) × (Fin 2 → Q[Γ])) (l : Fin 2) :
      finiteVolumeBBFSiteWordCoordinates Γ (J v).1 (J v).2 l =
        ((v.1 l, JetMultiIndex.zero), anchor + v.2 l) :=
    congrFun ((finiteVolumeBBFSiteWordCoordinates Γ 0).apply_symm_apply _) l
  rw [← Finset.sum_filter]
  change (∑ j ∈ S, f j) = _
  rw [← Fintype.sum_prod_type (fun v : (Fin 2 → Fin 4) × (Fin 2 → Q[Γ]) => f (J v))]
  symm
  refine Finset.sum_bij (fun v _ => J v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
    change (∑ l : Fin 2, (finiteVolumeBBFSiteWordCoordinates Γ (J v).1 (J v).2 l).1.2.order) = 0
    simp only [hcoord, JetMultiIndex.zero, JetMultiIndex.order, Pi.zero_apply, Finset.sum_const_zero]
  · intro v _ v' _ h
    let read (j : I) (l : Fin 2) :=
      finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 (Fin.castLE (Nat.le_add_left 2 j.1.val) l)
    have hr (l : Fin 2) : ((v.1 l, JetMultiIndex.zero), anchor + v.2 l) =
        ((v'.1 l, JetMultiIndex.zero), anchor + v'.2 l) :=
      (hcoord v l).symm.trans ((congrArg (fun j => read j l) h).trans (hcoord v' l))
    apply Prod.ext
    · funext l
      exact congrArg (fun a : JetLeg × Q[Γ] => a.1.1) (hr l)
    · funext l
      exact add_left_cancel (congrArg Prod.snd (hr l))
  · intro j hj
    obtain ⟨k, y⟩ := j
    have hjet := (Finset.mem_filter.mp hj).2
    have hk : k = ⟨0, by omega⟩ := Fin.ext (by
      change k.val = 0
      have hdegree : k.val + 2 = 2 := hjet.1
      omega)
    subst k
    let z := finiteVolumeBBFSiteWordCoordinates Γ 0 y
    let α (l : Fin 2) := (z l).1.1
    let p (l : Fin 2) := (z l).2 - anchor
    refine ⟨⟨α, p⟩, Finset.mem_univ _, ?_⟩
    have hderiv : (fun l : Fin 2 => (z l).1.2) = fun _ => JetMultiIndex.zero :=
      (jetDerivativeWord_order_eq_zero_iff _).mp hjet.2
    apply congrArg (Sigma.mk (⟨0, by omega⟩ : Fin (2 * n)))
    apply (finiteVolumeBBFSiteWordCoordinates Γ 0).injective
    funext l
    rw [Equiv.apply_symm_apply]
    have hd := congrFun hderiv l
    change ((α l, JetMultiIndex.zero), anchor + p l) = z l
    exact Prod.ext (Prod.ext rfl hd.symm) (by dsimp only [p]; abel)

end TiltedIsing.Impl.Transfer
