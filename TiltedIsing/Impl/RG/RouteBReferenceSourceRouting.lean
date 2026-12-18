-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterCharge
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import Mathlib.Tactic

/-! # Allocated source momenta in a signed Wick matching -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Exact conservation of the mixed incoming tests eliminates reciprocal
shifts in the signed Wick route. The center charge includes the allocated
labelled source momenta, and the routed line still uses its original
white index and black-to-white orientation. -/
theorem GaussianOccurrenceFamily.routeB_source_imageRoute_eq_of_conservation
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (alloc : Fin m → Fin r) (η : Fin m → ℝ × ℝ) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let S (v : Fin r) := ∑ i, if alloc i = v then η i else 0
    let a (v : Fin r) := A.wickCenterCharges σ p w α u v + referenceWickCenterMomentum (S v)
    ∀ (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
      (s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift),
      let t := referenceWickAngularMomentum ∘ G.imageRoute a k s
      let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
        (fun e => jetWhiteLabel (w e))) α
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∀ v, (∑ j, infraredPhysicalMomenta p (b ∘ (A.words v).get)
        (ℓ ∘ (A.words v).get) j) + S v = 0) →
      (∑ i, infraredPhysicalMomenta p α u i) + (∑ i, η i) = 0 ∧
        G.imageRoute a k s = G.routeMomenta a k := by
  classical
  intro G S a k s t b ℓ htest
  let F : ReferenceSamplingPlane →+ (ℝ × ℝ) :=
    { toFun := referenceWickAngularMomentum
      map_zero' := by simp [referenceWickAngularMomentum]
      map_add' := by
        intro a b
        simp only [referenceWickAngularMomentum, neg_add, smul_add, map_add] }
  have hlocal (v : Fin r) : F (a v) + G.momentumDivergence t v = 0 := by
    have hv := A.wickWord_physicalMomentum_eq_charge_add_divergence root σ hc p w α u t v
    have ht := htest v
    change (∑ j, infraredPhysicalMomenta p (b ∘ (A.words v).get)
      (ℓ ∘ (A.words v).get) j) + S v = 0 at ht
    rw [hv] at ht
    change F (A.wickCenterCharges σ p w α u v + referenceWickCenterMomentum (S v)) + _ = _
    rw [map_add]
    have hS : F (referenceWickCenterMomentum (S v)) = S v :=
      referenceWickAngularMomentum_center _
    rw [hS]
    rw [add_right_comm]
    change referenceWickAngularMomentum (A.wickCenterCharges σ p w α u v) +
      G.momentumDivergence t v + S v = 0
    simpa only [wickCenterCharges, referenceWickAngularMomentum_center, b, G, Function.comp_apply] using! ht
  have htotal := G.totalCharge_eq_zero_of_exactAngularConservation a t hlocal
  refine ⟨?_, G.imageRoute_eq_of_exactAngularConservation a k s (fun v _ => hlocal v)⟩
  have h := congrArg F htotal
  change F (∑ v, (A.wickCenterCharges σ p w α u v + referenceWickCenterMomentum (S v))) = F 0 at h
  rw [Finset.sum_add_distrib, map_add, F.map_zero] at h
  have hsource : F (∑ v, referenceWickCenterMomentum (S v)) = ∑ i, η i := by
    rw [map_sum]
    change (∑ v, referenceWickAngularMomentum (referenceWickCenterMomentum (S v))) = _
    simp only [referenceWickAngularMomentum_center, S]
    rw [Finset.sum_comm]
    simp
  rw [hsource] at h
  exact (congrArg (fun z => z + ∑ i, η i) (A.wickCenterCharges_total root σ hc p w α u)).symm.trans h

end TiltedIsing.Impl.RG
