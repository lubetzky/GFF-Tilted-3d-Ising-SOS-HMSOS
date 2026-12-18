-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
import TiltedIsing.Impl.RG.RouteBReferenceSourceRouting
import Mathlib.Tactic

/-! # Vertex momentum conservation with allocated labelled sources -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.GaussianOccurrenceFamily

open TiltedIsing.Impl.Reference.Packet7R1

/-- The unshifted route makes each mixed word exactly conserving when
the retained fields and sources have zero total physical momentum. -/
theorem routeB_source_word_conserves
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (alloc : Fin m → Fin r) (η : Fin m → ℝ × ℝ)
    (hzero : (∑ i, infraredPhysicalMomenta p α u i) + (∑ i, η i) = 0) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let S (v : Fin r) := ∑ i, if alloc i = v then η i else 0
    let a (v : Fin r) := A.wickCenterCharges σ p w α u v + referenceWickCenterMomentum (S v)
    ∀ (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) v,
      let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
      let b := routedSlotLabels σ w α
      let ℓ := routedSlotMomenta σ t u
      (∑ i, infraredPhysicalMomenta p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) i)
        + S v = 0 := by
  intro G S a k v t b ℓ
  let F : ReferenceSamplingPlane →+ (ℝ × ℝ) :=
    { toFun := referenceWickAngularMomentum
      map_zero' := by simp [referenceWickAngularMomentum]
      map_add' := by
        intro x y
        simp only [referenceWickAngularMomentum, neg_add, smul_add, map_add] }
  have htotal : F (∑ v, a v) = 0 := by
    rw [show (∑ v, a v) = (∑ v, A.wickCenterCharges σ p w α u v) +
      ∑ v, referenceWickCenterMomentum (S v) from Finset.sum_add_distrib]
    rw [map_add, show F (∑ v, A.wickCenterCharges σ p w α u v) =
      ∑ i, infraredPhysicalMomenta p α u i from A.wickCenterCharges_total root σ hc p w α u]
    have hsource : F (∑ v, referenceWickCenterMomentum (S v)) = ∑ i, η i := by
      rw [map_sum]
      change (∑ v, referenceWickAngularMomentum (referenceWickCenterMomentum (S v))) = _
      simp only [referenceWickAngularMomentum_center, S]
      rw [Finset.sum_comm]
      simp
    rw [hsource, hzero]
  have hres : F (a v + G.momentumDivergence (G.routeMomenta a k) v) = 0 := by
    by_cases hv : v = G.root
    · rw [hv, G.routeMomenta_rootResidual]
      exact htotal
    · rw [G.routeMomenta_conserves a k v hv, map_zero]
  rw [map_add, ← G.momentumDivergence_map] at hres
  have hdiv := A.wickWord_physicalMomentum_eq_charge_add_divergence root σ hc p w α u t v
  change (∑ i, infraredPhysicalMomenta p (b ∘ (A.words v).get)
    (ℓ ∘ (A.words v).get) i) = _ at hdiv
  rw [hdiv]
  change F (A.wickCenterCharges σ p w α u v + referenceWickCenterMomentum (S v)) +
    G.momentumDivergence t v = 0 at hres
  rw [map_add] at hres
  change referenceWickAngularMomentum (A.wickCenterCharges σ p w α u v) +
    referenceWickAngularMomentum (referenceWickCenterMomentum (S v)) +
    G.momentumDivergence t v = 0 at hres
  rw [referenceWickAngularMomentum_center, add_right_comm] at hres
  simpa only [wickCenterCharges, referenceWickAngularMomentum_center, b, G,
    routedSlotLabels, Function.comp_apply] using! hres

end TiltedIsing.Impl.RG.GaussianOccurrenceFamily
