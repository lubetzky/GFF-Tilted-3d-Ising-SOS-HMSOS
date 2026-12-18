-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRoutedCharge
public import TiltedIsing.Impl.RG.RouteBReferenceRoutedChildReadout
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge

/-! # Exact momentum conservation on the vacuum matching route -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- For flavour-neutral children the matching route uses only the
ordered source charges. The local source sum in child order then
cancels the physical momenta of that child's fields exactly. -/
theorem vacuumRoutedLocalCharge_eq_zero {r q m : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q+q+0)) (root : Fin r)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (η : Fin m → ReferenceSamplingPlane) (hη : ∑ l, η l = 0) :
    let labels v := routedSlotLabels σ w (Fin.elim0 : Fin 0 → Fin 4) ∘ (A.words v).get
    (∀ v, (∑ k, referenceFlavorCharge (labels v k)) = 0) →
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    ∀ (k : {l : Fin q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane) v,
      let t := referenceWickAngularMomentum ∘ G.routeMomenta
        (fun v => ∑ l, if owner l = v then η l else 0) k
      let s := item5AllocationSlotsEquiv owner v
      (∑ i, infraredPhysicalMomenta p (labels v)
        (routedSlotMomenta σ t Fin.elim0 ∘ (A.words v).get) i) +
        ∑ l, referenceWickAngularMomentum (η (s l).val) = 0 := by
  classical
  intro labels hNeutral G k v t s
  let α : Fin 0 → Fin 4 := Fin.elim0
  let u : Fin 0 → ℝ × ℝ := Fin.elim0
  let ξ := referenceWickAngularMomentum ∘ η
  have hξ : ∑ l, ξ l = 0 := by
    simp only [ξ, Function.comp_apply, referenceWickAngularMomentum, ← Finset.smul_sum,
      Finset.sum_neg_distrib, ← map_sum, hη, map_zero, neg_zero, smul_zero]
  have hCenter (v : Fin r) : A.wickCenterCharges σ p w α u v = 0 := by
    unfold GaussianOccurrenceFamily.wickCenterCharges
    have h := jetWordMomentum_eq_zero_of_referenceFlavorNeutral p
      (fun k => (labels v k, JetMultiIndex.zero)) (hNeutral v)
    change referenceWickCenterMomentum
      (jetWordMomentum p (fun k => (labels v k, JetMultiIndex.zero)) + ∑ i : Fin 0, _) = 0
    simp only [h, Finset.univ_eq_empty, Finset.sum_empty, add_zero, referenceWickCenterMomentum,
      map_zero, smul_zero]
  have hSource (v : Fin r) :
      referenceWickCenterMomentum (∑ l, if owner l = v then ξ l else 0) =
        ∑ l, if owner l = v then η l else 0 := by
    have h (l : Fin m) : (if owner l = v then ξ l else 0) =
        referenceWickAngularMomentum (if owner l = v then η l else 0) := by
      split <;> simp [ξ, *, referenceWickAngularMomentum]
    rw [show (∑ l, if owner l = v then ξ l else 0) =
      referenceWickAngularMomentum (∑ l, if owner l = v then η l else 0) by
        simp_rw [h]
        simp only [referenceWickAngularMomentum, ← Finset.smul_sum, Finset.sum_neg_distrib, ← map_sum]]
    exact referenceWickCenterMomentum_angular _
  have hcLocal := A.routeB_source_word_conserves root σ hc p w α u owner ξ
    (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] using hξ) k v
  simp only [hCenter, zero_add, hSource] at hcLocal
  change (∑ i, infraredPhysicalMomenta p (labels v)
    (routedSlotMomenta σ t u ∘ (A.words v).get) i) + (∑ l, if owner l = v then ξ l else 0) = 0 at hcLocal
  change (∑ i, infraredPhysicalMomenta p (labels v)
    (routedSlotMomenta σ t u ∘ (A.words v).get) i) + ∑ l, ξ (s l).val = 0
  rw [s.sum_comp (fun l => ξ l.val)]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter] at hcLocal
  simpa only [Finset.subtype_univ] using hcLocal

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
