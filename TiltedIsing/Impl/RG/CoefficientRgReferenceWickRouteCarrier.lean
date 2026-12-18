-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchSymbols
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import Mathlib.Tactic

/-! # The incoming physical carriers on the exact Wick route -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Every complete vertex symbol on the unshifted route is evaluated
at exact zero total momentum if the retained physical momentum is
zero. With the retained and line radius bounds, the complete word
is in the incoming physical carrier, with its original occurrence
ordering. The root uses the retained total, so the same result
covers every vertex (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem GaussianOccurrenceFamily.wickWord_carrier_of_routeMomenta
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (hzero : (∑ i, infraredPhysicalMomenta p α u i) = 0) {R : ℝ}
    (hu : ∀ i, momentumNorm (u i) ≤ R) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a := A.wickCenterCharges σ p w α u
    ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
      let slot (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
      (∀ e, momentumNorm (t e) ≤ R) →
      ∀ v, JetPhysicalCarrier p R (b ∘ slot v) (ℓ ∘ slot v) ∧
        (∑ i, infraredPhysicalMomenta p (b ∘ slot v) (ℓ ∘ slot v) i) = 0 := by
  intro G a k t ℓ b slot ht v
  let F := referenceWickAngularMomentumHom
  have ha : ∑ v, a v = 0 := by
    apply referenceWickAngularMomentum_injective
    rw [show referenceWickAngularMomentum (∑ v, a v) = _ from
      A.wickCenterCharges_total root σ hc p w α u, hzero]
    exact (F.map_zero).symm
  have hconserve (v : Fin r) : a v + G.momentumDivergence (G.routeMomenta a k) v = 0 := by
    by_cases hv : v = G.root
    · rw [hv]
      exact G.routeMomenta_conserves_root a k ha
    · exact G.routeMomenta_conserves a k v hv
  have hsum (v : Fin r) :
      (∑ i, infraredPhysicalMomenta p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) i) = 0 := by
    have h := A.wickWord_physicalMomentum_eq_charge_add_divergence root σ hc p w α u t v
    change (∑ i, infraredPhysicalMomenta p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) i) =
      (jetWordMomentum p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
        ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0) +
        G.momentumDivergence t v at h
    have ha' : F (a v) =
        jetWordMomentum p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
          ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0 :=
      referenceWickAngularMomentum_center _
    rw [h, ← ha']
    change F (a v) + G.momentumDivergence (F ∘ G.routeMomenta a k) v = 0
    rw [G.momentumDivergence_map F, ← map_add, hconserve v, map_zero]
  have hslot (i : Fin (A.words v).length) :
      slot v (Fin.cast (hd v) i) = (A.words v).get i := by
    simp [slot, GaussianOccurrenceFamily.routedSlotsEquiv, GaussianOccurrenceFamily.wordSlotsEquiv]
  have hsum' : (∑ i, infraredPhysicalMomenta p (b ∘ slot v) (ℓ ∘ slot v) i) = 0 := by
    rw [← (finCongr (hd v)).sum_comp (infraredPhysicalMomenta p (b ∘ slot v) (ℓ ∘ slot v))]
    simpa only [Function.comp_apply, infraredPhysicalMomenta, finCongr_apply, hslot] using hsum v
  refine ⟨⟨?_, ⟨0, 0, ?_⟩⟩, hsum'⟩
  · intro i
    have hℓ (i : Fin (q + q + n)) : momentumNorm (ℓ i) ≤ R := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun e => ?_) (fun e => ?_) i
        · simpa only [ℓ, Fin.append_left, Function.comp_apply] using ht (σ.symm e)
        · simpa only [ℓ, Fin.append_left, Fin.append_right] using ht e
      · simpa only [ℓ, Fin.append_right] using hu i
    exact hℓ (slot v i)
  · simp only [hsum', Int.cast_zero, mul_zero]
    exact Prod.ext rfl rfl

end TiltedIsing.Impl.RG
