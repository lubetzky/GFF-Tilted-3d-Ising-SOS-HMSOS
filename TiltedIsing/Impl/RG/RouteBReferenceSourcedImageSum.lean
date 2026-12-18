-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSourceRouting
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickImageSum
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSpectrum
import TiltedIsing.Impl.Reference.PlaneLatticeDictionary
import TiltedIsing.Impl.RG.CoefficientRgReferenceSamplingMargin

/-! # Reciprocal elimination with all ordered source owners -/

public section

open Classical TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- After source and field derivatives are evaluated in the incoming
symbols, the sum over reciprocal images is the ordinary route on
zero total transfer. Each local conservation check includes the
transfers of the source ordinals assigned to that vertex. -/
theorem GaussianOccurrenceFamily.routeB_sourcedImageSum_eq_of_exactSymbols
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (owner : Fin m → Fin r) (η : Fin m → ℝ × ℝ)
    (F : (Fin q → ℝ × ℝ) → Fin r → ℂ) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let S (v : Fin r) := ∑ l, if owner l = v then η l else 0
    let a (v : Fin r) := A.wickCenterCharges σ D.shell.p w α u v + referenceWickCenterMomentum (S v)
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let charge (t : Fin q → ℝ × ℝ) (v : Fin r) :=
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∑ l, infraredPhysicalMomenta D.shell.p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) l) + S v
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    let weight (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      (∏ e, criticalComplexShells D z true j (w e) (t e)) * ∏ v, F t v
    InfraredReciprocalMomentum total →
    (∀ t v, (∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0) →
      InfraredReciprocalMomentum (charge t v) → F t v ≠ 0 → charge t v = 0) →
    ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      (∑ s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
        weight (G.imageRoute a k s)) =
        if total = 0 then weight (G.routeMomenta a k) else 0 := by
  intro G S a b charge total weight hTotal hExact k
  let H := referenceWickAngularMomentumHom
  have hS : ∑ v, S v = ∑ l, η l := by
    unfold S
    rw [Finset.sum_comm]
    simp
  have hCharge : H (∑ v, a v) = total := by
    unfold a total
    rw [Finset.sum_add_distrib, map_add, ← referenceWickCenterMomentum_sum, hS]
    change referenceWickAngularMomentum (∑ v, A.wickCenterCharges σ D.shell.p w α u v) +
      referenceWickAngularMomentum (referenceWickCenterMomentum (∑ l, η l)) = _
    rw [A.wickCenterCharges_total root σ hc D.shell.p w α u, referenceWickAngularMomentum_center]
  have hLine (p : Fin q → ReferenceSamplingPlane) (hp : weight p ≠ 0) (e : Fin q) :
      criticalComplexShells D z true j (w e) (referenceWickAngularMomentum (p e)) ≠ 0 := by
    intro h
    apply hp
    dsimp only [weight, Function.comp_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ e) h, zero_mul]
  have hBranch (s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift)
      (hs : weight (G.imageRoute a k s) ≠ 0) :
      total = 0 ∧ G.imageRoute a k s = G.routeMomenta a k := by
    let t := referenceWickAngularMomentum ∘ G.imageRoute a k s
    refine A.routeB_source_imageRoute_eq_of_conservation root σ hc D.shell.p w α u owner η k s
      fun v => hExact t v (hLine _ hs) ?_ ?_
    · have hv := A.wickWord_physicalMomentum_eq_charge_add_divergence root σ hc D.shell.p w α u t v
      have hRec : InfraredReciprocalMomentum (H (∑ v, a v)) := hCharge.symm ▸ hTotal
      have hMod := G.imageRoute_reciprocal_of_totalReciprocal a k s v (Or.inr hRec)
      change InfraredReciprocalMomentum (H (a v) + G.momentumDivergence t v) at hMod
      dsimp only at hv
      dsimp only [charge]
      rw [hv]
      have hCenter :
          H (A.wickCenterCharges σ D.shell.p w α u v) =
            (jetWordMomentum D.shell.p (fun l => (b ((A.words v).get l), JetMultiIndex.zero)) +
              ∑ l, if A.owner (Fin.natAdd (q+q) l) = v then jetLabelSign (α l) • u l else 0) := by
        exact referenceWickAngularMomentum_center _
      change InfraredReciprocalMomentum
        (((jetWordMomentum D.shell.p (fun l => (b ((A.words v).get l), JetMultiIndex.zero)) +
          ∑ l, if A.owner (Fin.natAdd (q+q) l) = v then jetLabelSign (α l) • u l else 0) +
          G.momentumDivergence t v) + S v)
      simpa only [a, map_add, hCenter, show ∀ p, H (referenceWickCenterMomentum p) = p from
        referenceWickAngularMomentum_center, add_right_comm] using hMod
    · intro h
      apply hs
      change (∏ e, criticalComplexShells D z true j (w e) (t e)) * ∏ l, F t l = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ v) h, mul_zero]
  by_cases h : total = 0
  · rw [ite_eq_left h]
    have hsmall (hp : weight (G.routeMomenta a k) ≠ 0) (v : {v : Fin r // v ≠ G.root}) :
        ‖G.routeMomenta a k (G.parentLine v)‖ < 1 := by
      let D' := referenceLatticeOriented D
      let hdet := coefficientRgReferenceOrientedDet_pos D
      let L := coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
        (referenceLatticeOrientedFlavor D (w (G.parentLine v))) JetMultiIndex.zero JetMultiIndex.zero hz
      let C := D'.cutoffConvention hdet
      let p := G.routeMomenta a k (G.parentLine v)
      have hSpec : L.propagator.spectrum C p ≠ 0 := by
        rw [show L.propagator.spectrum C p = _ from
          coefficientRgComplexReferenceWickGraphLine_oriented_spectrum D z _ _ j _ _ _ hz p]
        simpa only [jetLegMultiplier_zero, one_mul] using hLine _ hp (G.parentLine v)
      have hb := L.propagator.spectrum_support C hSpec
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      refine hb.trans_lt ((div_lt_one (by positivity)).mpr ?_)
      have hcut := (referenceAdapted_noAliasCondition C
        (coefficientRgReferenceSamplingMargin_of_adaptedCutoff D' hdet)).2
      linarith [Real.pi_pos]
    convert G.sum_imageRoute_eq_of_exactSupport a k weight (fun s hs => (hBranch s hs).2) hsmall
      using 1
    congr!
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun s _ => by
      by_contra hs
      exact h (hBranch s hs).1

end TiltedIsing.Impl.RG
