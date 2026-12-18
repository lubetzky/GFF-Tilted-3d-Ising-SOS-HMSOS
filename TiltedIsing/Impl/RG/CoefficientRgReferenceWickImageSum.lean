-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickNoAlias
import TiltedIsing.Impl.RG.CoefficientRgReferenceSamplingMargin
import all TiltedIsing.Impl.RG.CriticalFlowReferenceGraphSampling
import Mathlib.Tactic

/-! # Removing reciprocal branches after incoming symbol evaluation -/

public section

open Classical
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG

/-- Exact ordinary conservation leaves a single reciprocal branch in
any pointwise routed integrand. If the ordinary route has nonzero
weight, its tree momenta lie far enough inside the reciprocal range
to occur among the actual periodization images. A zero ordinary
weight makes the entire image sum zero. -/
theorem DiracConnectedIncidence.sum_imageRoute_eq_of_exactSupport
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (B : (Fin q → ReferenceSamplingPlane) → ℂ)
    (hB : ∀ s, B (G.imageRoute a k s) ≠ 0 → G.imageRoute a k s = G.routeMomenta a k)
    (hsmall : B (G.routeMomenta a k) ≠ 0 →
      ∀ v : {v : V // v ≠ G.root}, ‖G.routeMomenta a k (G.parentLine v)‖ < 1) :
    (∑ s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift,
      B (G.imageRoute a k s)) = B (G.routeMomenta a k) := by
  let T := {v : V // v ≠ G.root}
  let p := G.routeMomenta a k
  have htree (s : T → ReferenceShift × ReferenceShift) (v : T) :
      G.imageRoute a k s (G.parentLine v) = referenceShiftAt (p (G.parentLine v)) (s v) := by
    have hv : G.treeLoopEquiv.symm (G.parentLine v) = Sum.inl v :=
      G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inl v)
    simp only [DiracConnectedIncidence.imageRoute, Function.comp_apply, hv, Sum.elim_inl, p]
  by_cases hp : B p = 0
  · rw [show B (G.routeMomenta a k) = 0 from hp]
    apply Finset.sum_eq_zero
    intro s _
    by_contra hs
    exact hs ((congrArg B (hB s hs)).trans hp)
  · choose s hs using fun v : T => referenceShiftAt_exists_of_norm_lt_one _
      (hsmall hp v)
    have hroute : G.imageRoute a k s = p := by
      funext e
      obtain ⟨i, rfl⟩ := G.treeLoopEquiv.surjective e
      cases i with
      | inl v => rw [G.treeLoopEquiv_inl, htree, hs]
      | inr e => simp only [G.treeLoopEquiv_inr, G.imageRoute_loop, p, G.routeMomenta_loop]
    rw [Finset.sum_eq_single s]
    · rw [hroute]
    · intro t _ hts
      by_contra ht
      apply hts
      funext v
      apply referenceShiftAt_injective
      rw [hs, ← htree, hB t ht]
    · simp

/-- For the actual normalized reference lines and complete incoming
symbols, the reciprocal branch sum collapses to the ordinary route
whenever each incoming symbol conserves ordinary momentum. If the
retained total is a nonzero reciprocal momentum, its branch sum
vanishes. The incoming trim and full Wick expansion can use this
criterion at arbitrary inherited degree (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceImageSum_eq_of_exactSymbols
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (a : Fin r → ReferenceSamplingPlane)
    (K : Fin r → JetKernel D.shell.p) (hword : ∀ v, 1 ≤ (A.words v).length)
    (hK : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let d (v : Fin r) := (A.words v).length - 1
    let h (v : Fin r) : (A.words v).length = d v + 1 := by
      dsimp [d]
      have := hword v
      omega
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let line e := coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
      (referenceLatticeOrientedFlavor D (w e)) JetMultiIndex.zero JetMultiIndex.zero hz
    let f e := (line e).propagator.spectrum (D'.cutoffConvention hdet)
    let B (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∏ e, f e (p e)) *
        ∏ v, (K v).symbol (d v) (b ∘ (A.words v).get ∘ Fin.cast (h v).symm)
          (ℓ ∘ (A.words v).get ∘ Fin.cast (h v).symm)
    (∀ v, referenceWickAngularMomentum (a v) =
      jetWordMomentum D.shell.p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
        ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0) →
    InfraredReciprocalMomentum (referenceWickAngularMomentum (∑ v, a v)) →
    (∀ i, momentumNorm (u i) ≤ jetEnlargedSamplingRadius D j) →
    ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      (∑ s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
        B (G.imageRoute a k s)) = if (∑ v, a v) = 0 then B (G.routeMomenta a k) else 0 := by
  intro G b d h D' hdet line f B hcharge htotal hu k
  let T := {v : Fin r // v ≠ G.root}
  have hf (p : Fin q → ReferenceSamplingPlane) (hp : B p ≠ 0) (e : Fin q) : f e (p e) ≠ 0 := by
    intro hzero
    exact hp (by
      unfold B
      rw [Finset.prod_eq_zero (Finset.mem_univ e) hzero, zero_mul])
  have hbranch (s : T → ReferenceShift × ReferenceShift) (hB : B (G.imageRoute a k s) ≠ 0) :
      (∑ v, a v = 0) ∧ G.imageRoute a k s = G.routeMomenta a k := by
    let p := G.imageRoute a k s
    let t := referenceWickAngularMomentum ∘ p
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    have ht (e : Fin q) : momentumNorm (t e) ≤ jetEnlargedSamplingRadius D j :=
      coefficientRgComplexReferenceWickGraphLine_oriented_spectrum_radius D z (some (0 : Fin 1)) none
        j (w e) JetMultiIndex.zero JetMultiIndex.zero hz (p e) (hf p hB e)
    apply A.imageRoute_eq_of_nonzero_exactSymbols root σ hc D.shell.p w α u a K hword hK
      k s hcharge htotal ht hu
    intro v d' h'
    have hd : d' = d v := by have := h v; omega
    subst d'
    intro hv
    apply hB
    change (∏ e, f e (p e)) * ∏ v, (K v).symbol (d v)
      (b ∘ (A.words v).get ∘ Fin.cast (h v).symm) (ℓ ∘ (A.words v).get ∘ Fin.cast (h v).symm) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ v) hv, mul_zero]
  by_cases ha : (∑ v, a v) = 0
  · rw [ite_eq_left ha]
    have hsmall (hp : B (G.routeMomenta a k) ≠ 0) (v : T) :
        ‖G.routeMomenta a k (G.parentLine v)‖ < 1 := by
      let C := D'.cutoffConvention hdet
      have hcut := (referenceAdapted_noAliasCondition C
        (coefficientRgReferenceSamplingMargin_of_adaptedCutoff D' hdet)).2
      have hr : referencePhysicalSupportRadius C / (2 * Real.pi) < 1 := by
        apply (div_lt_one (by positivity)).mpr
        linarith [Real.pi_pos]
      have hb := (line (G.parentLine v)).propagator.spectrum_support C
        (hf _ hp (G.parentLine v))
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      exact hb.trans_lt hr
    convert G.sum_imageRoute_eq_of_exactSupport a k B (fun s hs => (hbranch s hs).2) hsmall
      using 1
    congr!
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro s _
    by_contra hs
    exact ha (hbranch s hs).1

end TiltedIsing.Impl.RG
