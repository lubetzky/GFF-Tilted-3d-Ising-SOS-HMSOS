-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchSymbols
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import Mathlib.Tactic

/-! # Exact output momentum of the complete routed Wick symbols -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceWickSymbol_cast_degree
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {N d : ℕ}
    (hd : N = d + 2) (hN : N = (N - 1) + 1)
    (b : Fin N → Fin 4) (u : Fin N → ℝ × ℝ) :
    K.symbol (N - 1) (b ∘ Fin.cast hN.symm) (u ∘ Fin.cast hN.symm) =
      K.symbol (d + 1) (b ∘ Fin.cast hd.symm) (u ∘ Fin.cast hd.symm) := by
  subst N
  rfl

/-- The complete product in the signed Wick integral vanishes for
nonzero reciprocal outgoing momentum if each inherited input
conserves exact physical momentum. For exactly conserving output
the same sum is the continuum route, with the original color masks
and the same normalized shells. The degree of an inherited word is
arbitrary (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceWickSymbolImageSum_eq_of_exactSupport
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p)
    (hK : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u) :
    let a := A.wickCenterCharges σ D.shell.p w α u
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let π := A.routedSlotsEquiv d hd
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let slot (v : Fin r) (i : Fin (d v + 2)) := π ⟨v, i⟩
    let B (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∏ e, criticalComplexShells D z true j (w e) (t e)) *
        ∏ v, if mask v (b ∘ slot v) then
          (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0
    ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      (∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift, B (G.imageRoute a k h)) =
        if (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 then B (G.routeMomenta a k) else 0 := by
  intro a G π b slot B k
  by_cases hm : ∀ v, mask v (b ∘ slot v)
  · have hword (v : Fin r) : 1 ≤ (A.words v).length := by rw [hd]; omega
    have hcharge (v : Fin r) :
        referenceWickAngularMomentum (a v) =
          jetWordMomentum D.shell.p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
            ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0 := by
      simp [a, GaussianOccurrenceFamily.wickCenterCharges, b]
    have htotal := A.wickCenterCharges_total root σ hc D.shell.p w α u
    have hrecip : InfraredReciprocalMomentum (referenceWickAngularMomentum (∑ v, a v)) := by
      rw [htotal]
      exact hu.2
    have hiff : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 ↔ (∑ v, a v) = 0 := by
      rw [← htotal]
      change referenceWickAngularMomentumHom (∑ v, a v) = 0 ↔ _
      rw [← map_zero referenceWickAngularMomentumHom]
      exact referenceWickAngularMomentum_injective.eq_iff
    have hvertex (v : Fin r) (ℓ : Fin (q + q + n) → ℝ × ℝ)
        (h : (A.words v).length = ((A.words v).length - 1) + 1) :
        (K v).symbol ((A.words v).length - 1)
          (b ∘ (A.words v).get ∘ Fin.cast h.symm) (ℓ ∘ (A.words v).get ∘ Fin.cast h.symm) =
        (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) :=
      referenceWickSymbol_cast_degree (K v) (hd v) h (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get)
    have hspectrum (p : Fin q → ReferenceSamplingPlane) (e : Fin q) :
        let D' := referenceLatticeOriented D
        let hdet := coefficientRgReferenceOrientedDet_pos D
        ((coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
          (referenceLatticeOrientedFlavor D (w e)) JetMultiIndex.zero JetMultiIndex.zero hz).propagator.spectrum
          (D'.cutoffConvention hdet)) (p e) =
          criticalComplexShells D z true j (w e) (referenceWickAngularMomentum (p e)) := by
      simp only [coefficientRgComplexReferenceWickGraphLine_oriented_spectrum, jetLegMultiplier_zero,
        one_mul]
    have hsum := coefficientRgComplexReferenceImageSum_eq_of_exactSymbols D z j hz A root σ hc w α u a K
      hword hK hcharge hrecip hu.1 k
    let hlen (v : Fin r) : (A.words v).length = ((A.words v).length - 1) + 1 := by
      have := hword v
      omega
    let S (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∏ e, criticalComplexShells D z true j (w e) (t e)) *
        ∏ v, (K v).symbol ((A.words v).length - 1) (b ∘ (A.words v).get ∘ Fin.cast (hlen v).symm)
          (ℓ ∘ (A.words v).get ∘ Fin.cast (hlen v).symm)
    have hS (p : Fin q → ReferenceSamplingPlane) : S p = B p := by
      simp only [S, B, ite_eq_left (hm _)]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      exact hvertex v _ (hlen v)
    have hSsum :
        (∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift, S (G.imageRoute a k h)) =
          if (∑ v, a v) = 0 then S (G.routeMomenta a k) else 0 := by
      simp only [hspectrum] at hsum
      dsimp only [S]
      convert hsum using 1 <;> congr!
    simpa only [hS, hiff] using hSsum
  · push Not at hm
    obtain ⟨v, hv⟩ := hm
    have hB (p : Fin q → ReferenceSamplingPlane) : B p = 0 := by
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      let F (i : Fin r) :=
        if mask i (b ∘ slot i) then (K i).symbol (d i + 1) (b ∘ slot i) (ℓ ∘ slot i) else 0
      have hzv : F v = 0 := ite_eq_right hv
      change _ * (∏ i, F i) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ v) hzv, mul_zero]
    simp [hB]

end TiltedIsing.Impl.RG
