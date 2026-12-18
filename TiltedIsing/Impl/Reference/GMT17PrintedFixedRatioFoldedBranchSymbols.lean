-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedSpectrum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchSymbols
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSymbols
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickSymbolSupport
import Mathlib.Tactic

/-! # Complete incoming symbols of an ordered folded Taylor matching -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem foldedTaylorWickBranchFactors
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ)
    {q n : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (p : Fin q → ReferenceSamplingPlane)
    (m : Fin (q + q + n) → JetMultiIndex) (x : Fin (q + q + n) → ℤ × ℤ) :
    let black (e : Fin q) := Fin.castAdd n (Fin.castAdd q (σ e))
    let white (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let retain (i : Fin n) := Fin.natAdd (q + q) i
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let t := referenceWickAngularMomentum ∘ p
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    let f e := foldedTaylorLineSpectrum D z j (w e) (m (black e)) (m (white e))
    (jetSymbolPhase α u (x ∘ retain) * jetWordMultiplier α (m ∘ retain) u) *
        (∏ e, Complex.exp (referenceLatticeFourierPairing (p e)
          ![(x (black e) - x (white e)).1, (x (black e) - x (white e)).2]) * f e (p e)) =
      (jetSymbolPhase b ℓ x * jetWordMultiplier b m ℓ) *
        ∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e) := by
  intro black white retain b t ℓ f
  let π : (Fin n ⊕ (Fin q ⊕ Fin q)) ≃ Fin (q + q + n) :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr
      ((Equiv.sumCongr σ (Equiv.refl _)).trans finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv)
  have hbSlot (e : Fin q) : π (Sum.inr (Sum.inl e)) = black e := rfl
  have hwSlot (e : Fin q) : π (Sum.inr (Sum.inr e)) = white e := rfl
  have hrSlot (i : Fin n) : π (Sum.inl i) = retain i := rfl
  have hb (e : Fin q) : b (π (Sum.inr (Sum.inl e))) = jetBlackLabel (w e) := by
    simp only [hbSlot, black, b, Fin.append_left, Equiv.symm_apply_apply]
  have hw (e : Fin q) : b (π (Sum.inr (Sum.inr e))) = jetWhiteLabel (w e) := by
    simp only [hwSlot, white, b, Fin.append_left, Fin.append_right]
  have hk : Sum.elim u (Sum.elim t t) ∘ π.symm = ℓ := by
    symm
    apply (π.eq_comp_symm _ _).mpr
    funext i
    rcases i with i | (e | e)
    · simp only [Function.comp_apply, hrSlot, retain, ℓ, Fin.append_right, Sum.elim_inl]
    · simp only [Function.comp_apply, hbSlot, black, ℓ, Fin.append_left, Sum.elim_inr,
        Sum.elim_inl, Equiv.symm_apply_apply]
    · simp only [Function.comp_apply, hwSlot, white, ℓ, Fin.append_left, Fin.append_right, Sum.elim_inr]
  have h := referenceWickRoutedWord_factors π b w u p m x hb hw
  change jetSymbolPhase b (Sum.elim u (Sum.elim t t) ∘ π.symm) x = _ ∧
    jetWordMultiplier b m (Sum.elim u (Sum.elim t t) ∘ π.symm) = _ at h
  rw [hk] at h
  have hret : jetSymbolPhase α u (x ∘ retain) =
      ∏ i, renormalizedLatticeCharacter (jetLabelSign (α i) • u i) (x (retain i)) := by
    simp only [jetSymbolPhase, Finset.mul_sum, Complex.exp_sum, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro i _
    unfold renormalizedLatticeCharacter momentumPairing sourceMomentumDot
    rw [← Complex.ofReal_mul]
    apply congrArg (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
    let d := jetLabelSign (α i)
    let y := rgIntegerDisplacement (x (retain i))
    change d * ((u i).1 * y.1 + (u i).2 * y.2) =
      (d * (u i).1) * y.1 + (d * (u i).2) * y.2
    ring
  have hs (e : Fin q) : f e (p e) =
      (jetLegMultiplier (jetBlackLabel (w e)) (m (black e)) (t e) *
        jetLegMultiplier (jetWhiteLabel (w e)) (m (white e)) (t e)) *
        printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e) :=
    rfl
  rw [h.1, h.2, hret]
  have hrLabel (i : Fin n) : b (retain i) = α i := Fin.append_right _ _ i
  simp only [hbSlot, hwSlot, hrSlot, hrLabel]
  simp_rw [hs, ← mul_assoc, Finset.prod_mul_distrib]
  unfold jetWordMultiplier
  simp only [Function.comp_apply]
  ac_rfl

/-- Reassemble the complete ordered child symbols on a reciprocal branch
of the actual folded Taylor pairing. The retained slots, line jets and
color masks remain on their original occurrences (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorWickBranch_eq_symbols
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, 1 + z k ≠ 0)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (pin : (v : Fin r) → Fin (d v + 2))
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) α u) :
    let a := A.wickCenterCharges σ chartCellFermi w α u
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let π := A.routedSlotsEquiv d hd
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let slot (v : Fin r) (i : Fin (d v + 2)) := π ⟨v, i⟩
    let black (e : Fin q) := Fin.castAdd n (Fin.castAdd q (σ e))
    let white (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let retain (i : Fin n) := Fin.natAdd (q + q) i
    let X (v : Fin r) := (Fin (d v + 2) → JetMultiIndex) × JetAnchoredPositionTupleAt (d v + 1) (pin v)
    let x (i : (v : Fin r) → X v) (l : Fin (q + q + n)) := (i (π.symm l).1).2.val (π.symm l).2
    let m (i : (v : Fin r) → X v) (l : Fin (q + q + n)) := (i (π.symm l).1).1 (π.symm l).2
    let W (i : (v : Fin r) → X v) :=
      ∏ v, if mask v (b ∘ slot v) then
        (K v).value (d v + 2) (fun l => (b (slot v l), (i v).1 l)) (i v).2.val else 0
    let f (i : (v : Fin r) → X v) e :=
      foldedTaylorLineSpectrum D z j (w e) (m i (black e)) (m i (white e))
    ∀ (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
      (h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift),
      let p := G.imageRoute a k h
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∑' i : (v : Fin r) → X v, W i *
        ((jetSymbolPhase α u (x i ∘ retain) * jetWordMultiplier α (m i ∘ retain) u) *
          ∏ e, Complex.exp (referenceLatticeFourierPairing (p e)
            ![(x i (black e) - x i (white e)).1, (x i (black e) - x i (white e)).2]) * f i e (p e))) =
      (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
        ∏ v, if mask v (b ∘ slot v) then
          (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0 := by
  intro a G π b slot black white retain X x m W f k h p t ℓ
  let B := ∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)
  trans (∑' i : (v : Fin r) → X v,
    (W i * (jetSymbolPhase b ℓ (x i) * jetWordMultiplier b (m i) ℓ)) * B)
  · apply tsum_congr
    intro i
    simpa only [mul_assoc] using congrArg (W i * ·)
      (foldedTaylorWickBranchFactors D z j σ w α u p (m i) (x i))
  rw [tsum_mul_right]
  change _ * B = B * _
  rw [mul_comm _ B]
  by_cases hB : B = 0
  · simp [hB]
  have ht (e : Fin q) : momentumNorm (t e) ≤ chartCellSamplingRadius E j := by
    have hn : printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e) ≠ 0 := by
      intro he
      exact hB (Finset.prod_eq_zero (Finset.mem_univ e) he)
    exact printedFixedRatioFoldedCausalTaylorMultiplier_support D E z hz hj hguard (w e) (t e) hn
  have hcharge (v : Fin r) :
      referenceWickAngularMomentum (a v) =
        jetWordMomentum chartCellFermi (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
          ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0 := by
    simp [a, GaussianOccurrenceFamily.wickCenterCharges, b]
  have htotal : InfraredReciprocalMomentum (referenceWickAngularMomentum (∑ v, a v)) := by
    rw [A.wickCenterCharges_total root σ hc chartCellFermi w α u]
    exact hu.2
  apply congrArg (B * ·)
  apply coefficientRgReferenceRoutedVertexProduct_eq_symbols d π K hκ hρ hs hK pin b ℓ mask
  intro v
  have hv := A.wickWord_carrier_of_imageRoute root σ hc chartCellFermi w α u a k h
    hcharge htotal ht hu.1 v
  let e := finCongr (hd v).symm
  change JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j)
    (b ∘ (A.words v).get ∘ e) (ℓ ∘ (A.words v).get ∘ e)
  exact ⟨fun i => hv.1 (e i), by
    change InfraredReciprocalMomentum
      (∑ i, infraredPhysicalMomenta chartCellFermi (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) (e i))
    rw [e.sum_comp]
    exact hv.2⟩

/-- A masked connected matching with exact child support uses the
unshifted route in the folded cell. The full reciprocal carrier is
allowed for the retained momentum, and nonzero reciprocal total
momentum gives zero (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorWickSymbolImageSum_eq_of_exactSupport
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, 1 + z k ≠ 0)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi)
    (hK : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E j))
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) α u) :
    let a := A.wickCenterCharges σ chartCellFermi w α u
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let π := A.routedSlotsEquiv d hd
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let slot (v : Fin r) (i : Fin (d v + 2)) := π ⟨v, i⟩
    let B (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
        ∏ v, if mask v (b ∘ slot v) then
          (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0
    ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      (∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift, B (G.imageRoute a k h)) =
        if (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0 then B (G.routeMomenta a k) else 0 := by
  intro a G π b slot B k
  by_cases hm : ∀ v, mask v (b ∘ slot v)
  · have hword (v : Fin r) : 1 ≤ (A.words v).length := by rw [hd]; omega
    have hvertex (v : Fin r) (ℓ : Fin (q + q + n) → ℝ × ℝ)
        (h : (A.words v).length = ((A.words v).length - 1) + 1) :
        (K v).symbol ((A.words v).length - 1)
          (b ∘ (A.words v).get ∘ Fin.cast h.symm) (ℓ ∘ (A.words v).get ∘ Fin.cast h.symm) =
        (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) :=
      referenceWickSymbol_cast_degree (K v) (hd v) h (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get)
    have hsum := printedFixedRatioFoldedTaylor_sum_imageRoute_of_exactSupport D E z hz hj hguard
      A root σ hc w α u K hword hK hu k
    let hlen (v : Fin r) : (A.words v).length = ((A.words v).length - 1) + 1 := by
      have := hword v
      omega
    let S (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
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
          if (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0 then
            S (G.routeMomenta a k) else 0 := by
      exact hsum
    simpa only [hS] using hSsum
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

end TiltedIsing.Impl.Reference.GMT17Printed
