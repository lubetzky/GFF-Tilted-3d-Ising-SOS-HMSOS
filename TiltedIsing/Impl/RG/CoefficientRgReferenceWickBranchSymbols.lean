-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchFactors
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import Mathlib.Tactic

/-! # Complete incoming symbols for one routed reference Wick term -/

public section

open Classical
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG

/-- The word-slot equivalence with the positive even child degrees
displayed in the format required by the ordered symbol. -/
@[expose] noncomputable def GaussianOccurrenceFamily.routedSlotsEquiv
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2) :
    (Σ v : Fin r, Fin (d v + 2)) ≃ Fin N :=
  (Equiv.sigmaCongrRight fun v => finCongr (hd v).symm).trans A.wordSlotsEquiv

/-- On a fixed image of the actual reference Wick term, the pinned
internal positions and derivative labels sum to the complete ordered
incoming symbols. The physical all-leg carrier follows from the
external word and the actual shell supports. The color masks remain
on the original ordered words (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceWickBranch_eq_symbols
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (pin : (v : Fin r) → Fin (d v + 2))
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u) :
    let a := A.wickCenterCharges σ D.shell.p w α u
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
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let f (i : (v : Fin r) → X v) e :=
      (coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
        (referenceLatticeOrientedFlavor D (w e)) (m i (black e)) (m i (white e)) hz).propagator.spectrum
        (D'.cutoffConvention hdet)
    ∀ (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
      (h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift),
      let p := G.imageRoute a k h
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∑' i : (v : Fin r) → X v, W i *
        ((jetSymbolPhase α u (x i ∘ retain) * jetWordMultiplier α (m i ∘ retain) u) *
          ∏ e, Complex.exp (referenceLatticeFourierPairing (p e)
            ![(x i (black e) - x i (white e)).1, (x i (black e) - x i (white e)).2]) * f i e (p e))) =
      (∏ e, criticalComplexShells D z true j (w e) (t e)) *
        ∏ v, if mask v (b ∘ slot v) then
          (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0 := by
  intro a G π b slot black white retain X x m W D' hdet f k h p t ℓ
  let B := ∏ e, criticalComplexShells D z true j (w e) (t e)
  trans (∑' i : (v : Fin r) → X v,
    (W i * (jetSymbolPhase b ℓ (x i) * jetWordMultiplier b (m i) ℓ)) * B)
  · apply tsum_congr
    intro i
    simpa only [mul_assoc] using congrArg (W i * ·)
      (coefficientRgReferenceWickBranchFactors D z j hz σ w α u p (m i) (x i))
  rw [tsum_mul_right]
  change _ * B = B * _
  rw [mul_comm _ B]
  by_cases hB : B = 0
  · simp [hB]
  have ht (e : Fin q) : momentumNorm (t e) ≤ jetEnlargedSamplingRadius D j := by
    have hn : criticalComplexShells D z true j (w e) (t e) ≠ 0 := by
      intro he
      exact hB (Finset.prod_eq_zero (Finset.mem_univ e) he)
    have ha : t e ∈ adaptedInfraredMomentumAnnulus D j :=
      jetWickAdaptedRunningMultiplier_support D j (w e) _ _ _ true hn
    let c : ℂ := ⟨(t e).1, (t e).2⟩
    have hc' : c ∈ jetAdaptedLowRegion D j := ha.2
    have hr := jetAdaptedLowRegion_subset_enlargedBall D j hc'
    rw [Metric.mem_closedBall, dist_zero_right] at hr
    exact (jetComplexCoordinates_norm (t e)).symm ▸ hr
  have hcharge (v : Fin r) :
      referenceWickAngularMomentum (a v) =
        jetWordMomentum D.shell.p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
          ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0 := by
    simp [a, GaussianOccurrenceFamily.wickCenterCharges, b]
  have htotal : InfraredReciprocalMomentum (referenceWickAngularMomentum (∑ v, a v)) := by
    rw [A.wickCenterCharges_total root σ hc D.shell.p w α u]
    exact hu.2
  apply congrArg (B * ·)
  apply coefficientRgReferenceRoutedVertexProduct_eq_symbols d π K hκ hρ hs hK pin b ℓ mask
  intro v
  have hv := A.wickWord_carrier_of_imageRoute root σ hc D.shell.p w α u a k h
    hcharge htotal ht hu.1 v
  let e := finCongr (hd v).symm
  change JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j)
    (b ∘ (A.words v).get ∘ e) (ℓ ∘ (A.words v).get ∘ e)
  exact ⟨fun i => hv.1 (e i), by
    change InfraredReciprocalMomentum
      (∑ i, infraredPhysicalMomenta D.shell.p (b ∘ (A.words v).get) (ℓ ∘ (A.words v).get) (e i))
    rw [e.sum_comp]
    exact hv.2⟩

end TiltedIsing.Impl.RG
