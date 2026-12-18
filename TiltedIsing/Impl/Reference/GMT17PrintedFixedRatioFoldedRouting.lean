-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorMatchingLine
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickImageSum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterCharge
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import TiltedIsing.Impl.Reference.GMT17NativeChartScaleIndependence
import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport
import Mathlib.Tactic

/-! # Ordinary momentum routing for the folded Taylor line -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG

/-- The folded Taylor spectrum stays in the receiving plateau at every
positive shell. The bound is independent of the physical chart and
the prescribed ratio (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioFoldedCausalTaylorMultiplier_support
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, 1 + z k ≠ 0)
    (w : Fin 2) (q : ℝ × ℝ)
    (hne : printedFixedRatioFoldedCausalTaylorMultiplier D z j w q ≠ 0) :
    momentumNorm q ≤ chartCellSamplingRadius E j := by
  let p := -chartCellMomentum q
  dsimp only [printedFixedRatioFoldedCausalTaylorMultiplier] at hne
  have h := printedFixedRatioTaylorCausalLine D z hz j hguard w (-chartCellMomentum q)
  dsimp only at h
  rw [h] at hne
  have hs : GMT17NativeShell.shell j p ≠ 0 := by
    intro h
    apply hne
    simp [taylorLine, dressed, h, p]
  rw [GMT17Native.chartCellSamplingRadius_eq_native E hj]
  calc
    momentumNorm q = Real.sqrt 2 * momentumNorm p := chartCellMomentum_norm q
    _ ≤ Real.sqrt 2 * ((2 * Real.pi / 3) * radius j) :=
      mul_le_mul_of_nonneg_left (shell_annulus hs).2.le (Real.sqrt_nonneg _)
    _ = _ := by unfold radius; ring

private theorem foldedSamplingRadius_four_lt (E : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) :
    4 * chartCellSamplingRadius E j < 2 * Real.pi := by
  rw [GMT17Native.chartCellSamplingRadius_eq_native E hj]
  have hpow : (2 : ℝ) ≤ 2 ^ j := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num
  have h := mul_lt_mul_of_pos_right hsqrt Real.pi_pos
  have hp := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * Real.pi by positivity)
  rw [mul_comm (4 : ℝ), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith only [h, hp]

private theorem foldedAngularMomentum_norm (p : ReferenceSamplingPlane) :
    momentumNorm (referenceWickAngularMomentum p) = (2 * Real.pi) * ‖p‖ := by
  calc
    _ = ‖(2 * Real.pi) • (-p)‖ := referencePairCoordinates_norm _
    _ = _ := by rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]

/-- The reciprocal image sum of an ordered folded Taylor contraction
collapses to the ordinary route. The input symbols can have arbitrary
degree. Their exact support is the receiving induction hypothesis,
so the proof imposes no small-valence bound on an inherited vertex.
The retained argument is tested on the full cell carrier
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioFoldedTaylor_sum_imageRoute_of_exactSupport
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, 1 + z k ≠ 0)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (K : Fin r → JetKernel chartCellFermi) (hword : ∀ v, 1 ≤ (A.words v).length)
    (hK : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E j))
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) α u) :
    let a := A.wickCenterCharges σ chartCellFermi w α u
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let d (v : Fin r) := (A.words v).length - 1
    let h (v : Fin r) : (A.words v).length = d v + 1 := by
      dsimp [d]
      have := hword v
      omega
    let B (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
        ∏ v, (K v).symbol (d v) (b ∘ (A.words v).get ∘ Fin.cast (h v).symm)
          (ℓ ∘ (A.words v).get ∘ Fin.cast (h v).symm)
    ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      (∑ s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
        B (G.imageRoute a k s)) =
        if (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0 then
          B (G.routeMomenta a k) else 0 := by
  intro a G b d h B k
  let R := chartCellSamplingRadius E j
  have hline (p : Fin q → ReferenceSamplingPlane) (hp : B p ≠ 0) (e : Fin q) :
      momentumNorm (referenceWickAngularMomentum (p e)) ≤ R := by
    apply printedFixedRatioFoldedCausalTaylorMultiplier_support D E z hz hj hguard
    intro hzero
    exact hp (by
      dsimp only [B, Function.comp_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ e) hzero, zero_mul])
  have hcharge (v : Fin r) :
      referenceWickAngularMomentum (a v) =
        jetWordMomentum chartCellFermi (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
          ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0 := by
    simp [a, GaussianOccurrenceFamily.wickCenterCharges, b]
  have htotal := A.wickCenterCharges_total root σ hc chartCellFermi w α u
  have hrecip : InfraredReciprocalMomentum (referenceWickAngularMomentum (∑ v, a v)) := by
    change InfraredReciprocalMomentum
      (referenceWickAngularMomentum (∑ v, A.wickCenterCharges σ chartCellFermi w α u v))
    rw [htotal]
    exact hu.2
  have hbranch (s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift)
      (hB : B (G.imageRoute a k s) ≠ 0) :
      (∑ v, a v = 0) ∧ G.imageRoute a k s = G.routeMomenta a k := by
    apply A.imageRoute_eq_of_nonzero_exactSymbols root σ hc chartCellFermi w α u a K hword hK
      k s hcharge hrecip (hline _ hB) hu.1
    intro v e he hv
    have hd : e = d v := by have := h v; omega
    subst e
    apply hB
    dsimp only [B]
    rw [Finset.prod_eq_zero (Finset.mem_univ v) hv, mul_zero]
  by_cases hzero : (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0
  · rw [ite_eq_left hzero]
    have hR : R < 2 * Real.pi := by
      have h := foldedSamplingRadius_four_lt E hj
      change 4 * R < 2 * Real.pi at h
      linarith [Real.pi_pos]
    have hsmall (hp : B (G.routeMomenta a k) ≠ 0) (v : {v : Fin r // v ≠ G.root}) :
        ‖G.routeMomenta a k (G.parentLine v)‖ < 1 := by
      have hb := hline _ hp (G.parentLine v)
      rw [foldedAngularMomentum_norm] at hb
      by_contra! hge
      have hm := mul_le_mul_of_nonneg_left hge (show 0 ≤ 2 * Real.pi by positivity)
      rw [mul_one] at hm
      exact (not_lt_of_ge hm) (hb.trans_lt hR)
    convert G.sum_imageRoute_eq_of_exactSupport a k B (fun s hs => (hbranch s hs).2) hsmall
      using 1
    congr!
  · rw [ite_eq_right hzero]
    apply Finset.sum_eq_zero
    intro s _
    by_contra hs
    apply hzero
    have ha : ∑ v, A.wickCenterCharges σ chartCellFermi w α u v = 0 := (hbranch s hs).1
    rw [← htotal, ha]
    simp [referenceWickAngularMomentum]

end TiltedIsing.Impl.Reference.GMT17Printed
