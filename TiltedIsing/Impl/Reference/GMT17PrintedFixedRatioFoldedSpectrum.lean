-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRouting
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickFiniteSpectra
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRouting
import TiltedIsing.Impl.RG.CriticalFlowReferenceSamplingPairing
import Mathlib.Tactic

/-! # Routed Fourier rows of the actual folded Taylor pairing -/

public section

open Classical MeasureTheory
open scoped BigOperators ContDiff FourierTransform SchwartzMap

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG

private theorem foldedTaylor_guard {z : ℕ → ℝ} {j : ℕ}
    (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96) :
    ∀ k ≤ j, 1 + z k ≠ 0 := by
  intro k hk h
  linarith [(abs_le.mp (hguard k hk)).1]

private theorem foldedCausalTaylor_contDiff (D : AdaptedInfraredCutoffData)
    (E : InfraredShellData) (z : ℕ → ℝ) (hz : z 0 = 0)
    {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96) (w : Fin 2) :
    ContDiff ℝ ∞ (printedFixedRatioFoldedCausalTaylorMultiplier D z j w) := by
  have hsmall : ‖(z j : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hguard j le_rfl).trans (by norm_num)
  have he : printedFixedRatioFoldedCausalTaylorMultiplier D z j w =
      fun q => chartCellMultiplier j (z j) w q + printedFoldedLineDefect j (z j) w q := by
    funext q
    have h := printedFixedRatioTaylorCausalLine D z hz j (foldedTaylor_guard hguard)
      w (-chartCellMomentum q)
    dsimp only at h
    dsimp only [printedFixedRatioFoldedCausalTaylorMultiplier]
    rw [h]
    exact (printedFoldedLineDefect_add j hj (z j) w q).symm
  have hden : 1 + (z j : ℂ) ≠ 0 := one_add_ne_zero_of_small hsmall
  have hn : chartCellMultiplier j (z j) w =
      fun q => chartOldUnitMultiplier j (z j) w q * (1 + (z j : ℂ)) := by
    funext q
    unfold chartOldUnitMultiplier
    rw [mul_assoc, inv_mul_cancel₀ hden, mul_one]
  obtain ⟨B, C, _, _, HD⟩ := printedFoldedLineDefect_rescaled_jets E
  have hr := Complex.ofReal_ne_zero.mpr (innerDefect_radius_pos j).ne'
  have hd : printedFoldedLineDefect j (z j) w =
      fun q => (radius j : ℂ) ^ 2 * (((radius j : ℂ) ^ 2)⁻¹ *
        printedFoldedLineDefect j (z j) w q) := by
    funext q
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr), one_mul]
  rw [he]
  exact (hn.symm ▸ (chartOldUnitMultiplier_contDiff j (hsmall.trans_lt (by norm_num)) w).mul
    contDiff_const).add (hd.symm ▸ contDiff_const.mul (HD j hj (z j) hsmall w).1)

/-- Both derivative occurrences are included in the folded Taylor
spectrum. The cycles-per-unit variable uses the Fourier sign of the
routed loop integral. -/
@[expose] noncomputable def foldedTaylorLineSpectrum
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ) (w : Fin 2)
    (a b : JetMultiIndex) (p : ReferenceSamplingPlane) : ℂ :=
  let q := referenceWickAngularMomentum p
  (jetLegMultiplier (jetBlackLabel w) a q * jetLegMultiplier (jetWhiteLabel w) b q) *
    printedFixedRatioFoldedCausalTaylorMultiplier D z j w q

private theorem foldedTaylorLineSpectrum_norm_lt_one
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    (w : Fin 2) (a b : JetMultiIndex) (p : ReferenceSamplingPlane)
    (hp : foldedTaylorLineSpectrum D z j w a b p ≠ 0) : ‖p‖ < 1 := by
  have h := printedFixedRatioFoldedCausalTaylorMultiplier_support D E z hz hj
    (foldedTaylor_guard hguard) w (referenceWickAngularMomentum p) (right_ne_zero_of_mul hp)
  have hR := foldedSamplingRadius_four_lt E hj
  have hR' : chartCellSamplingRadius E j < 2 * Real.pi := by linarith [Real.pi_pos]
  rw [foldedAngularMomentum_norm] at h
  by_contra! hge
  have hm := mul_le_mul_of_nonneg_left hge (show 0 ≤ 2 * Real.pi by positivity)
  rw [mul_one] at hm
  exact (not_lt_of_ge hm) (h.trans_lt hR')

/-- Schwartz representative of the full derivative-labelled spectrum
on each actual positive folded Taylor shell. -/
@[expose] noncomputable def foldedTaylorSchwartzLine
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    (w : Fin 2) (a b : JetMultiIndex) : 𝓢(ReferenceSamplingPlane, ℂ) :=
  let f := foldedTaylorLineSpectrum D z j w a b
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (foldedTaylorLineSpectrum_norm_lt_one D E z hz hj hguard w a b p hp).le
  have hq : ContDiff ℝ ∞ referenceWickAngularMomentum := by
    unfold referenceWickAngularMomentum
    exact referencePairCoordinates.contDiff.comp (contDiff_id.neg.const_smul _)
  have hJet (v : Fin 4) (m : JetMultiIndex) :
      ContDiff ℝ ∞ (fun p => jetLegMultiplier v m (referenceWickAngularMomentum p)) := by
    exact (jetLegMultiplier_contDiff v m).comp hq
  have hsm : ContDiff ℝ ∞ (printedFixedRatioFoldedCausalTaylorMultiplier D z j w) := by
    exact foldedCausalTaylor_contDiff D E z hz hj hguard w
  hc.toSchwartzMap (((hJet _ _).mul (hJet _ _)).mul (hsm.comp hq))

/-- The Schwartz Fourier row is exactly the lattice row used by the
folded Taylor schedule, including both derivative labels and the
normalizing density. -/
theorem printedFixedRatioFoldedLine_value_eq_fourier
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (w z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    (v : Fin 2) (a b : JetMultiIndex) (x y : Position) :
    (printedFixedRatioFoldedLine E w z j 1).value ((jetBlackLabel v, a), x) ((jetWhiteLabel v, b), y) =
      𝓕 (foldedTaylorSchwartzLine D E z hz hj hguard v a b)
        (referenceLatticePoint ![(x - y).1, (x - y).2]) := by
  rw [printedFixedRatioFoldedLine_eq_causalTaylorPair D E w z hz hj hguard]
  have he (k : Fin 2) : (jetBlackLabel k).val % 2 = 0 ∧ (jetWhiteLabel k).val % 2 = 1 ∧
      infraredLabelFlavor (jetBlackLabel k) = k ∧ infraredLabelFlavor (jetWhiteLabel k) = k := by
    fin_cases k <;> decide
  simp only [printedFoldedPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing,
    (he v).1, (he v).2.1, (he v).2.2.1, (he v).2.2.2, and_self, ↓reduceIte]
  rw [jetShellMultiplierJets_eq_reference_fourierInv, Real.fourierInv_eq_fourier_comp_neg,
    SchwartzMap.fourier_coe]
  rfl

private theorem foldedTaylorSchwartzLine_zero_outside
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    (w : Fin 2) (l m : JetMultiIndex) (x : Fin 2 → ℝ) (hx : ∃ i, 1 ≤ |x i|) :
    foldedTaylorSchwartzLine D E z hz hj hguard w l m (WithLp.toLp 2 x) = 0 := by
  obtain ⟨i, hi⟩ := hx
  by_contra hne
  have ht := foldedTaylorLineSpectrum_norm_lt_one D E z hz hj hguard w l m
    (WithLp.toLp 2 x) hne
  have hi' : 1 ≤ ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ :=
    hi.trans (PiLp.norm_apply_le (WithLp.toLp 2 x) i)
  exact (not_lt_of_ge hi') ht

/-- For fixed ordered jets and internal offsets, sum the actual cell
positions of a connected matching using its independent loop momenta.
Each tree line keeps the reciprocal periodization until the child
symbols have been evaluated. -/
theorem foldedTaylor_centerSum_eq_routedLoopProduct
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (w z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (flavor : Fin q → Fin 2)
    (l m : Fin q → JetMultiIndex) (b c : Fin q → Fin 2 → ℤ) :
    let g := printedFixedRatioFoldedLine E w z j 1
    let F e := foldedTaylorSchwartzLine D E z hz hj hguard (flavor e) (l e) (m e)
    (∑' x : {x : V → (Fin 2 → ℤ) // x G.root = 0},
      Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (x.val v)) *
        ∏ e, g.value
          ((jetBlackLabel (flavor e), l e), (x.val (G.source e) 0 + b e 0, x.val (G.source e) 1 + b e 1))
          ((jetWhiteLabel (flavor e), m e), (x.val (G.target e) 0 + c e 0, x.val (G.target e) 1 + c e 1))) =
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        G.routedLoopProduct a (fun e => b e - c e) (fun e => F e) k := by
  intro g F
  have hs (e : Fin q) (x : Fin 2 → ℝ) (hx : ∃ i, 1 ≤ |x i|) :
      F e (WithLp.toLp 2 x) = 0 :=
    foldedTaylorSchwartzLine_zero_outside D E z hz hj hguard (flavor e) (l e) (m e) x hx
  rw [show (∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      G.routedLoopProduct a (fun e => b e - c e) (fun e => F e) k) = _ from
    (G.centerSum_eq_SchwartzLoopIntegral a (fun e => b e - c e) F hs).symm]
  apply tsum_congr
  intro x
  apply congrArg (Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (x.val v)) * ·)
  apply Finset.prod_congr rfl
  intro e _
  rw [printedFixedRatioFoldedLine_value_eq_fourier D E w z hz hj hguard]
  congr 2
  funext i
  fin_cases i <;> simp <;> abel

/-- Sum the weighted internal offsets and derivative labels on the actual
folded line inside the routed integral. The weights can include each
child's pinned coefficient and all retained jet factors. -/
theorem foldedTaylor_tsum_centerProducts_eq_integral_imageSum
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (w z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {V I : Type*} [Fintype V] [Countable I] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (flavor : Fin q → Fin 2)
    (l m : I → Fin q → JetMultiIndex) (b c : I → Fin q → Fin 2 → ℤ)
    (W : I → ℂ) (hW : Summable (fun i => ‖W i‖)) :
    let g := printedFixedRatioFoldedLine E w z j 1
    let F i e := foldedTaylorSchwartzLine D E z hz hj hguard (flavor e) (l i e) (m i e)
    (∑' i, W i * ∑' x : {x : V → (Fin 2 → ℤ) // x G.root = 0},
      Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (x.val v)) *
        ∏ e, g.value
          ((jetBlackLabel (flavor e), l i e), (x.val (G.source e) 0 + b i e 0, x.val (G.source e) 1 + b i e 1))
          ((jetWhiteLabel (flavor e), m i e), (x.val (G.target e) 0 + c i e 0, x.val (G.target e) 1 + c i e 1))) =
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        ∑ s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift,
          ∑' i, W i * ∏ e,
            let p := G.imageRoute a k s e
            Complex.exp (referenceLatticeFourierPairing p (b i e - c i e)) * F i e p := by
  intro g F
  let J := (Fin q → JetMultiIndex) × (Fin q → JetMultiIndex)
  let f (p : J) (e : Fin q) :=
    foldedTaylorSchwartzLine D E z hz hj hguard (flavor e) (p.1 e) (p.2 e)
  let L := {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
  let δ (i : I) (e : Fin q) := b i e - c i e
  calc
    _ = ∑' i, ∫ k : L, W i * G.routedLoopProduct a (δ i) (fun e => F i e) k := by
      apply tsum_congr
      intro i
      rw [foldedTaylor_centerSum_eq_routedLoopProduct D E w z hz hj hguard, integral_const_mul]
    _ = ∫ k : L, ∑' i, W i * G.routedLoopProduct a (δ i) (fun e => F i e) k :=
      G.tsum_routedLoopProduct_eq_integral_tsum a δ f
        (fun j e => foldedTaylorSchwartzLine_zero_outside D E z hz hj hguard (flavor e) (j.1 e) (j.2 e))
        (fun i => (l i, m i)) W hW
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with k
      exact G.tsum_routedLoopProduct_eq_imageSum a δ
        (fun j e p => f j e p) (fun i => (l i, m i)) W hW k

end TiltedIsing.Impl.Reference.GMT17Printed
