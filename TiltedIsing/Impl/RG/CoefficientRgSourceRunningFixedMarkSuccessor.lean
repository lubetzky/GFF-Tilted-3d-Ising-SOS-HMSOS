-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSuccessor
import Mathlib.Tactic

/-! # The actual sourced successor from fixed-tuple Wick majorants -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal ENNReal

private def sourceRGFixedMarkOutgoingArityOrderEquiv :
    (Σ u : ℕ × ℕ, JetKernelOneStepColorDatum (u.1 + 2)) ≃
      (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ) where
  toFun u := ⟨u.1.1, u.2, u.1.2⟩
  invFun u := ⟨(u.1, u.2.2), u.2.1⟩
  left_inv := by rintro ⟨⟨r, m⟩, d⟩; rfl
  right_inv := by rintro ⟨r, d, m⟩; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sourceRGSourceFieldDifference_series_and_readout_atWord
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hζ : H.normalization j ≠ 0)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R) :
    let s := infraredScale D.shell j
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let input (t : CoefficientRgFiniteSource E) :=
      sourceRGRawAdd (sourceRGSourceFreeInput D g H V j).value (δ t)
    (∀ n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t => δ t n α x) p 0 R) →
    ∀ n (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      let labels {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (i : Fin d.external) : JetLeg :=
        if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
      let sitesAt {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (i : Fin d.external) : ℤ × ℤ :=
        if h : d.external = n then x (Fin.cast h i) else 0
      let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) :=
        sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) d input
          (labels d) (sitesAt d) ρ s (H.normalization j) R m
      (∀ {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (e : Fin m → E),
        Summable fun u : SourceRGOutgoingWickIndex d => ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) d (fun _ => input t)
            (labels d) (sitesAt d) u) e‖) →
      (Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => mass u.1.datum u.2) →
      (Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ => mass u.2.1 u.2.2) →
      let next (t : CoefficientRgFiniteSource E) :=
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
          (F := E) (j + 1) t n α x
      let self (u : JetKernelOneStepCanonicalSelfIndex) (t : CoefficientRgFiniteSource E) :=
        sourceRGRawColorContraction (sourceRGPairing D g j) 1 u.datum (fun _ => input t) n α x
      let branch (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (t : CoefficientRgFiniteSource E) :=
        ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction (sourceRGPairing D g j) (r + 2) d
          (fun _ => input t) n α x
      (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) next p 0 R) ∧
      ∀ {m : ℕ} (hm : m ≠ 0) (e : Fin m → E),
        coefficientRgSourceTaylorReadout next e =
          (H.normalization j)⁻¹ ^ (n / 2) *
            (coefficientRgSourceTaylorReadout (fun t => δ t n α x) e +
              (∑' u, coefficientRgSourceTaylorReadout (self u) e) +
              ∑' r, ∑' d, coefficientRgSourceTaylorReadout (branch r d) e) := by
  classical
  intro s δ input hIn n α x labels sitesAt mass hWordRows hSM hBM next self branch
  let ζ := H.normalization j
  have hWord {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (he : d.external = n) :
      labels d = α ∘ Fin.cast he ∧ sitesAt d = x ∘ Fin.cast he := by
    constructor <;> funext i <;> simp only [labels, sitesAt, dif_pos he, Function.comp_apply]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hR' : 0 < (R : ℝ) := hR
  let C := ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ (n / 2)‖ * (s ^ jetWordOrder α / (n.factorial : ℝ))
  have hC : 0 < C := by
    have hN : 0 < ‖ζ⁻¹ ^ (n / 2)‖ := norm_pos_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ))
    dsimp only [C]
    positivity
  have hInAnalytic (n a y) : AnalyticOnNhd ℂ (fun t => δ t n a y) (Metric.ball 0 (R : ℝ)) := by
    obtain ⟨p, hp⟩ := hIn n a y
    intro t ht
    apply hp.analyticAt_of_mem
    rwa [Metric.mem_eball, ← ENNReal.ofReal_coe_nnreal, edist_lt_ofReal]
  have hSeries {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (hd : Summable (mass d)) :
      ∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
        HasFPowerSeriesOnBall (fun t => ((r + 1).factorial : ℂ)⁻¹ *
          sourceRGRawColorContraction (sourceRGPairing D g j) (r + 1) d
            (fun _ => input t) n α x) p 0 R ∧
        ∀ m, C * (‖p m‖ * (R : ℝ) ^ m) ≤ mass d m := by
    apply sourceRGRawColorContraction_hasPowerSeries_atWord_of_wickBasisMass
      (sourceRGPairing D g j) d input n α x hρ hs hζ hR (labels d) (sitesAt d) (hWord d)
    · intro i
      exact sourceRGOutgoingWickTerm_analyticOnNhd_of_running D g H V w j d
        (labels d) (sitesAt d) i hInAnalytic
    · exact fun _ e => hWordRows d e
    · exact hd
  choose pS hpS hboundS using fun u : JetKernelOneStepCanonicalSelfIndex =>
    hSeries u.datum (hSM.prod_factor u)
  have hSelf (u : JetKernelOneStepCanonicalSelfIndex) :
      HasFPowerSeriesOnBall (fun t => sourceRGRawColorContraction (sourceRGPairing D g j) 1 u.datum
        (fun _ => input t) n α x) (pS u) 0 R := by
    simpa only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul] using hpS u
  have hSelfSum : Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ =>
      ‖pS u.1 u.2‖ * (R : ℝ) ^ u.2 := by
    apply (hSM.mul_left C⁻¹).of_nonneg_of_le (fun _ => by positivity)
    intro u
    have h := mul_le_mul_of_nonneg_left (hboundS u.1 u.2) (inv_nonneg.mpr hC.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] using h
  have hBM' (r : ℕ) : Summable fun u : JetKernelOneStepColorDatum (r + 2) × ℕ => mass u.1 u.2 :=
    hBM.sigma_factor r
  choose pB hpB hboundB using fun (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) =>
    hSeries (r := r + 1) d ((hBM' r).prod_factor d)
  let gB (u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ) :=
    ‖pB u.1 u.2.1 u.2.2‖ * (R : ℝ) ^ u.2.2
  have hgB : Summable gB := by
    apply (hBM.mul_left C⁻¹).of_nonneg_of_le (fun _ => by dsimp only [gB]; positivity)
    rintro ⟨r, d, m⟩
    have h := mul_le_mul_of_nonneg_left (hboundB r d m) (inv_nonneg.mpr hC.le)
    simpa only [gB, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] using h
  let pBranch (r : ℕ) := firstSourceSumPowerSeries (pB r)
  have hBranch (r : ℕ) : HasFPowerSeriesOnBall (fun t =>
      ∑' d : JetKernelOneStepColorDatum (r + 2), ((r + 2).factorial : ℂ)⁻¹ *
        sourceRGRawColorContraction (sourceRGPairing D g j) (r + 2) d
          (fun _ => input t) n α x) (pBranch r) 0 R :=
    firstSource_hasFPowerSeriesOnBall_tsum _ (pB r) 0 R hR (hpB r) (hgB.sigma_factor r)
  have hArityOrder : Summable fun u : ℕ × ℕ => ∑' d : JetKernelOneStepColorDatum (u.1 + 2),
      ‖pB u.1 d u.2‖ * (R : ℝ) ^ u.2 := by
    have h := sourceRGFixedMarkOutgoingArityOrderEquiv.summable_iff.mpr hgB
    exact ((summable_sigma_of_nonneg (fun u => by
      change 0 ≤ ‖pB u.1.1 u.2 u.1.2‖ * (R : ℝ) ^ u.1.2
      positivity)).mp h).2
  have hBranchSum : Summable fun u : ℕ × ℕ => ‖pBranch u.1 u.2‖ * (R : ℝ) ^ u.2 := by
    apply hArityOrder.of_nonneg_of_le (fun _ => by positivity)
    rintro ⟨r, m⟩
    have h := ((hgB.sigma_factor r).prod_symm.prod_factor m).mul_right ((R : ℝ) ^ m)⁻¹
    have hN : Summable fun d => ‖pB r d m‖ := by
      simpa only [gB, Prod.swap, mul_assoc, mul_inv_cancel₀ (pow_pos hR' m).ne', mul_one] using h
    simp only [pBranch, firstSourceSumPowerSeries, tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hN) (pow_nonneg hR'.le _)
  obtain ⟨p, hp⟩ := hIn n α x
  refine ⟨⟨_, sourceRGSourceFieldDifference_hasPowerSeries_succ_of_contractedRows
    D g H V (coefficientRgFirstStepSourceField w D.shell.p) j n α x R hR
    p pS pBranch hp hSelf hBranch hSelfSum hBranchSum⟩, ?_⟩
  intro m hm e
  have h := sourceRGSourceFieldDifference_taylorReadout_succ_of_contractedRows
    D g H V (coefficientRgFirstStepSourceField w D.shell.p) j n α x R hR
    p pS pBranch hp hSelf hBranch hSelfSum hBranchSum hm e
  refine h.trans (congrArg (ζ⁻¹ ^ (n / 2) * ·) (congrArg
    (coefficientRgSourceTaylorReadout (fun t => δ t n α x) e +
      (∑' u, coefficientRgSourceTaylorReadout (self u) e) + ·) ?_))
  exact tsum_congr fun r => coefficientRgSourceTaylorReadout_tsum_of_powerSeries hR
    (branch r) (pB r) (hpB r) (hgB.sigma_factor r) e

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-tuple Wick sums give a power series for each coordinate
at the next sampled shell and identify its positive-order signed
coefficients. The radius is inherited from the input on this support. -/
theorem sourceRGSourceFieldDifference_series_and_readout_succ_of_fixedMarkMajorants
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hζ : H.normalization j ≠ 0)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R) :
    let s := infraredScale D.shell j
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let input (t : CoefficientRgFiniteSource E) :=
      sourceRGRawAdd (sourceRGSourceFreeInput D g H V j).value (δ t)
    SourceRGOrdinaryWickWordBudget (sourceRGPairing D g j) input ρ s (H.normalization j) R →
    (∀ {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (_hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (π : Equiv.Perm (Fin d.external)),
      Summable fun u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin d.external → JetLeg × (ℤ × ℤ)) =>
        let α := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm
            (sourceRGPairing D g j) d (fun _ => input t) α x (π, u.1, h)) e‖) →
    let fixedMass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) :=
      (∑ e : Fin m → E, sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e) * (R : ℝ) ^ m
    (Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => fixedMass u.1.datum (u.2 + 1)) →
    (Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ => fixedMass u.2.1 (u.2.2 + 1)) →
    (∀ n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t => δ t n α x) p 0 R) →
    ∀ n α x,
      let next (t : CoefficientRgFiniteSource E) :=
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
          (F := E) (j + 1) t n α x
      let self (u : JetKernelOneStepCanonicalSelfIndex) (t : CoefficientRgFiniteSource E) :=
        sourceRGRawColorContraction (sourceRGPairing D g j) 1 u.datum (fun _ => input t) n α x
      let branch (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (t : CoefficientRgFiniteSource E) :=
        ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction (sourceRGPairing D g j) (r + 2) d
          (fun _ => input t) n α x
      (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) next p 0 R) ∧
      ∀ {m : ℕ} (hm : m ≠ 0) (e : Fin m → E),
        coefficientRgSourceTaylorReadout next e =
          (H.normalization j)⁻¹ ^ (n / 2) *
            (coefficientRgSourceTaylorReadout (fun t => δ t n α x) e +
              (∑' u, coefficientRgSourceTaylorReadout (self u) e) +
              ∑' r, ∑' d, coefficientRgSourceTaylorReadout (branch r d) e) := by
  classical
  intro s δ input hOrdinary hRows fixedMass hS hB hIn n α x
  let ζ := H.normalization j
  let labels {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : JetLeg :=
    if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
  let sitesAt {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : ℤ × ℤ :=
    if h : d.external = n then x (Fin.cast h i) else 0

  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hR' : 0 < (R : ℝ) := hR
  let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) :=
    sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) d input
      (labels d) (sitesAt d) ρ s ζ R m
  have hSlice {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (hm : m ≠ 0) :=
    sourceRGOutgoingWickBasisMass_le_of_fixedMarkMasses D g H V w j hκ hρ.le hR'.le
      (m := m) d (labels d) (sitesAt d) (fun e h π => hRows d hm e h π)
  have hBound {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) (hm : m ≠ 0) :
      mass d m ≤ (2 / s) * fixedMass d m := by
    refine (hSlice d hm).2.trans_eq ?_
    unfold fixedMass
    ring
  have hn {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) : 0 ≤ mass d m :=
    by
      unfold mass sourceRGOutgoingWickBasisMass
      positivity

  have hWordRows {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (e : Fin m → E) :
      Summable fun u : SourceRGOutgoingWickIndex d => ‖coefficientRgSourceTaylorReadout (fun t =>
        sourceRGOutgoingWickTerm (sourceRGPairing D g j) d (fun _ => input t)
          (labels d) (sitesAt d) u) e‖ := by
    by_cases hm : m = 0
    · subst m
      simpa only [coefficientRgSourceTaylorReadout_zero_order] using hOrdinary.1 d (labels d) (sitesAt d)
    let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let T := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨?_, Summable.of_finite⟩
    intro π
    apply (Equiv.prodComm T I).summable_iff.mp
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun t => (hSlice d hm).1 e t π, Summable.of_finite⟩
  obtain ⟨hS₀, hB₀⟩ := hOrdinary.2 n α x
  have hST : Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => mass u.1.datum (u.2 + 1) :=
    (hS.mul_left (2 / s)).of_nonneg_of_le
      (fun u => hn u.1.datum _) (fun u => hBound u.1.datum _ (by omega))
  have hSM : Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => mass u.1.datum u.2 :=
    sourceRG_summable_orderProd_of_zero_and_succ (fun (u : JetKernelOneStepCanonicalSelfIndex) m =>
      mass u.datum m) (fun u m => hn u.datum m) hS₀ hST
  let B := Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)
  let eb : B × ℕ ≃ Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ := Equiv.sigmaProdDistrib _ _
  have hBT₀ : Summable fun u : B × ℕ => (2 / s) * fixedMass u.1.2 (u.2 + 1) :=
    eb.summable_iff.mpr (hB.mul_left (2 / s))
  have hBT : Summable fun u : B × ℕ => mass u.1.2 (u.2 + 1) :=
    hBT₀.of_nonneg_of_le (fun u => hn u.1.2 _) (fun u => hBound u.1.2 _ (by omega))
  have hBM : Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ => mass u.2.1 u.2.2 :=
    eb.summable_iff.mp (sourceRG_summable_orderProd_of_zero_and_succ
      (fun (u : B) m => mass u.2 m) (fun u m => hn u.2 m) hB₀ hBT)

  exact sourceRGSourceFieldDifference_series_and_readout_atWord
    D g H V w j hρ hζ hR hIn n α x hWordRows hSM hBM

end TiltedIsing.Impl.RG

end
