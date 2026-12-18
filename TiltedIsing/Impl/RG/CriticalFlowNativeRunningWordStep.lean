-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningDatumReadout
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningWordRows
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import Mathlib.Tactic

/-! # Propagation of the native fixed-tuple word norm -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

private theorem nativeContractedWordMass_le
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hζ : T.prescription.normalization j ≠ 0)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :
    let s := infraredScale T.native.shell j
    let ζ := T.prescription.normalization j
    let G := sourceRGPairing T.native T.shells j
    let input := T.runningSourceInput j E
    (∀ a x, Summable fun u => ‖sourceRGOutgoingWickTerm G d (fun _ => input 0) a x u‖) →
    (∀ n a x, AnalyticOnNhd ℂ (fun t => input t n a x) (Metric.ball 0 (R : ℝ))) →
    (∀ {m : ℕ} (_hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (π : Equiv.Perm (Fin d.external)),
      Summable fun u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin d.external → JetLeg × (ℤ × ℤ)) =>
        let a := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t =>
            sourceRGOutgoingWickTerm G d (fun _ => input t) a x (π, u.1, h)) e‖) →
    (Summable fun m : ℕ =>
      (∑ e : Fin (m + 1) → E, T.runningSourceWickDatumMass j κ ρ d e) *
        (R : ℝ) ^ (m + 1)) →
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      let row (z : SourceRGFixedMarkWord) :=
        sourceRGFixedMarkWordWeight κ ρ (s / 2) (Subtype.val ∘ e) z *
          ‖ζ⁻¹ ^ (z.1.val / 2) * coefficientRgSourceTaylorReadout (fun t =>
            ((r + 1).factorial : ℂ)⁻¹ * sourceRGRawColorContraction G (r + 1) d
              (fun _ => input t) z.1.val (fun k => (z.2 k).1) (fun k => (z.2 k).2)) e‖
      Summable row ∧ ∑' z, row z ≤ T.runningSourceWickDatumMass j κ ρ d e := by
  classical
  intro s ζ G input hOrdinary hAnalytic hRows hMass m hm e row
  obtain ⟨hAnal, hSum, hBound⟩ := T.runningSourceContractedDatum_bound_of_wickMass j hκ hρ hζ hR d (fun z => hOrdinary _ _) hAnalytic hRows hMass hm e
  let n₀ : {n : ℕ // 2 ≤ n} := ⟨d.external, d.nonconstant⟩
  let C : ℝ := ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 1) *
    ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ / (d.external.factorial : ℝ)
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hOn :
      Summable (fun z => row ⟨n₀, z⟩) ∧ ∑' z, row ⟨n₀, z⟩ ≤
        T.runningSourceWickDatumMass j κ ρ d e := by
    let a (z : Fin d.external → JetLeg × (ℤ × ℤ)) := fun k => (z k).1
    let x (z : Fin d.external → JetLeg × (ℤ × ℤ)) := fun k => (z k).2
    let raw (z : Fin d.external → JetLeg × (ℤ × ℤ)) (t : CoefficientRgFiniteSource E) :=
      sourceRGRawColorContraction G (r + 1) d (fun _ => input t) d.external (a z) (x z)
    let bound z := s ^ jetWordOrder (a z) * sourceRGFixedMarkOutgoingWeight κ s (x z) (Subtype.val ∘ e) *
      ‖coefficientRgSourceTaylorReadout (raw z) e‖
    change Summable bound at hSum
    change C * (∑' z, bound z) ≤ _ at hBound
    have hle (z : Fin d.external → JetLeg × (ℤ × ℤ)) : row ⟨n₀, z⟩ ≤ C * bound z := by
      let c := ((r + 1).factorial : ℂ)⁻¹
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      have hc : coefficientRgSourceTaylorReadout (fun t => c * raw z t) e =
          c * coefficientRgSourceTaylorReadout (raw z) e := by
        unfold coefficientRgSourceTaylorReadout
        have h := iteratedFDeriv_const_smul_apply' (a := c) ((hAnal z).contDiffAt.of_le
          (show (m : WithTop ℕ∞) ≤ ⊤ from le_top))
        change iteratedFDeriv ℂ m (fun t => c * raw z t) 0 =
          c • iteratedFDeriv ℂ m (raw z) 0 at h
        rw [h]
        simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
        ring
      have hw : sourceRGFixedMarkOutgoingWeight κ (s / 2) (x z) (Subtype.val ∘ e) ≤
          sourceRGFixedMarkOutgoingWeight κ s (x z) (Subtype.val ∘ e) := by
        unfold sourceRGFixedMarkOutgoingWeight
        gcongr
        linarith
      have hj : (s / 2) ^ jetWordOrder (a z) ≤ s ^ jetWordOrder (a z) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h := mul_le_mul hj hw (Real.exp_nonneg _) (by positivity)
      change _ ≤ C * (s ^ jetWordOrder (a z) * _ * _)
      unfold row
      dsimp only [n₀, sourceRGFixedMarkWordWeight]
      change _ * ‖ζ⁻¹ ^ (d.external / 2) * coefficientRgSourceTaylorReadout (fun t => c * raw z t) e‖ ≤ _
      rw [hc, norm_mul, norm_mul]
      calc
        _ = C * (((s / 2) ^ jetWordOrder (a z) *
            sourceRGFixedMarkOutgoingWeight κ (s / 2) (x z) (Subtype.val ∘ e)) *
            ‖coefficientRgSourceTaylorReadout (raw z) e‖) := by unfold C c a x; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) hC
    have h := (hSum.mul_left C).of_nonneg_of_le (fun z =>
      mul_nonneg (sourceRGFixedMarkWordWeight_pos hρ (half_pos hs) (Subtype.val ∘ e) ⟨n₀, z⟩).le
        (norm_nonneg _)) hle
    exact ⟨h, (h.tsum_le_tsum hle (hSum.mul_left C)).trans (by simpa only [tsum_mul_left] using hBound)⟩
  have hzero (n : {n : ℕ // 2 ≤ n}) (hn : n ≠ n₀) (z : Fin n.val → JetLeg × (ℤ × ℤ)) :
      row ⟨n, z⟩ = 0 := by
    have hn' : n.val ≠ d.external := fun h => hn (Subtype.ext h)
    dsimp only [row]
    simp only [sourceRGRawColorContraction_eq_zero_of_ne_degree G d _ _ _ hn', mul_zero,
      coefficientRgSourceTaylorReadout, iteratedFDeriv_fun_zero, Pi.zero_apply,
      ContinuousMultilinearMap.zero_apply, norm_zero]
  have h := sum_fixedMarkWord_of_singleDegree row (fun z =>
      mul_nonneg (sourceRGFixedMarkWordWeight_pos hρ (half_pos hs) (Subtype.val ∘ e) z).le
        (norm_nonneg _)) n₀ hOn.1 hzero
  exact ⟨h.1, h.2.trans_le hOn.2⟩

/-- At a fixed nonempty source tuple, the actual compensated native step costs the
inverse normalization on the carry and the two counted Wick masses.
All sums here are over field words, with the source positions fixed.
The support-dependent disc supplies coefficient interchange. -/
theorem runningSourceFieldDifference_fixedMark_step_le_of_wickMajorants
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hζ : (1 / 2 : ℝ) ≤ ‖T.prescription.normalization j‖)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R) :
    let s := infraredScale T.native.shell j
    let ζ := T.prescription.normalization j
    let G := sourceRGPairing T.native T.shells j
    let δ (k : ℕ) := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField (F := E) k
    let input := T.runningSourceInput j E
    SourceRGOrdinaryWickWordBudget G input ρ s ζ R →
    (∀ {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (_hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (π : Equiv.Perm (Fin d.external)),
      Summable fun u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin d.external → JetLeg × (ℤ × ℤ)) =>
        let a := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t =>
            sourceRGOutgoingWickTerm G d (fun _ => input t) a x (π, u.1, h)) e‖) →
    let mass {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (e : Fin m → E) :=
      T.runningSourceWickDatumMass j κ ρ d e
    let M {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) :=
      (∑ e : Fin m → E, mass d e) * (R : ℝ) ^ m
    (Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => M u.1.datum (u.2 + 1)) →
    (Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ => M u.2.1 (u.2.2 + 1)) →
    (∀ n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t => δ j t n a x) p 0 R) →
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      let row (k : ℕ) (z : SourceRGFixedMarkWord) :=
        sourceRGFixedMarkWordWeight κ ρ (infraredScale T.native.shell k) (Subtype.val ∘ e) z *
          ‖coefficientRgSourceTaylorReadout (fun t => δ k t z.1.val
            (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
      Summable (row j) →
      Summable (row (j + 1)) ∧ (∑' z, row (j + 1) z) ≤
        ‖ζ‖⁻¹ * (∑' z, row j z) +
          (∑' u : JetKernelOneStepCanonicalSelfIndex, mass u.datum e) +
          ∑' u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2), mass u.2 e := by
  classical
  intro s ζ G δ input hOrdinary hRows mass M hS hB hIn m hm e row hInSum
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hζ₀ : ζ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith
  have hR' : 0 < (R : ℝ) := hR
  have hStep := T.runningSourceFieldDifference_series_and_readout_succ_of_wickMajorants j hκ hρ hζ₀ hR hOrdinary hRows hS hB hIn
  have hAnal (n a x) : AnalyticOnNhd ℂ (fun t => δ j t n a x) (Metric.ball 0 (R : ℝ)) := by
    obtain ⟨p, hp⟩ := hIn n a x
    intro t ht
    apply hp.analyticAt_of_mem
    rwa [Metric.mem_eball, ← ENNReal.ofReal_coe_nnreal, edist_lt_ofReal]
  let Self := JetKernelOneStepCanonicalSelfIndex
  let Branch := Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)
  let split : Branch × ℕ ≃ Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ :=
    Equiv.sigmaProdDistrib _ _
  have hBM : Summable (fun u : Branch × ℕ => M u.1.2 (u.2 + 1)) := split.summable_iff.mpr hB
  have hfR : (R : ℝ) ^ m ≠ 0 := pow_ne_zero _ hR'.ne'
  have hShift : m - 1 + 1 = m := by omega
  have hSsum : Summable fun u : Self => mass u.datum e := by
    have h := ((hS.prod_symm.prod_factor (m - 1)).mul_right ((R : ℝ) ^ m)⁻¹)
    have h' : Summable fun u : Self => ∑ v : Fin m → E, mass u.datum v := by
      simpa only [Prod.swap, hShift, M, mul_assoc, mul_inv_cancel₀ hfR, mul_one] using h
    exact h'.of_nonneg_of_le
      (fun u => T.runningSourceWickDatumMass_nonneg j κ hρ.le u.datum e)
      (fun u => Finset.single_le_sum (fun v _ =>
        T.runningSourceWickDatumMass_nonneg j κ hρ.le u.datum v) (Finset.mem_univ e))
  have hBsum : Summable fun u : Branch => mass u.2 e := by
    have h := ((hBM.prod_symm.prod_factor (m - 1)).mul_right ((R : ℝ) ^ m)⁻¹)
    have h' : Summable fun u : Branch => ∑ v : Fin m → E, mass u.2 v := by
      simpa only [Prod.swap, hShift, M, mul_assoc, mul_inv_cancel₀ hfR, mul_one] using h
    exact h'.of_nonneg_of_le
      (fun u => T.runningSourceWickDatumMass_nonneg j κ hρ.le u.2 e)
      (fun u => Finset.single_le_sum (fun v _ =>
        T.runningSourceWickDatumMass_nonneg j κ hρ.le u.2 v) (Finset.mem_univ e))
  let a (z : SourceRGFixedMarkWord) := fun i => (z.2 i).1
  let x (z : SourceRGFixedMarkWord) := fun i => (z.2 i).2
  let W := sourceRGFixedMarkWordWeight κ ρ (s / 2) (Subtype.val ∘ e)
  let scale (z : SourceRGFixedMarkWord) := ζ⁻¹ ^ (z.1.val / 2)
  let carry (z : SourceRGFixedMarkWord) :=
    scale z * coefficientRgSourceTaylorReadout (fun t => δ j t z.1.val (a z) (x z)) e
  let f {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (z : SourceRGFixedMarkWord) :=
    scale z * coefficientRgSourceTaylorReadout (fun t => ((r + 1).factorial : ℂ)⁻¹ *
      sourceRGRawColorContraction G (r + 1) d (fun _ => input t) z.1.val (a z) (x z)) e
  have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
      (hd : Summable fun m => M d (m + 1)) :
      (Summable fun z => W z * ‖f d z‖) ∧ ∑' z, W z * ‖f d z‖ ≤ mass d e :=
    nativeContractedWordMass_le T j hκ hρ hζ₀ hR d
      (hOrdinary.1 d) (fun n a x t ht => analyticAt_const.fun_add (hAnal n a x t ht))
      (hRows d) hd hm e
  have hW := sourceRGFixedMarkWordWeight_pos (κ := κ) hρ (half_pos hs) (Subtype.val ∘ e)
  have hSelf := sum_fixedWordRows_of_bounds W hW (fun u : Self => f u.datum)
    (fun u => mass u.datum e) hSsum (fun u => (hDatum u.datum (hS.prod_factor u)).1)
    (fun u => (hDatum u.datum (hS.prod_factor u)).2)
  have hBranch := sum_fixedWordRows_of_bounds W hW (fun u : Branch => f u.2)
    (fun u => mass u.2 e) hBsum (fun u => (hDatum u.2 (hBM.prod_factor u)).1)
    (fun u => (hDatum u.2 (hBM.prod_factor u)).2)
  have hCarry (z : SourceRGFixedMarkWord) : W z * ‖carry z‖ ≤ ‖ζ‖⁻¹ * row j z := by
    unfold W carry row scale
    rw [norm_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (sourceRGFixedMarkWordWeight_carry_le hκ hρ hs hζ (Subtype.val ∘ e) z) (norm_nonneg _)
  have hCarrySum := (hInSum.mul_left ‖ζ‖⁻¹).of_nonneg_of_le
    (fun z => mul_nonneg (hW z).le (norm_nonneg _)) hCarry
  have hScale : infraredScale T.native.shell (j + 1) = s / 2 := by
    unfold s infraredScale
    rw [pow_succ]
    ring
  have hReadout (z : SourceRGFixedMarkWord) :
      coefficientRgSourceTaylorReadout (fun t => δ (j + 1) t z.1.val (a z) (x z)) e =
        carry z + (∑' u : Self, f u.datum z) + ∑' u : Branch, f u.2 z := by
    have h := (hStep z.1.val (a z) (x z)).2 hm e
    rw [(hBranch.1 z).of_norm.tsum_sigma]
    simp only [f, carry, tsum_mul_left, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    rw [h]
    ring
  let bound (z : SourceRGFixedMarkWord) :=
    W z * ‖carry z‖ + W z * ‖∑' u : Self, f u.datum z‖ +
      W z * ‖∑' u : Branch, f u.2 z‖
  have hb : Summable bound := (hCarrySum.add hSelf.2.1).add hBranch.2.1
  have hle (z : SourceRGFixedMarkWord) : row (j + 1) z ≤ bound z := by
    unfold row
    rw [hScale, hReadout]
    have h := (norm_add_le (carry z + ∑' u : Self, f u.datum z) (∑' u : Branch, f u.2 z)).trans
      (add_le_add (norm_add_le (carry z) (∑' u : Self, f u.datum z)) le_rfl)
    exact (mul_le_mul_of_nonneg_left h (hW z).le).trans_eq (by unfold bound W; ring)
  have hOut := hb.of_nonneg_of_le (fun z => by
    change sourceRGFixedMarkWordWeight κ ρ (infraredScale T.native.shell (j + 1)) _ z * ‖_‖ ≥ 0
    rw [hScale]
    exact mul_nonneg (hW z).le (norm_nonneg _)) hle
  refine ⟨hOut, (hOut.tsum_le_tsum hle hb).trans ?_⟩
  unfold bound
  rw [(hCarrySum.add hSelf.2.1).tsum_add hBranch.2.1, hCarrySum.tsum_add hSelf.2.1]
  exact add_le_add (add_le_add
    ((hCarrySum.tsum_le_tsum hCarry (hInSum.mul_left _)).trans_eq tsum_mul_left)
    hSelf.2.2) hBranch.2.2

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
