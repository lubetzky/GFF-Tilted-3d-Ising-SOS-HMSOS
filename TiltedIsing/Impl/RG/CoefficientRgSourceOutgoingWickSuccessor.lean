-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickCoordinateTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSelf
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickBranching
import Mathlib.Tactic

/-! # Taylor series at a successor of the sampled field step -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

private def sourceRGOutgoingArityOrderEquiv :
    (Σ u : ℕ × ℕ, JetKernelOneStepColorDatum (u.1 + 2)) ≃
      (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ) where
  toFun u := ⟨u.1.1, u.2, u.1.2⟩
  invFun u := ⟨(u.1, u.2.2), u.2.1⟩
  left_inv := by rintro ⟨⟨r, m⟩, d⟩; rfl
  right_inv := by rintro ⟨r, d, m⟩; rfl

set_option backward.isDefEq.respectTransparency false in
/-- From the counted self and branching majorants on a source ball,
construct the power series of the actual outgoing field difference
on the same ball. The carry and ordinary subtraction use the
prescribed normalized history and the same input. -/
theorem sourceRGSourceFieldDifference_hasPowerSeries_succ_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ n m, 0 ≤ B n m)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E' : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n a u) 0) →
    SourceRGRunningMarkedChildMassBound D g H V w j κ B →
    H.normalization j ≠ 0 →
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let a := 1 / Real.sqrt (2 * ‖H.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    let A (d m : ℕ) := (s ^ 2)⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
      (if m = 0 then ((sourceRGSourceFreeInput D g H V j).degreeNorm κ s d).toReal
        else B (d + 2) m) * ((E.card : ℝ) * (R : ℝ)) ^ m
    (Summable fun u : ℕ × ℕ => jetKernelOneStepCountedSelf u.1 a τ * A u.1 u.2) →
    (Summable fun u : Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ =>
      jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ (Cint / Cgram) *
        ∑ c ∈ (Finset.univ : Finset (Fin (u.1 + 2))).piAntidiag u.2.2,
          ∏ i, A (u.2.1 i) (c i)) →
    (∀ n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t => δ t n α x) p 0 R) →
    ∀ n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        (F := E) (j + 1) t n α x) p 0 R := by
  classical
  intro s w hAnalytic hMarked hζ δ a τ A hSelfMajor hBranchMajor hIn n α x
  let ζ := H.normalization j
  let U := (sourceRGSourceFreeInput D g H V j).value
  let input (t : CoefficientRgFiniteSource E) := sourceRGRawAdd U (δ t)
  let labels {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : JetLeg :=
    if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
  let sitesAt {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : ℤ × ℤ :=
    if h : d.external = n then x (Fin.cast h i) else 0
  have hWord {r : ℕ} (d : JetKernelOneStepColorDatum r) (he : d.external = n) :
      labels d = α ∘ Fin.cast he ∧ sitesAt d = x ∘ Fin.cast he := by
    constructor <;> funext i <;> simp only [labels, sitesAt, dif_pos he, Function.comp_apply]
  have hs : 0 < s := G.scale_pos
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
  let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) :=
    sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) d input
      (labels d) (sitesAt d) ρ s ζ R m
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
    · intro m e
      exact sourceRGOutgoingWickTerm_taylorMass_summable_of_sampledBudgets
        Q Kf L M sites y D g H V j hρ G hpoint hU B e d (labels d) (sitesAt d) hAnalytic
        (fun l _ f => hMarked f l)
    · exact hd
  have hSM : Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => mass u.1.datum u.2 :=
    sourceRGOutgoingWickBasisMass_self_summable_of_sampledBudgets
      Q Kf L M sites y D g H V j hρ G hpoint hU B hB (E := E) hR'.le hAnalytic
      (fun _ _ l _ f => hMarked f l) hζ
      hSelfMajor (fun u => labels u.datum) (fun u => sitesAt u.datum)
  have hBM : Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ => mass u.2.1 u.2.2 :=
    sourceRGOutgoingWickBasisMass_branching_summable_of_sampledBudgets
      Q Kf L M sites y D g H V j hρ G hpoint hU B hB (E := E) hR'.le hAnalytic
      (fun _ _ l _ f => hMarked f l) hζ
      hBranchMajor (fun d => labels d) (fun d => sitesAt d)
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
    have h := sourceRGOutgoingArityOrderEquiv.summable_iff.mpr hgB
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
  exact ⟨_, sourceRGSourceFieldDifference_hasPowerSeries_succ_of_contractedRows
    D g H V (coefficientRgFirstStepSourceField w D.shell.p) j n α x R hR
    p pS pBranch hp hSelf hBranch hSelfSum hBranchSum⟩

end TiltedIsing.Impl.RG

end
