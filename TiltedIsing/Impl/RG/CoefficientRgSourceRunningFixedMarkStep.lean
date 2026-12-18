-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkInitialMass
import Mathlib.Tactic

/-! # The sampled successor coefficient inequality -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed nonempty source tuple, the actual sampled step costs the
inverse normalization on the carry and the two counted Wick masses.
All sums here are over field words, with the source positions fixed.
The support-dependent disc supplies coefficient interchange. -/
theorem sourceRGSourceFieldDifference_fixedMark_step_le_of_majorants
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hζ : (1 / 2 : ℝ) ≤ ‖H.normalization j‖)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R) :
    let s := infraredScale D.shell j
    let ζ := H.normalization j
    let G := sourceRGPairing D g j
    let δ (k : ℕ) := sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) (F := E) k
    let input (t : CoefficientRgFiniteSource E) :=
      sourceRGRawAdd (sourceRGSourceFreeInput D g H V j).value (δ j t)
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
      sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e
    let M {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (m : ℕ) :=
      (∑ e : Fin m → E, mass d e) * (R : ℝ) ^ m
    (Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => M u.1.datum (u.2 + 1)) →
    (Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) × ℕ => M u.2.1 (u.2.2 + 1)) →
    (∀ n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t => δ j t n a x) p 0 R) →
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      let row (k : ℕ) (z : SourceRGFixedMarkWord) :=
        sourceRGFixedMarkWordWeight κ ρ (infraredScale D.shell k) (Subtype.val ∘ e) z *
          ‖coefficientRgSourceTaylorReadout (fun t => δ k t z.1.val
            (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
      Summable (row j) →
      Summable (row (j + 1)) ∧ (∑' z, row (j + 1) z) ≤
        ‖ζ‖⁻¹ * (∑' z, row j z) +
          (∑' u : JetKernelOneStepCanonicalSelfIndex, mass u.datum e) +
          ∑' u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2), mass u.2 e := by
  classical
  intro s ζ G δ input hOrdinary hRows mass M hS hB hIn m hm e row hInSum
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hζ₀ : ζ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith
  have hR' : 0 < (R : ℝ) := hR
  have hStep := sourceRGSourceFieldDifference_series_and_readout_succ_of_fixedMarkMajorants
    D g H V w j hκ hρ hζ₀ hR hOrdinary hRows hS hB hIn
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
      (fun u => sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg D g H V w j κ hρ.le u.datum e)
      (fun u => Finset.single_le_sum (fun v _ =>
        sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg D g H V w j κ hρ.le u.datum v) (Finset.mem_univ e))
  have hBsum : Summable fun u : Branch => mass u.2 e := by
    have h := ((hBM.prod_symm.prod_factor (m - 1)).mul_right ((R : ℝ) ^ m)⁻¹)
    have h' : Summable fun u : Branch => ∑ v : Fin m → E, mass u.2 v := by
      simpa only [Prod.swap, hShift, M, mul_assoc, mul_inv_cancel₀ hfR, mul_one] using h
    exact h'.of_nonneg_of_le
      (fun u => sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg D g H V w j κ hρ.le u.2 e)
      (fun u => Finset.single_le_sum (fun v _ =>
        sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg D g H V w j κ hρ.le u.2 v) (Finset.mem_univ e))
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
    fixedMarkContractedWordMass_le D g H V w j hκ hρ hζ₀ hR d
      (hOrdinary.1 d) hAnal (hRows d) hd hm e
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
  have hScale : infraredScale D.shell (j + 1) = s / 2 := by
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
    change sourceRGFixedMarkWordWeight κ ρ (infraredScale D.shell (j + 1)) _ z * ‖_‖ ≥ 0
    rw [hScale]
    exact mul_nonneg (hW z).le (norm_nonneg _)) hle
  refine ⟨hOut, (hOut.tsum_le_tsum hle hb).trans ?_⟩
  unfold bound
  rw [(hCarrySum.add hSelf.2.1).tsum_add hBranch.2.1, hCarrySum.tsum_add hSelf.2.1]
  exact add_le_add (add_le_add
    ((hCarrySum.tsum_le_tsum hCarry (hInSum.mul_left _)).trans_eq tsum_mul_left)
    hSelf.2.2) hBranch.2.2

/-- On the support of the ordered source tuple, the total word mass
is the engineered sum of the degree rows used by the counted input
budget. Each degree row is summable on its own, with its full spatial
and jet weights. -/
theorem sourceRGFixedMarkWordMass_eq_degreeRows
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : m ≠ 0)
    (e : Fin m → CoefficientRgEdge) :
    let E := coefficientRgSourceTupleSupport e
    let u (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let s := infraredScale D.shell j
    let δ := sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) (F := E) j
    let word (z : SourceRGFixedMarkWord) :=
      sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖coefficientRgSourceTaylorReadout
          (fun t => δ t z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) u‖
    let degree (n : {n : ℕ // 2 ≤ n}) :=
      sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := n.val) (fun _ => True) e
    let degreeMass (n : {n : ℕ // 2 ≤ n}) :=
        (s⁻¹ * ρ ^ n.val * (Real.sqrt s) ^ n.val) *
          ((∑' z, degree n z) / (n.val.factorial : ℝ))
    (Summable word ↔ (∀ n, Summable (degree n)) ∧ Summable degreeMass) ∧
      (Summable word → (∑' z, word z) = ∑' n, degreeMass n) := by
  intro E u s δ word degree degreeMass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let fac (n : {n : ℕ // 2 ≤ n}) :=
    s⁻¹ * ρ ^ n.val * (Real.sqrt s) ^ n.val / (n.val.factorial : ℝ)
  have hfac (n) : 0 < fac n := by unfold fac; positivity
  have hEq (n : {n : ℕ // 2 ≤ n}) (z : Fin n.val → JetLeg × (ℤ × ℤ)) :
      word ⟨n, z⟩ = fac n * degree n z := by
    have hs' : 0 ≤ infraredScale D.shell j := hs.le
    have hPower : s ^ ((n.val : ℝ) / 2 - 1) = s⁻¹ * (Real.sqrt s) ^ n.val := by
      rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
      ring
    unfold word degree fac
    dsimp only [sourceRGFixedMarkWordWeight, sourceRGMixedRunningFixedMarkRow]
    rw [hPower]
    simp only [sourceRGMixedRunningChild, ite_true, ite_eq_right hm, coefficientRgSourceTupleReadout,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs']
    change _ * ‖coefficientRgSourceTaylorReadout
      (fun t => δ t n.val (fun i => (z i).1) (fun i => (z i).2)) u‖ = _
    unfold sourceRGFixedMarkOutgoingWeight
    dsimp only [s, δ, u]
    ring
  have hFiber (n : {n : ℕ // 2 ≤ n}) : (Summable fun z => word ⟨n, z⟩) ↔ Summable (degree n) := by
    constructor
    · intro hw
      simpa only [hEq, ← mul_assoc, inv_mul_cancel₀ (hfac n).ne', one_mul] using hw.mul_left (fac n)⁻¹
    · intro hd
      simpa only [hEq] using hd.mul_left (fac n)
  have hDegreeEq (n : {n : ℕ // 2 ≤ n}) : (∑' z, word ⟨n, z⟩) = degreeMass n := by
    simp only [hEq, tsum_mul_left, fac, degreeMass]
    ring
  have hNonneg (z : SourceRGFixedMarkWord) : 0 ≤ word z :=
    mul_nonneg (sourceRGFixedMarkWordWeight_pos hρ hs e z).le (norm_nonneg _)
  refine ⟨?_, fun h => h.tsum_sigma.trans (tsum_congr hDegreeEq)⟩
  rw [summable_sigma_of_nonneg hNonneg]
  simp only [hFiber, hDegreeEq]

/-- The selected marked first integration starts the actual fixed-tuple
word norm on the radius used in the scalar induction. Each chosen tuple
uses the same initial majorant at its order. -/
theorem sourceRGFixedMarkWordMass_zero_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] [TopologicalSpace ι] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (a c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ)
    {κ ρ R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (hscale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a.val)
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hDegree : 2 * ρ * Real.sqrt (infraredScale D.shell 0) / min 1 c.val < 1)
    (hRadius : R < σ) {m : ℕ} (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let B := firstBulkSourceMarkedNorm w a c σ
    B < ⊤ →
    let s := infraredScale D.shell 0
    let E := coefficientRgSourceTupleSupport e
    let u (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let δ := sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) (F := E) 0
    let word (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s e z *
      ‖coefficientRgSourceTaylorReadout
        (fun t => δ t z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) u‖
    let initial (n : ℕ) :=
      s⁻¹ * ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) *
        (sourceRGInitialMarkedChildBudget c σ B (n + 2) m / ((n + 2).factorial : ℝ)) * R ^ m
    Summable word ∧ (∑' z, word z) * R ^ m ≤ ∑' n, initial n := by
  intro w B hB s E u δ word initial
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hBase := sourceRGRunningFixedMarkBudget_zero_of_markedNorm Q Kf L M sites y D g H V
    a c σ hσ hκ hscale hs₁ hB
  have hMajor := sourceRGInitialFixedMarkMajorant_tsum hs hρ hR.le c σ hσ B hDegree hRadius
  have hShift : m - 1 + 1 = m := by omega
  have hInit : Summable initial := by
    have h := hMajor.1.prod_symm.prod_factor (m - 1)
    simpa only [Prod.swap, hShift] using h
  let degree (n : {n : ℕ // 2 ≤ n}) :=
    sourceRGMixedRunningFixedMarkRow D g H V w 0 κ (f := n.val) (fun _ => True) e
  let mass (n : {n : ℕ // 2 ≤ n}) :=
    (s⁻¹ * ρ ^ n.val * (Real.sqrt s) ^ n.val) * ((∑' z, degree n z) / (n.val.factorial : ℝ))
  let toDegree : ℕ ≃ {n : ℕ // 2 ≤ n} :=
    { toFun n := ⟨n + 2, by omega⟩
      invFun n := n.val - 2
      left_inv := fun n => Nat.add_sub_cancel n 2
      right_inv := by intro n; apply Subtype.ext; exact Nat.sub_add_cancel n.property }
  have hd (n : {n : ℕ // 2 ≤ n}) := hBase n.val m e n.property hm
  have hle (n : ℕ) : mass (toDegree n) * R ^ m ≤ initial n := by
    have hn := (hd (toDegree n)).2
    change (∑' z, degree (toDegree n) z) ≤ (n + 2).factorial *
      (sourceRGInitialMarkedChildBudget c σ B (n + 2) m / ((n + 2).factorial : ℝ)) at hn
    have hPos : 0 < ((n + 2).factorial : ℝ) := by positivity
    have hD := (div_le_iff₀ hPos).mpr (hn.trans_eq (mul_comm _ _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD (show 0 ≤ s⁻¹ * ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) by positivity))
        (pow_nonneg hR.le _)
  have hN (n : {n : ℕ // 2 ≤ n}) : 0 ≤ mass n := by
    apply mul_nonneg (by positivity)
    exact div_nonneg (tsum_nonneg fun z => by unfold degree sourceRGMixedRunningFixedMarkRow; positivity)
      (by positivity)
  have hWeighted : Summable (fun n => mass (toDegree n) * R ^ m) :=
    hInit.of_nonneg_of_le (fun n => mul_nonneg (hN _) (pow_nonneg hR.le _)) hle
  have hMass : Summable mass := by
    apply toDegree.summable_iff.mp
    have h := hWeighted.mul_right (R ^ m)⁻¹
    simpa only [← Function.comp_def, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one] using h
  have hEq := sourceRGFixedMarkWordMass_eq_degreeRows D g H V w 0 κ hρ hm e
  have hWord : Summable word := hEq.1.mpr ⟨fun n => (hd n).1, hMass⟩
  refine ⟨hWord, ?_⟩
  change (∑' z, word z) * R ^ m ≤ _
  rw [show (∑' z, word z) = ∑' n, mass n from hEq.2 hWord, ← toDegree.tsum_eq mass, ← tsum_mul_right]
  exact hWeighted.tsum_le_tsum hle hInit

end TiltedIsing.Impl.RG

end
