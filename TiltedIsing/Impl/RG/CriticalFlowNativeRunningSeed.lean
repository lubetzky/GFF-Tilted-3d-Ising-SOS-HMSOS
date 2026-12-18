-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningChild
public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceInitial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Initial fixed-mark budgets for the native running recursion -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The ordinary native interaction adds a constant to each coordinate of
the running source field. Positive Taylor orders read exactly the
source-dependent part. -/
theorem runningSourceInput_taylorReadout_eq_fieldDifference
    (T : Packet8NativeTrajectoryAt hb hx w d) {E : Finset CoefficientRgEdge} {m : ℕ}
    (hm : 0 < m) (e : Fin m → E) (j n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (hA : AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A n a z) 0) :
    coefficientRgSourceTaylorReadout (fun A => T.runningSourceInput j E A n a z) e =
    coefficientRgSourceTaylorReadout (fun A =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A n a z) e := by
  let delta (A : CoefficientRgFiniteSource E) :=
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A n a z
  let ordinary := (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value n a z
  have hA' : ContDiffAt ℂ m delta 0 := hA.contDiffAt
  change coefficientRgSourceTaylorReadout ((fun _ => ordinary) + delta) e =
    coefficientRgSourceTaylorReadout delta e
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_add_apply (contDiffAt_const (c := ordinary)) hA',
    iteratedFDeriv_const_of_ne hm.ne', Pi.zero_apply, zero_add]

/-- The initial fixed-tuple norm of the full running field has the same
positive Taylor mass as the compensated source seed. The equality holds
before summing degrees, so the seed supplies one summable degree budget
(§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceFixedWordMass_zero_of_seed
    (T : Packet8NativeTrajectoryAt hb hx w d) (κ ρ : ℝ)
    {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) :
    let E := coefficientRgSourceTupleSupport e
    let eE (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let s := infraredScale T.native.shell 0
    (∀ n a z, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E => T.sourceField A n a z) 0) →
    ∀ z : SourceRGFixedMarkWord,
      sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖coefficientRgSourceTupleReadout
          (fun G A => T.runningSourceInput 0 G A z.1.val (fun k => (z.2 k).1) (fun k => (z.2 k).2)) e‖ =
      sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖coefficientRgSourceTaylorReadout
          (fun A => T.sourceField (E := E) A z.1.val (fun k => (z.2 k).1) (fun k => (z.2 k).2)) eE‖ := by
  intro E eE s hA z
  refine congrArg (fun c : ℂ => sourceRGFixedMarkWordWeight κ ρ s e z * ‖c‖) ?_
  exact T.runningSourceInput_taylorReadout_eq_fieldDifference hm eE 0 z.1.val _ _ (hA z.1.val _ _)

/-- The native fixed-tuple word norm decomposes into its actual degree
masses. The inverse-length weight of an incoming marked child exactly
reconstructs the word mass (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceFixedWordMass_eq_degreeRows
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    let s := infraredScale T.native.shell j
    let word (z : SourceRGFixedMarkWord) :=
      sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖coefficientRgSourceTupleReadout
          (fun E A => T.runningSourceInput j E A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
    let degree (n : {n : ℕ // 2 ≤ n}) :=
      T.runningSourceFixedRow j κ (n := n.val) (fun _ => True) e
    let mass (n : {n : ℕ // 2 ≤ n}) :=
      s⁻¹ * ρ ^ n.val * (Real.sqrt s) ^ n.val * ((∑' z, degree n z) / (n.val.factorial : ℝ))
    (Summable word ↔ (∀ n, Summable (degree n)) ∧ Summable mass) ∧
      (Summable word → (∑' z, word z) = ∑' n, mass n) := by
  intro s word degree mass
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let fac (n : {n : ℕ // 2 ≤ n}) :=
    s⁻¹ * ρ ^ n.val * (Real.sqrt s) ^ n.val / (n.val.factorial : ℝ)
  have hfac (n) : 0 < fac n := by unfold fac; positivity
  have hEq (n : {n : ℕ // 2 ≤ n}) (z : Fin n.val → JetLeg × (ℤ × ℤ)) :
      word ⟨n, z⟩ = fac n * degree n z := by
    have hPower : s ^ ((n.val : ℝ) / 2 - 1) = s⁻¹ * (Real.sqrt s) ^ n.val := by
      rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
      ring
    unfold word fac degree
    dsimp only [sourceRGFixedMarkWordWeight, runningSourceFixedRow, ite_true]
    rw [hPower]
    simp only [s, ite_true]
    ring
  have hFiber (n : {n : ℕ // 2 ≤ n}) : (Summable fun z => word ⟨n, z⟩) ↔ Summable (degree n) := by
    constructor
    · intro hw
      simpa only [hEq, ← mul_assoc, inv_mul_cancel₀ (hfac n).ne', one_mul] using hw.mul_left (fac n)⁻¹
    · intro hd
      simpa only [hEq] using hd.mul_left (fac n)
  have hDegreeEq (n : {n : ℕ // 2 ≤ n}) : (∑' z, word ⟨n, z⟩) = mass n := by
    simp only [hEq, tsum_mul_left, fac, mass]
    ring
  have hNonneg (z : SourceRGFixedMarkWord) : 0 ≤ word z := by
    dsimp only [word, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
    positivity
  refine ⟨?_, fun h => h.tsum_sigma.trans (tsum_congr hDegreeEq)⟩
  rw [summable_sigma_of_nonneg hNonneg]
  simp only [hFiber, hDegreeEq]

/-- A single positive source radius makes the geometric seed summable
with any prescribed initial budget. The radius precedes support and
source order, so it also applies to repeated labels. -/
theorem runningSourceSeed_geometricBudget
    {A L B : ℝ} (hA : 0 < A) (hL : 0 < L) (hB : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ L * R < 1 ∧
      (Summable fun m : ℕ => A * (L * R) ^ (m + 1)) ∧
      (∑' m : ℕ, A * (L * R) ^ (m + 1)) ≤ B := by
  let R := B / (2 * (A + B) * L)
  have hR : 0 < R := by dsimp only [R]; positivity
  let t := L * R
  have ht : 0 < t := mul_pos hL hR
  have hEq : t = B / (2 * (A + B)) := by
    have hAB : A + B ≠ 0 := (add_pos hA hB).ne'
    dsimp only [t, R]
    field_simp
  have hHalf : t < 1 / 2 := by rw [hEq, div_lt_iff₀ (by positivity)]; linarith
  have hOne : t < 1 := hHalf.trans (by norm_num)
  have h := hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_pos ht])
  have hSum : HasSum (fun m : ℕ => A * t ^ (m + 1)) ((A * t) * (1 - t)⁻¹) := by
    simpa only [pow_succ', mul_assoc] using h.mul_left (A * t)
  refine ⟨R, hR, hOne, hSum.summable, ?_⟩
  change (∑' m : ℕ, A * t ^ (m + 1)) ≤ B
  rw [hSum.tsum_eq, ← div_eq_mul_inv]
  apply (div_le_iff₀ (sub_pos.mpr hOne)).mpr
  have hprod : t * (2 * (A + B)) = B := by
    rw [hEq, div_mul_cancel₀ _ (by positivity : (2 * (A + B)) ≠ 0)]
  nlinarith [mul_pos hB (sub_pos.mpr hHalf)]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

