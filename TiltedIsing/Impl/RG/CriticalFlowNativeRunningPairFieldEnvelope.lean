-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairArity
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairFieldStep
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorSymmetry
import Mathlib.Tactic

/-! # The scale-resolved native pair field -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The stronger first-step norm pays the scale-zero connecting weight
while retaining the weaker norm for propagation on later shells. -/
theorem runningSourcePairWordMass_le_of_doubledWeight
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {κ ρ Y : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (e : Fin 2 → CoefficientRgEdge) :
    let s := infraredScale T.native.shell j
    let R := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (e))
    let weak := T.runningSourceWordRow j κ ρ e
    let strong := T.runningSourceWordRow j (2 * κ) ρ e
    Summable strong → (∑' z, strong z) ≤ Y →
    Summable weak ∧ (∑' z, weak z) ≤ Y * Real.exp (-R) := by
  intro s R weak strong hsStrong hStrong
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hweak (z : SourceRGFixedMarkWord) : 0 ≤ weak z := by
    dsimp only [weak, runningSourceWordRow, sourceRGFixedMarkWordWeight,
      sourceRGFixedMarkOutgoingWeight]
    positivity
  have hdom (z : SourceRGFixedMarkWord) : weak z * Real.exp R ≤ strong z := by
    let a := ρ ^ z.1.val * s ^ ((z.1.val : ℝ) / 2 - 1) *
      s ^ jetWordOrder (fun k => (z.2 k).1) / (z.1.val.factorial : ℝ)
    let c := ‖coefficientRgSourceTupleReadout
      (fun E A => T.runningSourceInput j E A z.1.val
        (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
    let b (k : ℝ) := sourceRGFixedMarkOutgoingWeight k s (fun i => (z.2 i).2) (e)
    have he (k : ℝ) : T.runningSourceWordRow j k ρ e z = a * c * b k := by
      unfold runningSourceWordRow sourceRGFixedMarkWordWeight a c b
      ring
    change T.runningSourceWordRow j κ ρ e z * Real.exp R ≤
      T.runningSourceWordRow j (2 * κ) ρ e z
    rw [he κ, he (2 * κ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by unfold a; positivity) (norm_nonneg _))
    exact sourceRGFixedMarkOutgoingWeight_mul_mergerReserve_le hκ hs.le _ _
  have hsum := hsStrong.of_nonneg_of_le
    (fun z => mul_nonneg (hweak z) (Real.exp_nonneg _)) hdom
  refine ⟨(summable_mul_right_iff (Real.exp_pos R).ne').mp hsum, ?_⟩
  have h := (hsum.tsum_le_tsum hdom hsStrong).trans hStrong
  rw [tsum_mul_right] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos R)]
  exact h

private theorem advanceNativePairBudget {s n X Y q a R θ t : ℝ}
    (hs : 0 < s) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hR : 0 ≤ R) (hθ : 0 ≤ θ)
    (ha : a / 2 ≤ q) (ht : 0 ≤ t)
    (h : n ≤ a * (X / s) + R * (θ * s) * (Y / s) ^ 2 * t) :
    s / 2 * n ≤ q * X + (θ * t / 2) * (Y ^ 2 * R) := by
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  convert add_le_add (mul_le_mul_of_nonneg_right ha hX)
    (le_refl ((θ * t / 2) * (Y ^ 2 * R))) using 1
  field_simp [hs.ne']

/-- Iterate the actual signed two-source field bound. The envelope keeps
the connecting weight at the earlier merger scale and is invariant under
relabeling the two physical sources. Its forcing uses only singleton
bounds at the stronger spatial exponent. -/
theorem runningSourcePairFieldBudget_of_countedTaylor
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint u q B J : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCpoint : 0 ≤ Cpoint) (hu : 0 ≤ u) (hq : 0 < q) (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    let s := infraredScale T.native.shell
    let U (j : ℕ) := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let lam := (Cint / Cgram) / 2
    let t := lam * u
    let θ := Cpoint / Cint
    let spatial (j : ℕ) (e : Fin 2 → CoefficientRgEdge) :=
      Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s j * coefficientRgEdgeTupleDiameter e)))
    let word {m : ℕ} (b : Bool) (j : ℕ) (e' : Fin m → CoefficientRgEdge) :=
      T.runningSourceWordRow j (if b then 2 * κ else κ) ρ e'
    (∀ (b : Bool) j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j)
      (if b then 2 * κ else κ) (s j) Cint Cgram) →
    (∀ (b : Bool) j (l z : JetLeg × (ℤ × ℤ)), ‖(sourceRGPairing T.native T.shells j).value l z‖ *
        jetKernelOneStepLineWeight (if b then 2 * κ else κ) (s j) (l.2 - z.2) ≤
        Cpoint * (s j) ^ (1 + (l.1.2.order + z.1.2.order))) →
    (∀ (b : Bool) j, (U j).FiniteAt (if b then 2 * κ else κ) ρ (s j) ∧
      ((U j).normAt (if b then 2 * κ else κ) ρ (s j)).toReal ≤ u) →
    (∀ j, let ζ := T.prescription.normalization j
      let a := 1 / Real.sqrt (2 * ‖ζ‖)
      let τ := Real.sqrt Cgram / ρ
      ζ ≠ 0 ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        (‖ζ‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 + t / (1 - t)) / 2 ≤ q) →
    (∀ j E n α x, AnalyticAt ℂ (fun u => T.runningSourceInput j E u n α x) 0) →
    (∀ (b : Bool) j {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge, Summable (word b j e')) →
    (∀ j (e : Fin 2 → CoefficientRgEdge),
      let E := coefficientRgSourceTupleSupport e
      let eE (i : Fin 2) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      (∑' z, word false (j + 1) e z) ≤
        ‖T.prescription.normalization j‖⁻¹ * (∑' z, word false j e z) +
          (∑' u : JetKernelOneStepCanonicalSelfIndex,
            T.runningSourceWickDatumMass j κ ρ u.datum eE) +
          ∑' u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2),
            T.runningSourceWickDatumMass j κ ρ u.2 eE) →
    (∀ (e : Fin 2 → CoefficientRgEdge), s 0 * (∑' z, word true 0 e z) ≤ B) →
    (∀ j (e : Fin 1 → CoefficientRgEdge), s j * (∑' z, word true j e z) ≤ J * q ^ j) →
    t < 1 → θ * (lam / (1 - t)) / 2 * J ^ 2 ≤ B →
    ∃ X : (Fin 2 → CoefficientRgEdge) → ℕ → ℝ,
      (∀ e j, 0 ≤ X e j) ∧
      (∀ e (σ : Equiv.Perm (Fin 2)) j, X (e ∘ σ) j = X e j) ∧
      (∀ e, X e 0 = B * spatial 0 e) ∧
      (∀ e j, X e (j + 1) = q * X e j + B * q ^ (2 * j) * spatial j e) ∧
      ∀ e j, s j * (∑' z, word false j e z) ≤ X e j := by
  classical
  intro s U lam t θ spatial word G hpoint hU hζ hAnalytic hWord hExact hInit hSingle hsmall hForce
  have hs (j : ℕ) : 0 < s j := (G false j).scale_pos
  have hci := (G false 0).line_pos
  have hcg := (G false 0).gram_pos
  have hR₀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge) : 0 ≤ spatial j e := Real.exp_nonneg _
  let X (e : Fin 2 → CoefficientRgEdge) : ℕ → ℝ :=
    Nat.rec (B * spatial 0 e) (fun j x => q * x + B * q ^ (2 * j) * spatial j e)
  have hX (e : Fin 2 → CoefficientRgEdge) (j : ℕ) : 0 ≤ X e j := by
    induction j with
    | zero => exact mul_nonneg hB (hR₀ 0 e)
    | succ j ih =>
      exact add_nonneg (mul_nonneg hq.le ih)
        (mul_nonneg (mul_nonneg hB (pow_nonneg hq.le _)) (hR₀ j e))
  have hXperm (e : Fin 2 → CoefficientRgEdge) (σ : Equiv.Perm (Fin 2)) (j : ℕ) :
      X (e ∘ σ) j = X e j := by
    have he (i : ℕ) : spatial i (e ∘ σ) = spatial i e := by
      unfold spatial
      rw [coefficientRgEdgeTupleDiameter_comp]
    induction j with
    | zero => dsimp only [X, Nat.rec_zero]; rw [he]
    | succ j ih =>
      change q * X (e ∘ σ) j + B * q ^ (2 * j) * spatial j (e ∘ σ) =
        q * X e j + B * q ^ (2 * j) * spatial j e
      rw [ih, he]
  refine ⟨X, hX, hXperm, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro e j
  induction j generalizing e with
  | zero =>
    have hStart : (∑' z, word true 0 e z) ≤ B / s 0 :=
      (le_div_iff₀ (hs 0)).mpr ((mul_comm _ _).le.trans (hInit e))
    have h := T.runningSourcePairWordMass_le_of_doubledWeight 0 hκ hρ.le e
      (hWord true 0 (by decide) e) hStart
    calc
      _ ≤ s 0 * ((B / s 0) * spatial 0 e) := mul_le_mul_of_nonneg_left h.2 (hs 0).le
      _ = _ := by dsimp only [X, Nat.rec_zero]; field_simp [(hs 0).ne']
  | succ j ih =>
    let E := coefficientRgSourceTupleSupport e
    let eT (i : Fin 2) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let x := X e j / s j
    let y₁ := J * q ^ j / s j
    have hx : 0 ≤ x := div_nonneg (hX e j) (hs j).le
    have hy : 0 ≤ y₁ := div_nonneg (mul_nonneg hJ (pow_nonneg hq.le _)) (hs j).le
    have hPair (σ : Equiv.Perm (Fin 2)) : (∑' z, word false j (e ∘ σ) z) ≤ x := by
      apply (le_div_iff₀ (hs j)).mpr
      rw [mul_comm, ← hXperm e σ j]
      exact ih (e ∘ σ)
    have hY (f : Fin 1 → CoefficientRgEdge) : (∑' z, word true j f z) ≤ y₁ := by
      apply (le_div_iff₀ (hs j)).mpr
      rw [mul_comm]
      exact hSingle j f
    obtain ⟨hn, hSelf, hBranch, ha⟩ := hζ j
    have hStep := T.runningSourceFieldDifference_pair_step_of_countedTaylor j σ hσ hMarkedNorm hκ hρ hCpoint hu hx hy eT
      (fun b => G b j) (fun b => hpoint b j) (fun b => hU b j) hn hSelf hBranch (hAnalytic j)
      (fun b _ hm f => hWord b j hm f) hPair hY (hExact j e) hsmall
    have hscale : s (j + 1) = s j / 2 := by unfold s infraredScale; rw [pow_succ, ← div_div]
    have ht : 0 ≤ lam / (1 - t) :=
      div_nonneg (by unfold lam; positivity) (sub_nonneg.mpr hsmall.le)
    let a := ‖T.prescription.normalization j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2
      + t / (1 - t)
    change (∑' z, word false (j + 1) e z) ≤
      a * x + spatial j e * (θ * s j) * y₁ ^ 2 * lam / (1 - t) at hStep
    rw [hscale]
    have h := advanceNativePairBudget (n := ∑' z, word false (j + 1) e z)
      (Y := J * q ^ j) (θ := θ) (a := a) (hs j) (hX e j) (mul_nonneg hJ (pow_nonneg hq.le _))
      (hR₀ j e) (div_nonneg hCpoint hci.le) ha ht (by
        simpa only [x, y₁, div_eq_mul_inv, mul_assoc] using hStep)
    refine h.trans ?_
    change _ ≤ q * X e j + B * q ^ (2 * j) * spatial j e
    apply add_le_add_right
    calc
      _ = (θ * (lam / (1 - t)) / 2 * J ^ 2) * (q ^ (2 * j) * spatial j e) := by
        rw [mul_pow, pow_mul]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hForce
        (mul_nonneg (pow_nonneg hq.le _) (hR₀ j e))).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
