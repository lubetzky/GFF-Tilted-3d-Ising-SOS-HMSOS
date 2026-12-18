-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeSampledAt
public import TiltedIsing.Impl.Reference.LatticeComparisonNorm
public import Mathlib.Analysis.Complex.Basic
import TiltedIsing.Impl.Reference.C3QuarticBootstrap
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledPrefix
import Mathlib.Tactic

/-! # Joint depth induction on the C.3 restart guard -/

public section

open Filter Metric
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem quarticIncrementAt_of_prefixRecurrence
    (q : ℕ → ℂ) (j : ℕ) {a b A C ε x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hx : 0 ≤ x)
    (hseed : ‖q 0‖ ≤ A * x)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * x ≤ ε)
    (hrec : ∀ k ≤ j, ‖q (k + 1) - q k‖ ≤ C * (x + ‖q k‖ ^ 2) * a ^ k +
      C * ε * ∑ l ∈ Finset.range k, b ^ (k - l) * ‖q (l + 1) - q l‖) :
    ‖q (j + 1) - q j‖ ≤ 2 * C * (1 + ε * A) * x * a ^ j := by
  let p (k : ℕ) := q (min k (j + 1))
  have hp (k : ℕ) (hk : k ≤ j + 1) : p k = q k := by
    simp only [p, min_eq_left hk]
  have hstep (k : ℕ) : ‖p (k + 1) - p k‖ ≤ C * (x + ‖p k‖ ^ 2) * a ^ k +
      C * ε * ∑ l ∈ Finset.range k, b ^ (k - l) * ‖p (l + 1) - p l‖ := by
    by_cases hk : k ≤ j
    · rw [hp _ (Nat.succ_le_succ hk), hp _ (hk.trans (Nat.le_succ _))]
      have hs :
          (∑ l ∈ Finset.range k, b ^ (k - l) * ‖p (l + 1) - p l‖) =
          ∑ l ∈ Finset.range k, b ^ (k - l) * ‖q (l + 1) - q l‖ := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := (Finset.mem_range.mp hl).le.trans hk
        rw [hp _ (Nat.succ_le_succ hl'), hp _ (hl'.trans (Nat.le_succ _))]
      rw [hs]
      exact hrec k hk
    · have hk' : j + 1 ≤ k := Nat.lt_of_not_ge hk
      have heq : p (k + 1) = p k := by
        simp only [p, min_eq_right hk', min_eq_right (hk'.trans (Nat.le_succ _))]
      rw [heq, sub_self, norm_zero]
      positivity
  have h := packet7C3_quarticBootstrap_of_prefixIncrementInequality p ha ha' hb hba
    hA hC hε hx (by simpa only [hp 0 (Nat.zero_le _)] using hseed)
    hfeedback hsmall (fun k _ => hstep k) j
  simpa only [hp _ le_rfl, hp _ (Nat.le_succ j)] using h.2

/-- The ordinary and one-source lattice comparisons and the local-value
guards can be carried in the state. A shell step must produce both the next state and
the current quartic recurrence under the incoming prefix guard. For §5.7.1 [`sec:sharp-source-flow`] this uses the flat-history estimate and the sampled restart
defect at the current depth. The increment estimate is derived within the
induction, using a trajectory frozen after the last step already justified. -/
theorem packet7R1_jointPrefix_of_seed_and_shellStep
    {ι : Type*} (q : ι → ℂ → ℕ → ℂ) (State : ι → ℂ → ℕ → Prop)
    {R ε a b A C : ℝ} (hε : 0 < ε)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * R ≤ ε)
    (hseed : ∀ i g, g ∈ ball (0 : ℂ) R → ‖q i g 0‖ ≤ A * ‖g‖ ∧ State i g 0)
    (hstep :
      let Q := A + 2 * C * (1 + ε * A) / (1 - a)
      ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j,
        (∀ k ≤ j, ‖q i g k‖ ≤ ε) → (∀ k ≤ j, ‖q i g k‖ ≤ Q * ‖g‖) →
        State i g j →
        State i g (j + 1) ∧
          ‖q i g (j + 1) - q i g j‖ ≤ C * (‖g‖ + ‖q i g j‖ ^ 2) * a ^ j +
            C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) * ‖q i g (k + 1) - q i g k‖) :
    ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j, State i g j ∧
      ‖q i g j‖ ≤ (A + 2 * C * (1 + ε * A) / (1 - a)) * ‖g‖ ∧
      ‖q i g j‖ ≤ ε ∧
      ‖q i g (j + 1) - q i g j‖ ≤ 2 * C * (1 + ε * A) * ‖g‖ * a ^ j := by
  intro i g hg j
  let B := 2 * C * (1 + ε * A)
  let Q := A + B / (1 - a)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hQ : 0 ≤ Q := add_nonneg hA (div_nonneg hB (sub_nonneg.mpr ha'.le))
  have hx : 0 ≤ ‖g‖ := norm_nonneg _
  have hwork : Q * ‖g‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hQ).trans hsmall
  obtain ⟨hq₀, hstate₀⟩ := hseed i g hg
  let Recurrence (k : ℕ) :=
    ‖q i g (k + 1) - q i g k‖ ≤ C * (‖g‖ + ‖q i g k‖ ^ 2) * a ^ k +
      C * ε * ∑ l ∈ Finset.range k, b ^ (k - l) * ‖q i g (l + 1) - q i g l‖
  have hframe (j : ℕ) :
      State i g j ∧ State i g (j + 1) ∧ ‖q i g j‖ ≤ Q * ‖g‖ ∧ Recurrence j ∧
        ‖q i g (j + 1) - q i g j‖ ≤ B * ‖g‖ * a ^ j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hprior (k : ℕ) (hk : k < j) :=
        (ih k hk).2.2.2.2
      have hamp : ∀ k ≤ j, ‖q i g k‖ ≤ Q * ‖g‖ :=
        ordinaryQuartic_prefix_norm_le_of_priorIncrements (q i g) hB hx ha.le ha' hq₀ j hprior
      have hguard (k : ℕ) (hk : k ≤ j) := (hamp k hk).trans hwork
      have hstate : State i g j := by
        cases j with
        | zero => exact hstate₀
        | succ k => exact (ih k (Nat.lt_succ_self k)).2.1
      obtain ⟨hnext, hrec⟩ := hstep i g hg j hguard hamp hstate
      have hthrough (k : ℕ) (hk : k ≤ j) : Recurrence k := by
        obtain hlt | heq := lt_or_eq_of_le hk
        · exact (ih k hlt).2.2.2.1
        · exact heq ▸ hrec
      exact ⟨hstate, hnext, hamp j le_rfl, hrec,
        quarticIncrementAt_of_prefixRecurrence (q i g) j ha ha' hb hba hA hC hε.le hx
          hq₀ hfeedback hwork hthrough⟩
  obtain ⟨hstate, _, hamp, _, hinc⟩ := hframe j
  exact ⟨hstate, hamp, hamp.trans hwork, hinc⟩

/-- Project one sector of the joint state into the generic comparison.
The native input is supplied after composition with the external-leg
reconstruction kernel of the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. Both sides use the same lattice
chart, occurrence labels and norm at each period. Apply this projection with
`m = 0` and with `m = 1` to the same joint state. -/
theorem packet7R1_nativeSampledAt_of_jointState
    {ι Label Seed History Y : Type*} {m : ℕ} (I : ι → Seed) (H : ι → History)
    (f : Label → ℕ) (dirs : ι → ℕ → ∀ l, Fin (f l) → List (Fin 2))
    (T : ι → ℝ → ℝ) (κ ρ : ℝ) (r : ι → ℕ → ℝ) (site : ι → ℝ → ℤ × ℤ → ℝ × ℝ)
    (antiperiodize : ∀ i j L, Y → nativeJetLatticeFamilies m f
      (T i L) κ ρ (r i j) (r i j) (dirs i j) (site i L))
    (nativeLatticeInput : ∀ i, Seed → History → ℂ → ∀ (j : ℕ) (L : ℝ),
      nativeJetLatticeFamilies m f (T i L) κ ρ (r i j) (r i j) (dirs i j) (site i L))
    (sampledInput : ι → Seed → History → ℂ → ℕ → Y)
    (quartic : ι → Seed → History → ℂ → ℕ → ℂ)
    (State : ι → ℂ → ℕ → Prop) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hstate : ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j, State i g j)
    (hsector : ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j,
      (∀ k ≤ j, ‖quartic i (I i) (H i) g k‖ ≤ ε) → State i g j →
      Tendsto (fun L : ℝ => nativeJetLatticeRealNorm m f
        (T i L) κ ρ (r i j) (r i j) (dirs i j) (site i L)
        (nativeLatticeInput i (I i) (H i) g j L -
          antiperiodize i j L (sampledInput i (I i) (H i) g j))) atTop (𝓝 0)) :
    ∀ i j, NativeSampledAt (I i) (H i)
      (fun L => nativeJetLatticeFamilies m f (T i L) κ ρ (r i j) (r i j) (dirs i j) (site i L))
      (fun L => nativeJetLatticeRealNorm m f (T i L) κ ρ (r i j) (r i j) (dirs i j) (site i L))
      (antiperiodize i j) (fun S H' g _ L => nativeLatticeInput i S H' g j L)
      (sampledInput i) (quartic i) R ε j :=
  fun i j => ⟨hR, hε, fun g hg hguard => hsector i g hg j hguard (hstate i g hg j)⟩

end TiltedIsing.Impl.Reference.Packet7R1
