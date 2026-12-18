-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusResidualColumns
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepAnalytic
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickSpatial
public import TiltedIsing.Impl.Reference.GMT17NativeChartPairing
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.Reference.GMT17NativeInnerDefectProjection
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParent
import Mathlib.Tactic

/-! # The common-ratio projection and shell convolution -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG GMT17Native
open scoped ContDiff ENNReal

/-- Both localizers act on the same signed tree term at the source of the
mark. The scale l and its prescribed ratio belong to the receiver. -/
theorem preparedParentProjection_receiving :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (D : Packet3.KernelChart) (V : JetKernel D.p)
        (h : ℕ → JetFlowLocalVector × ℂ) (k l : ℕ)
        (i : (D.rootOut V h (k - 1)).Ix) (α : Fin 2 → Fin 4),
        1 ≤ k → k ≤ l → ‖(h l).2‖ ≤ 1/2 →
        let W := ((D.rootOut V h (k - 1)).term i).symbol 1 α ∘ Packet3.quadraticMomentum
        let r := radius l
        let F := fun q : ℝ × ℝ => ((r⁻¹ : ℝ) : ℂ) * dressed l (h l).2 (r • q) *
          (Packet3.Loc.taylor.quadratic W (r • q) - Packet3.Loc.sine.quadratic W (r • q))
        ContDiff ℝ ∞ F ∧
          ∀ (q : ℝ × ℝ) (a b : ℕ), ‖shellMultiPartial F (a, b) q‖ ≤
            A * (radius k ^ 2 * (r / radius k)) *
              (‖fderiv ℝ W 0 (1, 0)‖ + ‖fderiv ℝ W 0 (0, 1)‖) *
              B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hh⟩ := nativeInnerDefect_projection_receiving
  exact ⟨A, B, hA, hB, fun D V h k l i α hk hkl hz =>
    hh k l hk hkl (h l).2 hz (((D.rootOut V h (k - 1)).term i).symbol 1 α ∘ Packet3.quadraticMomentum)⟩

/-- The upper endpoint and all marked inner scales contribute to the same
short-memory weight. The product top has its own term. -/
noncomputable def preparedParentDefectMemory (j : ℕ) : ℝ :=
  Packet3.memory (3 / 4) j 0 +
    ∑ k ∈ Finset.range (j + 1), if k = 0 then 0
      else Packet3.memory (3 / 4) j k * radius k ^ 2

/-- Convolving the relative shell gain with the prefix memory preserves
the full decay exponent 3/4. -/
theorem preparedParentDefectMemory_le (j : ℕ) :
    preparedParentDefectMemory j ≤
      (1 + (1 - (1 / 4 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹) *
        Packet3.memory (3 / 4) j 0 := by
  let a : ℝ := 1 / 4
  let b : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a < b := by
    dsimp only [a, b]
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hm (k : ℕ) : Packet3.memory (3 / 4) j k = b ^ (j - k) := by
    unfold Packet3.memory b
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hr (k : ℕ) : radius k ^ 2 = a ^ k := by
    unfold radius a
    rw [inv_pow, pow_right_comm, ← inv_pow]
    norm_num
  have hsum : (∑ k ∈ Finset.range (j + 1), if k = 0 then 0
      else Packet3.memory (3 / 4) j k * radius k ^ 2) ≤
      (1 - a / b)⁻¹ * b ^ j := by
    refine (Finset.sum_le_sum (g := fun k => b ^ (j - k) * a ^ k) (fun k _ => ?_)).trans ?_
    · rw [hm, hr]
      split_ifs
      · positivity
      · rfl
    · rw [← Finset.sum_range_reflect (fun k => b ^ (j - k) * a ^ k) (j + 1)]
      have ht (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
          b ^ (j - (j + 1 - 1 - k)) * a ^ (j + 1 - 1 - k) = a ^ (j - k) * b ^ k := by
        have h : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self h, mul_comm]
      refine (Finset.sum_congr rfl ht).le.trans (criticalBeta_memory_sum_le ha hb hab j)
  unfold preparedParentDefectMemory
  rw [hm, Nat.sub_zero, add_mul, one_mul]
  exact add_le_add_right hsum _

/-- The ordinary and initial-tagged positive masses used for the upper
endpoint mark. Item 3 supplies these on admissible prescribed prefixes. -/
theorem preparedParent_upperEndpointMass_of_item3
    (D : Packet3.KernelChart) (W : RenormalizedQuasiparticleInteraction)
    (hp : W.fermiPoint = D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (κ b ε δ C : ℝ) (j : ℕ) (hItem3 : D.item3At W hp h κ b ε δ C j) :
    let out := D.rootOut (hp ▸ W.toJetKernel) h j
    let read i := jetFlowLocalEncode ((out.term i).localReadout (infraredScale D.shell (j + 1)))
    (∑' i, ENNReal.ofReal ‖read i‖) ≤ ENNReal.ofReal (C * ε) ∧
      (∑' i : {i : out.Ix // out.initialR i = true}, ENNReal.ofReal ‖read i.val‖) ≤
        ENNReal.ofReal (C * δ * Packet3.memory (3 / 4) (j + 1) 0) :=
  ⟨hItem3.2.2.2.1, hItem3.2.2.2.2.1⟩

/-- A quadratic projection mark uses the same symbol in both
subtractions. It also fixes the sign when comparing the remainders. -/
theorem preparedParentProjection_remainder_sub (α : Fin 2 → Fin 4)
    (hα : InfraredQuadraticLabels α)
    (W : (Fin 2 → ℝ × ℝ) → ℂ) (q : ℝ × ℝ) :
    let F := W ∘ Packet3.quadraticMomentum
    Packet3.Loc.sine.remainder (m := 0) α W (Packet3.quadraticMomentum q) -
      Packet3.Loc.taylor.remainder (m := 0) α W (Packet3.quadraticMomentum q) =
      ((q.1 - Real.sin q.1 : ℝ) : ℂ) * fderiv ℝ F 0 (1, 0) +
      ((q.2 - Real.sin q.2 : ℝ) : ℂ) * fderiv ℝ F 0 (0, 1) := by
  intro F
  simp only [Packet3.Loc.remainder, Packet3.Loc.project, hα, ite_true, Packet3.quadraticMomentum]
  calc
    _ = Packet3.Loc.taylor.quadratic F q - Packet3.Loc.sine.quadratic F q := by
      unfold F
      abel
    _ = _ := nativeInnerDefect_projection_sameInput F q

/-- In the checkerboard coordinates the sine and Taylor lines share
the cell Fourier phase and inverse Jacobian. Subtraction preserves
the orientation and the physical argument of the inner defect. -/
theorem preparedParent_foldedLine_sub (k : ℕ) (hk : 1 ≤ k)
    (z : ℂ) (w : Fin 2) (q : ℝ × ℝ) :
    let p := -chartCellMomentum q
    let c := Complex.exp (((p.1 : ℝ) : ℂ) * Complex.I) / 2
    chartCellMultiplier k z w q - c * taylorLine k z (w == 0) p =
      c * (-taylorMinusSine k z (w == 0) p) := by
  intro p c
  have hw : plusChirality (chartFirstMajorana w) = (w == 0) := by
    fin_cases w <;> rfl
  have hn : covarianceLift k z (chartFirstMajorana w) p = nativeLine k z (w == 0) p := by
    cases k with
    | zero => omega
    | succ k =>
      simp only [covarianceLift, shellLift, cutoffLift, hw, nativeLine, dressed,
        GMT17NativeShell.shell]
  change Complex.exp (((p.1 : ℝ) : ℂ) * Complex.I) *
    covarianceLift k z (chartFirstMajorana w) p - c * taylorLine k z (w == 0) p = _
  rw [hn]
  have h := covariance_dictionary k z (w == 0) p
  have he : nativeLine k z (w == 0) p =
      (taylorLine k z (w == 0) p - taylorMinusSine k z (w == 0) p) / 2 := by
    rw [← h.2.2, h.2.1]
    ring
  rw [he]
  dsimp only [c]
  ring

/-- In physical GMT torus coordinates four positive-shell radii fit
inside the first nonzero period. The product top is the exceptional
shell in this support test (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem preparedParent_fourInnerSupports_lt_period
    (k : Fin 4 → ℕ) (p : Fin 4 → ℝ × ℝ)
    (hk : ∀ i, 1 ≤ k i) (hp : ∀ i, GMT17NativeShell.shell (k i) (p i) ≠ 0) :
    (∑ i, momentumNorm (p i)) < 2 * Real.pi := by
  have hi (i : Fin 4) : radius (k i) ≤ 1 / 2 := by
    rw [radius, one_div]
    have hpow : (2 : ℝ) ≤ 2 ^ k i := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hk i)
    exact inv_anti₀ (by norm_num) hpow
  have hm (i : Fin 4) : momentumNorm (p i) ≤ Real.pi / 3 :=
    (shell_annulus (hp i)).2.le.trans (by
      have h := mul_le_mul_of_nonneg_left (hi i) (show 0 ≤ 2 * Real.pi / 3 by positivity)
      linarith)
  calc
    _ ≤ ∑ _i : Fin 4, Real.pi / 3 := Finset.sum_le_sum fun i _ => hm i
    _ < _ := by simp [Finset.sum_const, nsmul_eq_mul]; linarith [Real.pi_pos]

end TiltedIsing.Impl.Reference.GMT17NativeShell
