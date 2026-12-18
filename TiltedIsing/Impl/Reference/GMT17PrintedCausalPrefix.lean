-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate
public import TiltedIsing.Impl.Reference.GMT17PrintedCausalRatioInduction
import Mathlib.Tactic

/-! # Causal construction of a printed prefix from guarded steps -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- A finite sequence of actual printed steps exists if each guarded
prefix has a successor with the scalar feedback bound. The weighted
induction closes the incoming guard at the next step, including its
divisor. The quartics are prescribed throughout this construction. -/
theorem printedPrescribedPrefix_of_guardedStep
    (a : ℝ) (u T : ℕ → ℝ) (J : ℕ) {e g A C : ℝ}
    (he : 0 ≤ e) (hg : 0 < g) (hg₁ : g ≤ 1 / 2) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hsmall : 2 * A * e < g / 2)
    (hcontract : C * e^2 * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹ ≤ 1 / 2)
    (hT : ∀ k ≤ J + 1, |T k| ≤ g / 2)
    (hStep : ∀ j ≤ J, ∀ z : Fin (j + 1) → ℝ, z 0 = 0 → (∀ k, |z k| < g) →
      ∃ (V : Action (j + 1)) (ell out : ℝ),
        Functional.Step a j (fun i => (4 * u i.val, z i)) V ∧ Jets (j + 1) V ell out ∧
        |T (j + 1) - out| ≤ A * e * memory (1 / 2) j 0 +
          C * e^2 * ∑ k : Fin j, memory (3 / 4) j k.val * |T (k.val + 1) - z k.succ|) :
    ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ),
      PrintedPrescribedPrefix a u J V ell z ∧ (∀ k ≤ J + 1, |z k| < g) ∧
      ∀ j ≤ J, |T (j + 1) - z (j + 1)| ≤ 2 * A * e * memory (1 / 2) j 0 := by
  classical
  let Output (j : ℕ) := Action (j + 1) × ℝ × ℝ
  let valid (j : ℕ) (z : Fin (j + 1) → ℝ) (W : Output j) :=
    Functional.Step a j (fun i => (4 * u i.val, z i)) W.1 ∧ Jets (j + 1) W.1 W.2.1 W.2.2 ∧
      |T (j + 1) - W.2.2| ≤ A * e * memory (1 / 2) j 0 +
        C * e^2 * ∑ k : Fin j, memory (3 / 4) j k.val * |T (k.val + 1) - z k.succ|
  let next (j : ℕ) (z : Fin (j + 1) → ℝ) : Output j :=
    if h : ∃ W, valid j z W then h.choose else (fun _ _ => 0, 0, 0)
  let ref : ReferenceNormalizationJet := ⟨u, fun j _ z => (next j z).2.2⟩
  let N := criticalCausalNormalization ref
  let z := N.z
  let zpre (j : ℕ) (k : Fin (j + 1)) := z k.val
  have hz₀ : z 0 = 0 := N.z_zero
  have hzNext (j : ℕ) : z (j + 1) = (next j (zpre j)).2.2 := (N.step j).1
  have hvalid (j : ℕ) (hj : j ≤ J) (hguard : ∀ k ≤ j, |z k| < g) :
      valid j (zpre j) (next j (zpre j)) := by
    obtain ⟨V, ell, out, hs, hjets, hbound⟩ := hStep j hj (zpre j) hz₀
      (fun k => hguard k.val (Nat.le_of_lt_succ k.isLt))
    have h : ∃ W, valid j (zpre j) W := ⟨(V, ell, out), hs, hjets, hbound⟩
    simp only [next, dite_eq_left h]
    exact h.choose_spec
  have hnorm (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have H := printedPrepared_causalRatioGuard_of_feedback (fun k => (T k : ℂ)) (fun k => (z k : ℂ)) J
    he hg hA hC hsmall hcontract (by simp only [hz₀, Complex.ofReal_zero])
    (fun k hk => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hT k hk) (by
      intro j hj hguard
      simp only [Complex.norm_real, Real.norm_eq_abs] at hguard
      have h := (hvalid j hj hguard).2.2
      change |T (j + 1) - (next j (zpre j)).2.2| ≤ A * e * memory (1 / 2) j 0 +
        C * e^2 * ∑ k : Fin j, memory (3 / 4) j k.val * |T (k.val + 1) - z (k.val + 1)| at h
      rw [← hzNext] at h
      simpa only [hnorm, Fin.sum_univ_eq_sum_range fun k => memory (3 / 4) j k * |T (k + 1) - z (k + 1)|] using h)
  simp only [Complex.norm_real, Real.norm_eq_abs, hnorm] at H
  let V : (k : ℕ) → Action k
    | 0 => bare a
    | j + 1 => (next j (zpre j)).1
  let ell : ℕ → ℝ
    | 0 => 4 * u 0
    | j + 1 => (next j (zpre j)).2.1
  refine ⟨V, ell, z, ⟨rfl, hz₀, ?_, ?_⟩, fun k hk => (H k hk).1,
    fun j hj => (H j (hj.trans (Nat.le_succ _))).2 hj⟩
  · intro k hk hn
    have h := (H k hk).1
    have hk' : z k = -1 := by linarith
    rw [hk', abs_neg, abs_one] at h
    linarith
  · intro j hj
    have h := hvalid j hj (fun k hk => (H k (hk.trans (hj.trans (Nat.le_succ _)))).1)
    refine ⟨h.1, ?_⟩
    rw [hzNext]
    exact h.2.1

end TiltedIsing.Impl.Reference.GMT17Printed
