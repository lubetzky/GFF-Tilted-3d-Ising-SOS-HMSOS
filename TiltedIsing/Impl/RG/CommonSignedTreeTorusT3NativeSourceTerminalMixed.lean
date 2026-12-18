-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
public import TiltedIsing.Impl.RG.InfraredLocalizationClassification
import Mathlib.Tactic

/-! # Terminal incoming sourced chart mass

The receiving estimate removes the chart's degree reserve only in the
bounded degrees of D2. It keeps the full ordered derivative weight and
the actual incoming scale before terminal integration.
-/

public section

open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG.Packet3

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The order-fixed derivative-weighted terminal mass obtained from an
absolute sourced chart. The polynomial factorial stays explicit. -/
theorem sourcedTerminal_degreeMass_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : SourcedJetChart Γ) (n : ℕ) :
    let W := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / ((n + 2).factorial : ℝ)
    W * (∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
      s ^ jetWordOrder a * ‖sourcedJetChartDecode Γ e 2 κ ρ s u n a x‖) ≤ ‖u‖ := by
  intro W
  let ι := (Fin (n + 2) → JetLeg) × (Fin (n + 2) → Q[Γ])
  let f : ι ↪ SourcedJetIndex Γ := ⟨fun p => ⟨n, p⟩, fun _ _ h => by simpa using h⟩
  have hu : Summable (fun i => ‖u i‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp u.property
  have hnorm : ‖u‖ = ∑' i, ‖u i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) u
  have hpoint (p : ι) : W * (s ^ jetWordOrder p.1 *
      ‖sourcedJetChartDecode Γ e 2 κ ρ s u n p.1 p.2‖) ≤ ‖u (f p)‖ := by
    let D := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e p.2)))
    have hD : 1 ≤ D := Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    have hw : 0 < sourcedJetChartWeight Γ e 2 κ ρ s (f p) :=
      sourcedJetChartWeight_pos Γ e 2 κ ρ s hρ hs (f p)
    have hcoeff : sourcedJetChartWeight Γ e 2 κ ρ s (f p) *
        ‖sourcedJetChartDecode Γ e 2 κ ρ s u n p.1 p.2‖ = ‖u (f p)‖ := by
      let w := sourcedJetChartWeight Γ e 2 κ ρ s (f p)
      change w * ‖u (f p) / (w : ℂ)‖ = ‖u (f p)‖
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, ← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hw.ne'
    rw [← hcoeff]
    change W * (s ^ jetWordOrder p.1 *
        ‖sourcedJetChartDecode Γ e 2 κ ρ s u n p.1 p.2‖) ≤
      (W * (s ^ jetWordOrder p.1 * D)) * ‖sourcedJetChartDecode Γ e 2 κ ρ s u n p.1 p.2‖
    rw [← mul_assoc W]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hD) (by positivity))
      (norm_nonneg _)
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  let F (p : ι) := W * (s ^ jetWordOrder p.1 *
    ‖sourcedJetChartDecode Γ e 2 κ ρ s u n p.1 p.2‖)
  rw [show (∑ A : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ], F (A, x)) =
    ∑ p, F p from (Fintype.sum_prod_type F).symm, hnorm]
  refine (Finset.sum_le_sum fun p _ => hpoint p).trans ?_
  rw [← Finset.sum_map Finset.univ f (fun i => ‖u i‖)]
  exact hu.sum_le_tsum _ (fun _ _ => norm_nonneg _)

/-- Bounded terminal degrees can spend the source chart's degree reserve
with a single constant chosen before the quotient, positions or incoming
scale. The range of `k` is exactly the D2 range. -/
theorem sourcedTerminal_degreeMass_D2_of_chart
    (b' : ℕ) (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ),
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (e : Fin m₀ → Q[Γ])
        (κ s : ℝ), 0 ≤ κ → 0 < s →
      ∀ u : SourcedJetChart Γ, ‖u‖ ≤ C * s ^ (-(3 / 2 : ℝ)) →
      ∀ (m : ℕ), m ≤ b' → ∀ k : Fin (m + 2),
      (∑ a : Fin (2 * k.val + 2) → JetLeg, ∑ x : Fin (2 * k.val + 2) → Q[Γ],
        s ^ jetWordOrder a * ‖sourcedJetChartDecode Γ e 2 κ ρ s u (2 * k.val) a x‖) ≤
        B * s ^ (1 / 2 - (k.val + 1 : ℝ)) := by
  let L (j : ℕ) : ℝ := ((2 * j + 2).factorial : ℝ) / ρ ^ (2 * j + 2)
  let B := C * ∑ j ∈ Finset.range (b' + 2), L j
  have hL (j) : 0 ≤ L j := by dsimp [L]; positivity
  refine ⟨B, mul_nonneg hC (Finset.sum_nonneg fun j _ => hL j), ?_⟩
  intro Γ finQ m₀ e κ s hκ hs u hu m hm k
  have h := sourcedTerminal_degreeMass_le_of_chart Γ e κ ρ s hκ hρ hs u (2 * k.val)
  let a : ℝ := (2 * (k.val : ℝ) + 2) / 2 - 2
  let X := ∑ A : Fin (2 * k.val + 2) → JetLeg, ∑ x : Fin (2 * k.val + 2) → Q[Γ],
      s ^ jetWordOrder A * ‖sourcedJetChartDecode Γ e 2 κ ρ s u (2 * k.val) A x‖
  have hfac : 0 < ρ ^ (2 * k.val + 2) * s ^ a / ((2 * k.val + 2).factorial : ℝ) :=
    by positivity
  have hmass : (ρ ^ (2 * k.val + 2) * s ^ a / ((2 * k.val + 2).factorial : ℝ)) * X ≤
      C * s ^ (-(3 / 2 : ℝ)) := by
    simpa only [a, X, Nat.cast_mul, Nat.cast_ofNat] using h.trans hu
  have hpow : (-(3 / 2 : ℝ)) - a = 1 / 2 - (k.val + 1 : ℝ) := by dsimp [a]; ring
  have he : C * s ^ (-(3 / 2 : ℝ)) /
      (ρ ^ (2 * k.val + 2) * s ^ a / ((2 * k.val + 2).factorial : ℝ)) =
      (C * L k.val) * s ^ (1 / 2 - (k.val + 1 : ℝ)) := by
    rw [← hpow, Real.rpow_sub hs (-(3 / 2 : ℝ)) a]
    dsimp only [L]
    field_simp [hρ.ne', (Real.rpow_pos_of_pos hs a).ne']
    <;> ring
  have hk : k.val ∈ Finset.range (b' + 2) := Finset.mem_range.mpr (k.isLt.trans_le (by omega))
  have hK : C * L k.val ≤ B :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := L) (fun j _ => hL j) hk) hC
  exact (((le_div_iff₀' hfac).mpr hmass).trans_eq he).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hs.le _))

/-- Balanced terminal rows with their ordered polynomial factorial.
The coordinates retain the absolute quotient positions of all legs. -/
abbrev SourcedTerminalBalancedRow (Γ : AddSubgroup (ℤ × ℤ)) (k : ℕ) :=
  {p : (Fin (2 * k + 2) → JetLeg) × (Fin (2 * k + 2) → Q[Γ]) //
    InfraredBalancedLabels (fun j => (p.1 j).1)}

noncomputable instance sourcedTerminalBalancedRowFintype
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (k : ℕ) :
    Fintype (SourcedTerminalBalancedRow Γ k) := by
  unfold SourcedTerminalBalancedRow
  infer_instance

/-- The finite balanced coefficient array satisfies precisely the degree
bounds of D2. Its coefficient is the ordered polynomial coefficient, with
the degree factorial removed from the decoded kernel. -/
theorem sourcedTerminal_balancedRows_D2_of_chart
    (b' : ℕ) (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ),
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (e : Fin m₀ → Q[Γ])
        (κ s : ℝ), 0 ≤ κ → 0 < s →
      ∀ u : SourcedJetChart Γ, ‖u‖ ≤ C * s ^ (-(3 / 2 : ℝ)) →
      ∀ (m : ℕ), m ≤ b' → ∀ k : Fin (m + 2),
      (∑ i : SourcedTerminalBalancedRow Γ k.val,
        s ^ jetWordOrder i.val.1 *
          ‖sourcedJetChartDecode Γ e 2 κ ρ s u (2 * k.val) i.val.1 i.val.2 /
            ((2 * k.val + 2).factorial : ℂ)‖) ≤
        B * s ^ (1 / 2 - (k.val + 1 : ℝ)) := by
  obtain ⟨B, hB, hb⟩ := sourcedTerminal_degreeMass_D2_of_chart b' ρ C hρ hC
  refine ⟨B, hB, ?_⟩
  intro Γ finQ m₀ e κ s hκ hs u hu m hm k
  let F (i : (Fin (2 * k.val + 2) → JetLeg) × (Fin (2 * k.val + 2) → Q[Γ])) :=
    s ^ jetWordOrder i.1 * ‖sourcedJetChartDecode Γ e 2 κ ρ s u (2 * k.val) i.1 i.2‖
  have hrow : (∑ i : SourcedTerminalBalancedRow Γ k.val, F i.val) ≤ ∑ i, F i := by
    exact Finset.sum_le_sum_of_injOn Subtype.val (fun _ _ _ _ h => Subtype.ext h)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => by dsimp only [F]; positivity)
  refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ i : SourcedTerminalBalancedRow Γ k.val, F i.val)
    |>.trans (hrow.trans ?_)
  · dsimp only [F]
    rw [norm_div, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _)
      (by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos (2 * k.val + 2))))) (by positivity)
  · rw [Fintype.sum_prod_type]
    exact hb Γ e κ s hκ hs u hu m hm k

end TiltedIsing.Impl.RG.Packet3
