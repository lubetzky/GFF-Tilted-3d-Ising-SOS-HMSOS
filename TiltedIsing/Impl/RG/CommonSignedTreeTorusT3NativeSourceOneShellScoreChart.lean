-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellCountedScore
import Mathlib.Tactic

/-! # Half-scale chart for an absolute selected contraction row -/

public section

open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Place a signed unit contraction row in the half-scale chart using the
same factorial and leg powers as the sourced one-step map. -/
@[expose] noncomputable def sourcedBBFRescaledRowChart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (R : (Fin n → JetLeg) → (Fin n → Q[Γ]) → ℂ) : SourcedJetChart Γ := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      exact sourcedJetChartOfDegree Γ e 2 κ ρ (s / 2) hρ (by positivity) n (fun α y =>
        (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
          (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
            (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹ * R α y)

/-- Encoding the contraction row commutes with taking its signed
torus-minus-periodized-plane difference. -/
theorem sourcedBBFRescaledRowChart_sub
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (R S : (Fin n → JetLeg) → (Fin n → Q[Γ]) → ℂ) :
    sourcedBBFRescaledRowChart Γ e κ ρ s cΓ hρ hs ζ (r := r) (q := q) hn R -
      sourcedBBFRescaledRowChart Γ e κ ρ s cΓ hρ hs ζ (r := r) (q := q) hn S =
        sourcedBBFRescaledRowChart Γ e κ ρ s cΓ hρ hs ζ (r := r) (q := q) hn
          (fun α y => R α y - S α y) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      let form := sourcedBBFRescaledRowChart Γ e κ ρ s cΓ hρ hs ζ
        (r := r) (q := q) hn
      change form R - form S = form (fun α y => R α y - S α y)
      apply lp.ext
      rw [lp.coeFn_sub]
      funext i
      change form R i - form S i = form (fun α y => R α y - S α y) i
      obtain ⟨k, α, y⟩ := i
      by_cases h : k = n
      · subst k
        simp [form, sourcedBBFRescaledRowChart, sourcedJetChartOfDegree, sourcedJetChartEncode,
          sourcedJetRowsOfDegree, mul_sub]
      · simp [form, sourcedBBFRescaledRowChart, sourcedJetChartOfDegree, sourcedJetChartEncode,
          sourcedJetRowsOfDegree, Ne.symm h]

/-- The mixed score bound in the half-scale chart for an arbitrary
nonconstant even output arity. -/
theorem sourcedBBFRescaledRowChart_mixedScore_norm_le_of_bounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ)
    (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ) (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (W B : ℝ) :
    let π (z : JetLeg × (ℤ × ℤ)) := (z.1, (z.2 : Q[Γ]))
    let D (w : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance J (fun j => w (Fin.castAdd n j))
    let t := (4 / 5 : ℝ) ^ (q + q + n)
    let R := sourcedMixedResidualMass Γ a K G J eOut κ s
    let S (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedChildShiftScore Γ a h G root m K eOut κ s v
    let M (w : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      ∑' v : SourcedWordFiber Γ w, sourcedMixedWordScore Γ a K G root m (D (π ∘ v.val)) v.val
    let U (α : Fin n → JetLeg) (y : Fin n → Q[Γ]) :=
      jetKernelOneStepDatumNormalization a * ∑ z : Fin (q + q) → JetLeg × Q[Γ],
        M (Fin.append z (fun j => (α j, y j)))
    (∀ v : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
      Summable (fun ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i =>
        ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v)‖)) →
    (∀ w h, ‖sourcedResidualIntegral a h (D w)‖ ≤ 1) → Summable R → Summable S →
    (∑' v, R v) ≤ W → (∑' v, S v) ≤ B →
    ‖sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cΓ hρ hs ζ (r := r) (q := q) hn U‖ ≤
      ((4 / ((r + 1).factorial : ℝ) *
        ((5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))) ^ n *
        ((5 / 4 : ℝ) * (Real.sqrt cΓ / ρ)) ^ (2 * q)) /
        ∏ i, ((a.words i).length.factorial : ℝ)) * (W + B) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      exact sourcedBBFChart_mixedScore_norm_le_of_bounds Γ eOut κ ρ s cΓ hκ hρ hs hcΓ
        ζ hζ heven a K G J root m W B

end TiltedIsing.Impl.RG
