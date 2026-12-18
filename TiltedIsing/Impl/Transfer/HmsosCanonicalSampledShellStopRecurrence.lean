-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellMarkedRecurrence
public import TiltedIsing.Impl.Transfer.HmsosCanonicalFiniteSourceComparison
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellReserve
import Mathlib.Tactic

/-! # The marked recurrence with the physical sampled stop floor -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The terminal physical scale supplies the lower scale-times-size
bound on every earlier sampled shell. This is the exact dyadic
argument used in the marked recurrence (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_floor_of_stop
    (D : InfraredShellData) {N lo : ℝ} (hN : 0 ≤ N) {J j : ℕ}
    (hstop : lo ≤ N * infraredScale D (J + 1)) (hj : j ≤ J + 1) :
    lo ≤ dyadicScale j * (N * D.dStar.val) := by
  refine hstop.trans ((mul_le_mul_of_nonneg_left
    (jetKernelOneStep_scale_antitone D hj) hN).trans_eq ?_)
  have hd : dyadicScale j = (2 ^ j : ℝ)⁻¹ := by
    rw [dyadicScale_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  rw [hd, infraredScale]
  ring

/-- A common stop floor closes the smallness induction for a carried
finite-size mass. The successor estimate is needed only inside the
reserved norm ball. Its fixed amplification is absorbed by the winding
factor from earlier shells, and the polynomial in the shell index is
paid by the quarter-power reserve. The constants precede the sampled
chart and size (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_stoppedReserve_of_smallStep
    (b c c' B η : ℝ) (hc' : 0 < c') (hcc' : c' < c)
    (hB : 0 ≤ B) (hη : 0 < η) (p : ℕ) :
    ∃ lo C : ℝ, 0 < lo ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (N : ℝ) (hN : 0 ≤ N) (J : ℕ) (e : ℕ → ℝ),
        let R := N * D.dStar.val
        lo ≤ N * infraredScale D (J + 1) →
        (∀ j ≤ J, 0 ≤ e j) →
        e 0 ≤ B * dyadicSourceTerm (3 / 4) c R 0 →
        (∀ k < J, e k ≤ η →
          e (k + 1) ≤ Real.exp (b * Real.log 2) * e k +
            B * dyadicSourceTerm (3 / 4) c R (k + 1)) →
        ∀ j ≤ J, e j ≤ η ∧
          ((j : ℝ) + 1) ^ p * e j ≤ B * C * dyadicSourceTerm (1 / 2) c' R j := by
  obtain ⟨C, hC, hrec⟩ := hmsosSampledShell_halfPower_of_markedRecurrence 1 b c c'
    (by norm_num) hc' hcc' p
  let q := max 0 (Real.log ((B * C + 1) / η)) / c'
  let lo := max 1 (q ^ 2)
  have hq : 0 ≤ q := div_nonneg (le_max_left _ _) hc'.le
  have hsmall {x : ℝ} (hx : lo ≤ x) : B * C * Real.exp (-c' * Real.sqrt x) ≤ η := by
    have hqx : q ≤ Real.sqrt x := by
      simpa only [Real.sqrt_sq hq] using Real.sqrt_le_sqrt ((le_max_right 1 (q ^ 2)).trans hx)
    have hlog : Real.log ((B * C + 1) / η) ≤ c' * Real.sqrt x := by
      refine (le_max_right 0 _).trans ?_
      exact (div_le_iff₀' hc').mp hqx
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity)] at hexp
    have h := (div_le_iff₀ hη).mp hexp
    rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨lo, C, zero_lt_one.trans_le (le_max_left _ _), hC, ?_⟩
  intro D N hN J e R hstop hn hseed hstep j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hfloor : lo ≤ dyadicScale j * R :=
      hmsosSampledShell_floor_of_stop D hN hstop (hj.trans (Nat.le_succ _))
    have hbound := hrec R B e hB hseed j (hn j hj)
      (fun k hk => hstep k (hk.trans_le hj) (ih k hk (hk.le.trans hj)).1)
      ((le_max_left 1 (q ^ 2)).trans hfloor)
    refine ⟨?_, hbound⟩
    have hweight : dyadicWeight (1 / 2) j ≤ 1 := by
      unfold dyadicWeight
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (by positivity)
    have hpoly : 1 ≤ ((j : ℝ) + 1) ^ p := one_le_pow₀
      (le_add_of_nonneg_left (Nat.cast_nonneg j))
    calc
      _ ≤ ((j : ℝ) + 1) ^ p * e j := le_mul_of_one_le_left (hn j hj) hpoly
      _ ≤ _ := hbound
      _ ≤ B * C * Real.exp (-c' * Real.sqrt (dyadicScale j * R)) := by
        unfold dyadicSourceTerm
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (Real.exp_nonneg _) hweight) (mul_nonneg hB hC.le)
      _ ≤ η := hsmall hfloor

/-- Use the vacuum winding estimate in the carried marked recurrence.
When the finite-size defect is on an ordinary input, another child
has positive source order and supplies the three-quarter source weight.
That contribution has the same form as the newly injected winding at
the next shell. The stopped bound therefore keeps the half-power gain
with constants fixed before the torus and source support
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_stoppedReserve_of_vacuumAndMarkedStep
    (b c c' B₀ B₁ L η : ℝ) (hc' : 0 < c') (hcc' : c' < c)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hL : 0 ≤ L) (hη : 0 < η) (p : ℕ) :
    ∃ lo C : ℝ, 0 < lo ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (N : ℝ) (hN : 0 ≤ N) (J : ℕ) (vacuum marked : ℕ → ℝ),
        let R := N * D.dStar.val
        lo ≤ N * infraredScale D (J + 1) →
        (∀ j ≤ J, 0 ≤ marked j) →
        (∀ j < J, vacuum j ≤ B₀ * Real.exp (-c * Real.sqrt (dyadicScale j * R))) →
        marked 0 ≤ B₁ * dyadicSourceTerm (3 / 4) c R 0 →
        (∀ k < J, marked k ≤ η →
          marked (k + 1) ≤ Real.exp (b * Real.log 2) * marked k +
            L * dyadicWeight (3 / 4) (k + 1) * vacuum k +
            B₁ * dyadicSourceTerm (3 / 4) c R (k + 1)) →
        ∀ j ≤ J, marked j ≤ η ∧
          ((j : ℝ) + 1) ^ p * marked j ≤ C * dyadicSourceTerm (1 / 2) c' R j := by
  let B := L * B₀ + B₁ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hL hB₀) hB₁) zero_lt_one
  obtain ⟨lo, C, hlo, hC, hreserve⟩ :=
    hmsosSampledShell_stoppedReserve_of_smallStep b c c' B η hc' hcc' hB.le hη p
  refine ⟨lo, B * C, hlo, mul_pos hB hC, ?_⟩
  intro D N hN J vacuum marked R hstop hn hvac hseed hstep
  have hfactor (k : ℕ) : dyadicScale k = (2 ^ k : ℝ)⁻¹ := by
    rw [dyadicScale_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  have hscale (k : ℕ) : dyadicScale (k + 1) * R ≤ dyadicScale k * R := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hN D.dStar.property.le)
    rw [hfactor, hfactor]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  have hterm (k : ℕ) : 0 ≤ dyadicSourceTerm (3 / 4) c R k := by
    unfold dyadicSourceTerm dyadicWeight
    positivity
  refine hreserve D N hN J marked hstop hn
    (hseed.trans (mul_le_mul_of_nonneg_right ?_ (hterm 0))) ?_
  · dsimp only [B]
    linarith only [mul_nonneg hL hB₀]
  intro k hk hkη
  have hw : Real.exp (-c * Real.sqrt (dyadicScale k * R)) ≤
      Real.exp (-c * Real.sqrt (dyadicScale (k + 1) * R)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (hscale k))
      (neg_nonpos.mpr (hc'.le.trans hcc'.le)))
  have hcarry : L * dyadicWeight (3 / 4) (k + 1) * vacuum k ≤
      L * B₀ * dyadicSourceTerm (3 / 4) c R (k + 1) := by
    calc
      _ ≤ L * dyadicWeight (3 / 4) (k + 1) *
          (B₀ * Real.exp (-c * Real.sqrt (dyadicScale (k + 1) * R))) :=
        mul_le_mul_of_nonneg_left ((hvac k hk).trans (mul_le_mul_of_nonneg_left hw hB₀))
          (mul_nonneg hL (Real.exp_pos _).le)
      _ = _ := by unfold dyadicSourceTerm; ring
  have htotal : L * B₀ * dyadicSourceTerm (3 / 4) c R (k + 1) +
      B₁ * dyadicSourceTerm (3 / 4) c R (k + 1) ≤ B * dyadicSourceTerm (3 / 4) c R (k + 1) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hterm _)
  exact (hstep k hk hkη).trans (by
    rw [add_assoc]
    exact add_le_add le_rfl ((add_le_add hcarry le_rfl).trans htotal))

/-- Apply the marked recurrence to the scalar shell readout on the
same physical frame as the canonical comparison. The constant precedes
the torus and the source order, and the physical stop supplies its
entire lower-scale hypothesis (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledScalarTaylorRows_of_stoppedMarkedRecurrence
    {lo b c c' : ℝ} (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) (p : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ (T : RGTorusShape) (D : InfraredShellData) (S : HmsosCanonicalStoppedSourceReadouts)
        {E : Finset CoefficientRgEdge} (B ρ r₀ : ℝ) (hB : 0 ≤ B)
        (hρ : ρ < r₀ / 2) (hr₀ : 0 < r₀)
        (bulk : ℕ → CoefficientRgFiniteSource E → ℂ)
        (mass : (m : ℕ) → (Fin (m + 1) → E) → ℕ → ℝ),
        let R := (T.scale : ℝ) * D.dStar.val
        let f := fun j A => S.shell E j A - bulk j A
        lo ≤ (T.scale : ℝ) * infraredScale D (S.J + 1) →
        (∀ j < S.J, f j 0 = 0) →
        (∀ j < S.J, AnalyticOnNhd ℂ (f j) (Metric.ball 0 r₀)) →
        (∀ m e j, 0 ≤ mass m e j) →
        (∀ m e, mass m e 0 ≤ B ^ (m + 1) * dyadicSourceTerm (3 / 4) c R 0) →
        (∀ m e k, k + 1 < S.J → mass m e (k + 1) ≤
          Real.exp (b * Real.log 2) * mass m e k +
            B ^ (m + 1) * dyadicSourceTerm (3 / 4) c R (k + 1)) →
        (∀ j < S.J, ∀ m e, ‖coefficientRgSourceTaylorReadout (f j) e‖ ≤
          ((j : ℝ) + 1) ^ p * mass m e j) →
        ∀ j < S.J, Nonempty (HmsosSampledScalarTaylorRows E ρ (L * B)
          (dyadicSourceTerm (1 / 2) c' R j) (f j)) := by
  obtain ⟨L, hL, hrows⟩ := hmsosSampledScalarTaylorRows_of_markedRecurrence hlo hc' hcc' p (b := b)
  refine ⟨L, hL, ?_⟩
  intro T D S E B ρ r₀ hB hρ hr₀ bulk mass R f hstop
  refine hrows R B ρ r₀ hB hρ hr₀ S.J f mass ?_
  intro j hj
  exact hmsosSampledShell_floor_of_stop D (by positivity) hstop (by omega)

end TiltedIsing.Impl.Transfer

end
