-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeInnerDefectMultiplier
public import TiltedIsing.Impl.RG.CommonSignedTreeStepProjection
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed

/-! # The same-input Taylor-minus-sine projection (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]) -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG Set Filter
open scoped ContDiff Topology

/-- A coordinate of the common momentum chart. -/
def nativeInnerDefect_coordinate (i : Fin 2) (q : ℝ × ℝ) : ℝ :=
  if i = 0 then q.1 else q.2

/-- With full transition dressing, each normalized cubic coordinate remainder
has uniform factorial-square jets. -/
theorem nativeInnerDefect_projection_coordinate :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ i : Fin 2,
        let r := radius k
        let F := fun q : ℝ × ℝ =>
          (((r ^ 3)⁻¹ : ℝ) : ℂ) * dressed k z (r • q) *
            (((nativeInnerDefect_coordinate i (r • q) -
              Real.sin (nativeInnerDefect_coordinate i (r • q))) : ℝ) : ℂ)
        ContDiff ℝ ∞ F ∧
          ∀ (q : ℝ × ℝ) (a b : ℕ), ‖shellMultiPartial F (a, b) q‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hd⟩ := innerDefect_dressedJets
  refine ⟨A * 27, 2 * (B + 1), by positivity, by positivity, ?_⟩
  intro k hk z hz i r F
  obtain ⟨hds, hdj⟩ := hd z hz
  let L : (ℝ × ℝ) →L[ℝ] ℝ := if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ
    else ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := by
    dsimp [L]
    split_ifs
    · exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
    · exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  let C := fun q => (innerDefectCubic r (L q) : ℂ)
  have hC : ContDiff ℝ ∞ C :=
    Complex.ofRealCLM.contDiff.comp ((innerDefectCubic_smooth r).comp L.contDiff)
  have he : F = fun q => dressed 0 z q * C q := by
    funext q
    dsimp [F]
    have hcoord : nativeInnerDefect_coordinate i (r • q) = r * L q := by
      simp only [nativeInnerDefect_coordinate, L]
      split_ifs <;> rfl
    rw [innerDefect_dressed_rescale, hcoord]
    simp only [C, innerDefectCubic, Complex.ofReal_mul]
    ring
  rw [he]
  refine ⟨hds.mul hC, fun q a b => ?_⟩
  by_cases hq : q ∈ innerDefectAnnulus
  · have hc := innerDefect_coordJets (innerDefectCubic_smooth r)
      (fun n _ hx => innerDefectCubic_deriv_le (innerDefect_radius_pos k)
        ((innerDefect_radius_le_half hk).trans (by norm_num)) hx n)
      L hL (innerDefectAnnulus_norm_le hq)
    have hj := (hdj q).mono hA.le hB.le le_rfl (show B ≤ B + 1 by linarith)
    have hj' := hc.mono (by norm_num) zero_le_one le_rfl (show 1 ≤ B + 1 by linarith)
    exact (hj.mul isOpen_univ (mem_univ q) hds.contDiffOn hC.contDiffOn hA.le
      (by norm_num) (by positivity) hj') a b
  · have heq : (fun y => dressed 0 z y * C y) =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [innerDefectAnnulus_isClosed.isOpen_compl.mem_nhds hq] with y hy
      simp [dressed, innerDefect_shell_zero hy]
    rw [innerDefect_jetBound_zero_of_eventuallyEq heq, norm_zero]
    positivity

/-- The Taylor and sine localizations act on one common signed input, so their
constant parts cancel and their difference is precisely its slope times the
coordinate sine remainders. -/
theorem nativeInnerDefect_projection_sameInput (W : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    Packet3.Loc.taylor.quadratic W q - Packet3.Loc.sine.quadratic W q =
      ((q.1 - Real.sin q.1 : ℝ) : ℂ) * fderiv ℝ W 0 (1, 0) +
      ((q.2 - Real.sin q.2 : ℝ) : ℂ) * fderiv ℝ W 0 (0, 1) := by
  let L := fderiv ℝ W 0
  have he : q - Packet3.Loc.sine.momentum q =
      (q.1 - Real.sin q.1) • ((1, 0) : ℝ × ℝ) + (q.2 - Real.sin q.2) • ((0, 1) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [Packet3.Loc.momentum]
  calc
    _ = L (q - Packet3.Loc.sine.momentum q) := by
      simp only [Packet3.Loc.quadratic, Packet3.Loc.momentum, L, map_sub]
      abel
    _ = _ := by rw [he, map_add, map_smul, map_smul]; rfl

/-- At the receiving scale, the same-input projection mark keeps the factor
`radius k ^ 2 * (radius l / radius k)` with the original signed input slope. -/
theorem nativeInnerDefect_projection_receiving :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (k l : ℕ), 1 ≤ k → k ≤ l → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ∀ W : ℝ × ℝ → ℂ,
        let r := radius l
        let F := fun q : ℝ × ℝ => ((r⁻¹ : ℝ) : ℂ) * dressed l z (r • q) *
          (Packet3.Loc.taylor.quadratic W (r • q) -
            Packet3.Loc.sine.quadratic W (r • q))
        ContDiff ℝ ∞ F ∧
          ∀ (q : ℝ × ℝ) (a b : ℕ), ‖shellMultiPartial F (a, b) q‖ ≤
            A * (radius k ^ 2 * (r / radius k)) *
              (‖fderiv ℝ W 0 (1, 0)‖ + ‖fderiv ℝ W 0 (0, 1)‖) *
              B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hp⟩ := nativeInnerDefect_projection_coordinate
  refine ⟨A, B, hA, hB, ?_⟩
  intro k l hk hkl z hz W r F
  let P (i : Fin 2) (q : ℝ × ℝ) :=
    (((r ^ 3)⁻¹ : ℝ) : ℂ) * dressed l z (r • q) *
      (((nativeInnerDefect_coordinate i (r • q) -
        Real.sin (nativeInnerDefect_coordinate i (r • q))) : ℝ) : ℂ)
  let X := fderiv ℝ W 0 (1, 0)
  let Y := fderiv ℝ W 0 (0, 1)
  let c := ((r ^ 2 : ℝ) : ℂ)
  have hr : 0 < r := innerDefect_radius_pos l
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrk := innerDefect_radius_pos k
  have hp' (i : Fin 2) : ContDiff ℝ ∞ (P i) ∧ ∀ q, InnerDefectJetBound (P i) q A B := by
    exact ⟨(hp l (hk.trans hkl) z hz i).1, (hp l (hk.trans hkl) z hz i).2⟩
  have he : F = fun q => (c * X) * P 0 q + (c * Y) * P 1 q := by
    funext q
    dsimp [F]
    rw [nativeInnerDefect_projection_sameInput]
    simp [P, c, X, Y, nativeInnerDefect_coordinate]
    field_simp [hrc]
  have hc : ‖c‖ = r ^ 2 := by
    simp [c, Complex.norm_real]
  have hrle : r ≤ radius k := by
    dsimp [r, radius]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hkl)
  have hpow : r ^ 2 ≤ radius k ^ 2 * (r / radius k) := by
    calc
      _ ≤ radius k * r := by nlinarith [mul_le_mul_of_nonneg_right hrle hr.le]
      _ = _ := by field_simp [hrk.ne']
  rw [he]
  refine ⟨(contDiff_const.mul (hp' 0).1).add (contDiff_const.mul (hp' 1).1), fun q a b => ?_⟩
  have hj := (((hp' 0).2 q).const_mul (hp' 0).1 (c * X)).add
    (((hp' 1).2 q).const_mul (hp' 1).1 (c * Y))
    (contDiff_const.mul (hp' 0).1) (contDiff_const.mul (hp' 1).1)
  refine (hj a b).trans ?_
  rw [norm_mul, norm_mul, hc]
  calc
    _ = A * r ^ 2 * (‖X‖ + ‖Y‖) * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

end TiltedIsing.Impl.Reference.GMT17NativeShell
