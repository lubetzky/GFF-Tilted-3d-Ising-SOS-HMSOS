-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticKernel
public import TiltedIsing.Impl.Reference.GMT17NativeInnerDefectProjection
import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
import Mathlib.Tactic

/-! # The same-input quadratic projection in the folded cell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Set
open scoped ContDiff

/-- The Taylor polynomial in physical coordinates, expressed in the
folded cell with the same white-site phase as the sine localizer. -/
@[expose] noncomputable def preparedParentFoldedTaylorQuadraticLocal
    (c v₀ v₁ : ℂ) (q : Momentum) : ℂ :=
  let p := chartCellMomentum q
  Complex.exp ((p.1 : ℂ) * Complex.I) *
    (c + (v₀ + v₁ - Complex.I * c) * (p.1 : ℂ) + (v₀ - v₁) * (p.2 : ℂ))

/-- Replacing the physical sine remainder by the Taylor remainder
changes its subtraction by this signed symbol in physical momenta. -/
@[expose] noncomputable def preparedParentFoldedProjectionSymbol
    (c v₀ v₁ : ℂ) (p : Momentum) : ℂ :=
  Complex.exp ((p.1 : ℂ) * Complex.I) *
    ((v₀ + v₁ - Complex.I * c) * ((p.1 - Real.sin p.1 : ℝ) : ℂ) +
      (v₀ - v₁) * ((p.2 - Real.sin p.2 : ℝ) : ℂ))

/-- On the receiver plateau, both jets come from the same raw kernel.
The sine remainder minus the Taylor remainder has sign Taylor minus sine
and the white-site phase factors out of the two subtractions. -/
theorem preparedParentFoldedProjection_sameInput (D : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) (w : Fin 2) (q : Momentum)
    (hq : momentumNorm q ≤ chartCellSamplingRadius D l) :
    let t := infraredScale D l
    let v := K.localReadout t
    let c (w : Fin 2) := (t : ℂ) * v.nu w
    let raw := K.symbol 1 (jetQuadraticLabels w) (fun _ => q)
    (raw - (preparedParentPrintedQuadraticStencil D l c v.slope).symbol 1
      (jetQuadraticLabels w) (fun _ => q)) -
      (raw - preparedParentFoldedTaylorQuadraticLocal (c w) (v.slope w 0) (v.slope w 1) q) =
        preparedParentFoldedProjectionSymbol (c w) (v.slope w 0) (v.slope w 1)
          (chartCellMomentum q) := by
  intro t v c raw
  rw [preparedParentPrintedQuadraticStencil_symbol D l c v.slope w q hq]
  unfold preparedParentFoldedTaylorQuadraticLocal preparedParentPrintedQuadraticLocal
    preparedParentFoldedProjectionSymbol
  push_cast
  ring

private theorem foldedProjection_phase_jets (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let f (q : Momentum) := Complex.exp (((r * q.1 : ℝ) : ℂ) * Complex.I)
    ContDiff ℝ ∞ f ∧ ∀ q, InnerDefectJetBound f q 1 1 := by
  intro f
  let L : Momentum →L[ℝ] ℂ := (r : ℂ) • (Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))
  have hL (q : Momentum) : L q = ((r * q.1 : ℝ) : ℂ) * Complex.I := by
    change (r : ℂ) * (Complex.I * (q.1 : ℂ)) = ((r * q.1 : ℝ) : ℂ) * Complex.I
    push_cast
    ring
  have hRe (q : Momentum) : (L q).re = 0 := by rw [hL]; simp [Complex.mul_re]
  have hNorm : ‖L‖ ≤ 1 := by
    have hComp := ContinuousLinearMap.opNorm_comp_le Complex.ofRealCLM (ContinuousLinearMap.fst ℝ ℝ ℝ)
    rw [Complex.ofRealCLM_norm, one_mul] at hComp
    calc
      ‖L‖ = r * ‖Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)‖ := by
        simp [L, norm_smul, abs_of_nonneg hr]
      _ ≤ 1 * 1 := mul_le_mul hr' (hComp.trans (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
        (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hf : f = fun q => Complex.exp (L q) := funext fun q => congrArg Complex.exp (hL q).symm
  rw [hf]
  have hSmooth := (firstIntegration_phase_isGevreyTwo L hRe).1
  refine ⟨hSmooth, fun q a b => ?_⟩
  refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hSmooth.contDiffOn q (mem_univ q) a b).trans ?_
  refine (firstIntegration_phase_iteratedFDeriv_bound L hRe (a + b) q).trans ?_
  calc
    _ ≤ (1 : ℝ) := pow_le_one₀ (norm_nonneg _) hNorm
    _ ≤ _ := by
      simp only [one_pow, mul_one, one_mul]
      exact one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (a + b))

/-- The folded same-input mark with the actual receiving-shell dressing
has factorial-square jets. The cell phase costs only the common jet
constant, and the cubic sine remainder pays the squared birth radius
and one factor of the receiving-to-birth radius ratio. -/
theorem preparedParentFoldedProjection_receiving :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (k l : ℕ), 1 ≤ k → k ≤ l → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ∀ (c v₀ v₁ : ℂ),
        let r := radius l
        let F := fun q : Momentum => ((r⁻¹ : ℝ) : ℂ) * dressed l z (r • q) *
          preparedParentFoldedProjectionSymbol c v₀ v₁ (r • q)
        ContDiff ℝ ∞ F ∧
          ∀ q, InnerDefectJetBound F q
            (A * (radius k ^ 2 * (r / radius k)) *
              (‖v₀ + v₁ - Complex.I * c‖ + ‖v₀ - v₁‖)) B := by
  obtain ⟨A, B, hA, hB, HP⟩ := nativeInnerDefect_projection_coordinate
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A, 2 * C, hA, by positivity, ?_⟩
  intro k l hk hkl z hz c v₀ v₁ r F
  let X := v₀ + v₁ - Complex.I * c
  let Y := v₀ - v₁
  let P (i : Fin 2) (q : Momentum) :=
    (((r ^ 3)⁻¹ : ℝ) : ℂ) * dressed l z (r • q) *
      ((nativeInnerDefect_coordinate i (r • q) -
        Real.sin (nativeInnerDefect_coordinate i (r • q)) : ℝ) : ℂ)
  let E (q : Momentum) := Complex.exp (((r * q.1 : ℝ) : ℂ) * Complex.I)
  have hr : 0 < r := innerDefect_radius_pos l
  obtain ⟨hE, HE⟩ := foldedProjection_phase_jets r hr.le
    ((innerDefect_radius_le_half (hk.trans hkl)).trans (by norm_num))
  have hP (i : Fin 2) : ContDiff ℝ ∞ (P i) ∧ ∀ q, InnerDefectJetBound (P i) q A B :=
    HP l (hk.trans hkl) z hz i
  let x : ℂ := (r ^ 2 : ℝ) * X
  let y : ℂ := (r ^ 2 : ℝ) * Y
  have he : F = fun q => E q * (x * P 0 q + y * P 1 q) := by
    funext q
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp only [F, E, x, y, X, Y, P, preparedParentFoldedProjectionSymbol,
      nativeInnerDefect_coordinate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    norm_num
    push_cast
    field_simp [hr']
  have hX : ContDiff ℝ ∞ (fun q => x * P 0 q) := contDiff_const.mul (hP 0).1
  have hY : ContDiff ℝ ∞ (fun q => y * P 1 q) := contDiff_const.mul (hP 1).1
  have hM (q : Momentum) :
      InnerDefectJetBound (fun q => x * P 0 q + y * P 1 q) q (‖x‖ * A + ‖y‖ * A) C := by
    have h := (((hP 0).2 q).const_mul (hP 0).1 x).add
      (((hP 1).2 q).const_mul (hP 1).1 y) hX hY
    exact h.mono (by positivity) hB.le le_rfl (le_max_right _ _)
  have hrl : r ≤ radius k := inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkl)
  have hrk : 0 < radius k := innerDefect_radius_pos k
  have hpow : r ^ 2 ≤ radius k ^ 2 * (r / radius k) := by
    calc
      _ ≤ radius k * r := by nlinarith only [mul_le_mul_of_nonneg_right hrl hr.le]
      _ = _ := by field_simp [hrk.ne']
  rw [he]
  refine ⟨hE.mul (hX.add hY), fun q a b => ?_⟩
  have hEj : InnerDefectJetBound E q 1 C :=
    (HE q).mono zero_le_one zero_le_one le_rfl (le_max_left _ _)
  have hj := hEj.mul isOpen_univ (mem_univ q) hE.contDiffOn (hX.add hY).contDiffOn
    zero_le_one (by positivity) hC.le (hM q)
  refine (hj a b).trans ?_
  have hNorm : ‖((r ^ 2 : ℝ) : ℂ)‖ = r ^ 2 := by simp
  dsimp only [x, y]
  rw [one_mul, norm_mul, norm_mul, hNorm]
  calc
    _ = A * r ^ 2 * (‖X‖ + ‖Y‖) * (2 * C) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

end TiltedIsing.Impl.Reference.GMT17Printed
