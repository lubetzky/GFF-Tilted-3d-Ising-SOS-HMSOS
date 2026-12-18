-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentMemory
public import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentTaylorLine
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellJets
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedJets
import TiltedIsing.Impl.Reference.GMT17NativeInnerDefectMultiplier
import Mathlib.Tactic

/-! # The positive-shell Taylor line mark in the common cell coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ContDiff

/-- The folded Taylor minus sine multiplier. The two lines share the
black-white offset and the cell Jacobian. -/
@[expose] noncomputable def printedFoldedLineDefect (k : ℕ) (z : ℂ) (w : Fin 2)
    (q : (ℝ × ℝ)) : ℂ :=
  let p := -chartCellMomentum q
  Complex.exp ((p.1 : ℂ) * Complex.I) / 2 * taylorMinusSine k z (w == 0) p

/-- Replacing the actual folded sine line by the folded Taylor line
inserts the defect with its Taylor-minus-sine orientation. -/
theorem printedFoldedLineDefect_add (k : ℕ) (hk : 1 ≤ k) (z : ℂ) (w : Fin 2)
    (q : (ℝ × ℝ)) :
    let p := -chartCellMomentum q
    chartCellMultiplier k z w q + printedFoldedLineDefect k z w q =
      Complex.exp ((p.1 : ℂ) * Complex.I) / 2 * taylorLine k z (w == 0) p := by
  intro p
  have h := preparedParent_foldedLine_sub k hk z w q
  dsimp only at h
  unfold printedFoldedLineDefect
  change _ + _ = _
  linear_combination h

/-- The folded line after insertion is the actual physical Taylor
multiplier in the common momentum, with the chirality phase,
dilation and black-white offset displayed. -/
theorem printedFoldedLineDefect_add_eq_physical
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z z : ℝ) (hZ : Z ≠ 0)
    (w : Fin 2) (q : (ℝ × ℝ)) :
    let A := physicalNativeShellChart D
    let c := 3 * D.shell.dStar.val / Real.pi
    let p := -chartCellMomentum q
    let p' := A.A.symm (c • p)
    let a := (if w = 0 then Complex.I else -Complex.I) * (c : ℂ)
    chartCellMultiplier (j + 1) (z : ℂ) w q + printedFoldedLineDefect (j + 1) (z : ℂ) w q =
      (Complex.exp ((p.1 : ℂ) * Complex.I) / 2) *
        (a * criticalAbsorbedShell (criticalHalfCutoff A) j Z z true w p') := by
  intro A c p p' a
  exact (printedFoldedLineDefect_add (j + 1) (Nat.succ_pos j) z w q).trans
    (congrArg ((Complex.exp ((p.1 : ℂ) * Complex.I) / 2) * ·)
      (preparedParentTaylorNativeLine_eq D j Z z hZ w p).symm)

private theorem foldedLineDefect_rescaled_eq (D : InfraredShellData) (k : ℕ) (z : ℂ) (w : Fin 2) :
    let r := radius k
    let s := infraredScale D k
    let G := fun q => ((r : ℂ) ^ 2)⁻¹ * printedFoldedLineDefect k z w q
    let F := fun q => ((r⁻¹ : ℝ) : ℂ) * taylorMinusSine k z (w == 0) (r • q)
    shellRescaledMultiplier G s = fun q => ((D.dStar.val / 2 : ℝ) : ℂ) *
      (Complex.exp (chartRescaledPhaseMap D k q) * F (chartRescaledPhysicalMap D q)) := by
  intro r s G F
  funext q
  have hr : 0 < r := innerDefect_radius_pos k
  have hs : s = D.dStar.val * r := by unfold s r infraredScale radius; ring
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold shellRescaledMultiplier
  dsimp only [G, F, printedFoldedLineDefect]
  rw [chartRescaledPhaseMap_apply, show -chartCellMomentum (s • q) =
    r • chartRescaledPhysicalMap D q from chartRescaledPhysicalMap_scale D k q,
    hs, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hr']
  simp only [r, mul_comm Complex.I]
  ring

/-- On one fixed auxiliary shell datum the actual folded defect has the
two-power gain in the full rescaled Gevrey bound. The common space
variables include the black-white phase, and the defect uses the same
prescribed ratio as the line it replaces. -/
theorem printedFoldedLineDefect_rescaled_jets (D : InfraredShellData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w : Fin 2,
        let r := radius k
        let s := infraredScale D k
        let G := fun q => ((r : ℂ) ^ 2)⁻¹ * printedFoldedLineDefect k z w q
        ContDiff ℝ ∞ G ∧ ShellRescaledGevreyJets G s A B := by
  obtain ⟨A₀, B₀, hA₀, hB₀, HF⟩ := nativeInnerDefect_rescaledGevrey
  obtain ⟨P, hP, HP⟩ := chartRescaledPhase_gevrey D
  let L := chartRescaledPhysicalMap D
  let B := max P ((2 * B₀) * max ‖L‖ 1)
  have hB : 0 < B := hP.trans_le (le_max_left _ _)
  have hD := D.dStar.property
  refine ⟨(D.dStar.val / 2) * A₀, 2 * B, by positivity, by positivity, ?_⟩
  intro k hk z hz w r s G
  let F := fun q => ((r⁻¹ : ℝ) : ℂ) * taylorMinusSine k z (w == 0) (r • q)
  obtain ⟨hF, hFJ⟩ := HF k hk z hz (w == 0)
  have hFder := printedMixedJets_iteratedFDeriv_le hF hA₀.le hB₀.le hFJ
  have hComp : ContDiff ℝ ∞ (F ∘ L) := hF.comp L.contDiff
  have hPsm : ContDiff ℝ ∞ (fun q => Complex.exp (chartRescaledPhaseMap D k q)) :=
    (firstIntegration_phase_isGevreyTwo
      (chartRescaledPhaseMap D k) (chartRescaledPhaseMap_re D k)).1
  let c : ℂ := ((D.dStar.val / 2 : ℝ) : ℂ)
  have hEq : shellRescaledMultiplier G s = fun q =>
      c * (Complex.exp (chartRescaledPhaseMap D k q) * (F ∘ L) q) :=
    foldedLineDefect_rescaled_eq D k z w
  have hs : 0 < s := div_pos hD (by positivity)
  have hGs : ContDiff ℝ ∞ G := by
    have he : G = fun q => (s : ℂ)⁻¹ * shellRescaledMultiplier G s (s⁻¹ • q) := by
      funext q
      unfold shellRescaledMultiplier
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, inv_mul_cancel_left₀]
      exact Complex.ofReal_ne_zero.mpr hs.ne'
    rw [he, hEq]
    exact contDiff_const.mul ((contDiff_const.mul (hPsm.mul hComp)).comp
      (contDiff_id.const_smul _))
  refine ⟨hGs, fun q a b => ?_⟩
  rw [hEq, shellMultiPartial_const_mul (hPsm.mul hComp) c a b q, norm_mul]
  have hcn : ‖c‖ = D.dStar.val / 2 := Complex.norm_of_nonneg (by positivity)
  rw [hcn]
  have hCompJ (a b : ℕ) :
      ‖shellMultiPartial (F ∘ L) (a, b) q‖ ≤
        A₀ * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hComp.contDiffOn q (Set.mem_univ q) a b).trans ?_
    have hder := ContinuousLinearMap.iteratedFDeriv_comp_right
      (f := F) (i := a + b) L (hF.of_le (by simp)) q
      (show ((a + b : ℕ) : ℕ∞ω) ≤ ((a + b : ℕ) : ℕ∞ω) by rfl)
    rw [hder]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ (A₀ * (2 * B₀) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) * (max ‖L‖ 1) ^ (a + b) :=
        mul_le_mul (hFder (L q) (a + b)) (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
          (by positivity) (by positivity)
      _ = A₀ * ((2 * B₀) * max ‖L‖ 1) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by rw [mul_pow]; ring
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _
  have hPJ (a b : ℕ) :
      ‖shellMultiPartial (fun q => Complex.exp (chartRescaledPhaseMap D k q)) (a, b) q‖ ≤
        1 * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    rw [one_mul]
    refine (HP k q a b).trans ?_
    gcongr
    exact le_max_left _ _
  have H := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ
    hPsm.contDiffOn hComp.contDiffOn q (Set.mem_univ q) 1 A₀ B zero_le_one hA₀.le hB.le hPJ hCompJ a b
  exact (mul_le_mul_of_nonneg_left H (show 0 ≤ D.dStar.val / 2 by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Printed
