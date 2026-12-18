-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceScale
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.Reference.Geometric
public import TiltedIsing.Impl.RG.RouteBPhysicalCovariance

import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceDifferenceCover
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import Mathlib.Tactic

/-! # Common endpoint reserves for the two-run comparison -/

public section

open scoped ENNReal
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Packet3

/-- The ordinary endpoint, ordinary schedule, and old shell controls are
checked at the consumer's weights. Scaling the positive-source data then
reduces both of its independent reserves. -/
theorem Item5PrescribedExpansion.routeBScale_admissible_of_admissible
    {D : KernelChart} (X : Item5PrescribedExpansion D)
    {κ b ρ A E C S Cz c₁ cΓ δ : ℝ} {J : ℕ} {ell : ℝ}
    (hEll : 0 ≤ ell) (hEll₁ : ell ≤ 1)
    (hE : ell * A ≤ E) (hC : ell * C ≤ S) (hb : 0 ≤ b)
    (hX : X.Admissible κ b ρ A Cz C c₁ cΓ 1 δ 0 J) :
    (X.routeBScale ell).Admissible κ b ρ E Cz S c₁ cΓ 1 δ 0 J := by
  obtain ⟨h₀, hOrd, hLaw, hSym, hTrans, hMass, hShell⟩ := hX
  obtain ⟨hL, hS, hT⟩ := routeBSourceEndpoint_laws (D := D) (ell : ℂ) hLaw hSym hTrans
  have hNorm : ‖(ell : ℂ)‖ = ell := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hEll]
  refine ⟨h₀, hOrd, hL, hS, hT, ?_, ?_⟩
  · have h := routeBSourceEndpoint_mass_le (κ := κ) (ρ := ρ) (ell : ℂ) (hNorm.trans_le hEll₁) X.initial hb
      (div_pos D.shell.dStar.property (by positivity) : 0 < infraredScale D.shell 0)
    refine h.trans ?_
    rw [hNorm]
    exact (mul_le_mul_right hMass (ENNReal.ofReal ell)).trans
      (by rw [← ENNReal.ofReal_mul hEll]; exact ENNReal.ofReal_le_ofReal hE)
  · intro j hj
    obtain ⟨hq, hz, ho, hS, hP⟩ := hShell j hj
    refine ⟨hq, hz, ho, fun e v w => ?_, hP⟩
    simp only [zero_mul, Real.rpow_zero, mul_one] at hS ⊢
    change ‖(ell : ℂ) * X.source j e v w‖ ≤ S
    rw [norm_mul, hNorm]
    exact (mul_le_mul_of_nonneg_left (hS e v w) hEll).trans hC

/-- A single positive source unit meets the two chosen endpoint and
running-source caps after both runs have been bounded at the wide weights. -/
theorem packet8RouteB_jointSourceReserve_of_admissible {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) {κ b ρ A E C S Cz c₁ cΓ δ : ℝ}
    (hA : 0 ≤ A) (hE : 0 < E) (hC : 0 ≤ C) (hS : 0 < S) (hb : 0 ≤ b)
    (hX : ∀ J, X.Admissible κ b ρ A Cz C c₁ cΓ 1 δ 0 J)
    (hY : ∀ J, Y.Admissible κ b ρ A Cz C c₁ cΓ 1 δ 0 J) :
    ∃ ell : ℝ, 0 < ell ∧ ell ≤ 1 ∧
      ∀ J, (X.routeBScale ell).Admissible κ b ρ E Cz S c₁ cΓ 1 δ 0 J ∧
        (Y.routeBScale ell).Admissible κ b ρ E Cz S c₁ cΓ 1 δ 0 J := by
  let ell := min 1 (min (E / (A + 1)) (S / (C + 1)))
  have hell : 0 < ell := lt_min zero_lt_one (lt_min (div_pos hE (by linarith))
    (div_pos hS (by linarith)))
  have hell₁ : ell ≤ 1 := min_le_left _ _
  have hEA : ell * A ≤ E := by
    have h := (le_div_iff₀ (by linarith : 0 < A + 1)).mp
      ((min_le_right (1 : ℝ) _).trans (min_le_left (E / (A + 1)) (S / (C + 1))))
    linarith
  have hSC : ell * C ≤ S := by
    have h := (le_div_iff₀ (by linarith : 0 < C + 1)).mp
      ((min_le_right (1 : ℝ) _).trans (min_le_right (E / (A + 1)) (S / (C + 1))))
    linarith
  exact ⟨ell, hell, hell₁, fun J => ⟨X.routeBScale_admissible_of_admissible
    hell.le hell₁ hEA hSC hb (hX J), Y.routeBScale_admissible_of_admissible
    hell.le hell₁ hEA hSC hb (hY J)⟩⟩

/-- The initial difference has a finite price from the two individual
endpoint estimates. This uses the joined norm before the comparison. -/
theorem packet8RouteB_endpointDifference_of_admissible {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) {κ b ρ Cend Cz Cs c₁ cΓ δ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hE : 0 ≤ Cend)
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0)
    (hY : Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0) :
    let s := infraredScale D.shell 0
    let k := 2 * max δ Cend
    wickJoinedNormAt (X.ordinary.add (Y.ordinary.smul (-1))) κ b s ≤ ENNReal.ofReal k ∧
    item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial)
        (Item5Expansion.positiveWords Y.initial)) κ b s ρ ≤ ENNReal.ofReal k := by
  intro s k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hbound (a : ℝ) (ha : 0 ≤ a) (hma : a ≤ max δ Cend) :
      ENNReal.ofReal a + ENNReal.ofReal a ≤ ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_add ha ha]
    exact ENNReal.ofReal_le_ofReal (by dsimp [k]; linarith)
  constructor
  · have h := wickJoinedNormAt_add_le X.ordinary (Y.ordinary.smul (-1)) κ b s
    rw [wickJoinedNormAt_neg] at h
    exact h.trans ((add_le_add hX.2.1 hY.2.1).trans (hbound δ hδ (le_max_left ..)))
  · let U := Item5Expansion.positiveWords X.initial
    let V := Item5Expansion.positiveWords Y.initial
    have h := sourceEndpoint_difference_span U V (fun _ _ _ _ => 0) κ hb hs.le ρ
    have hz (W : SourceWord → Raw) :
        item5Difference W (fun _ _ _ _ => 0) = W := by
      funext e n a x
      exact sub_zero _
    rw [hz, hz] at h
    exact h.trans ((add_le_add hX.2.2.2.2.2.1 hY.2.2.2.2.2.1).trans
      (hbound Cend hE (le_max_right ..)))

end TiltedIsing.Impl.RG.Packet3
