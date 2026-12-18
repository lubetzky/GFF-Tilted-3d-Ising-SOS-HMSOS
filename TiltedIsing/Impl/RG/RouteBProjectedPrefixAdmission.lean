-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPrefixSourcePrice
public import TiltedIsing.Impl.RG.RouteBPhysicalEndpointReserve
public import TiltedIsing.Impl.RG.RouteBProjectedPredecessors
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
import TiltedIsing.Impl.RG.RouteBSourceEndpoints
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation

/-! # Admission of a finite physical prefix in scaled source units -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

/-- Ordinary admission at a given depth extends to the sourced prefix
after a positive rescaling of its initial endpoint and running contacts. -/
theorem packet8RouteBProjected_scaledPrefix_of_ordinaryAdmission
    {F : Family} {β x y d : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hβ hx w d) (J : ℕ)
    {a K : P188.Pos} {σ : ℝ≥0}
    (hCorrected : P188.Corrected T a ⟨1, one_pos⟩ K σ) (hσ : 0 < σ)
    {k b c₁ cΓ δ : ℝ} (hk : 0 ≤ k) (hb : 0 < b)
    (hs : infraredScale T.native.shell 0 ≤ 1)
    (ha : 12 * k * Real.sqrt (infraredScale T.native.shell 0) ≤ a.val)
    (hDegree : b * Real.sqrt (infraredScale T.native.shell 0) ≤ 1)
    (hOrd : (packet8NativeRunYPhysical T).withoutSources.Admissible k b 1 1 1 1 c₁ cΓ 1 δ 0 J) :
    ∃ t : ℝ, 0 < t ∧
      ((packet8NativeRunYPhysical T).routeBScale t).Admissible k b 1 1 1 1 c₁ cΓ 1 δ 0 J := by
  let X := packet8NativeRunYPhysical T
  obtain ⟨R, hR, hEndpoint⟩ := packet8RouteBPhysical_scaledEndpointMass_of_corrected
    T hCorrected hσ hk hb one_pos one_pos hs ha hDegree
  obtain ⟨B, _, hContact⟩ := packet8RouteBPhysical_sourcePrice_through_depth T J
  let M := max 1 B
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  let t := min R (1 / M)
  have ht : 0 < t := lt_min hR (one_div_pos.mpr hM)
  have hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource :=
    fun shift e n legs positions =>
      packet8NativeCorrectedSource_translate_intrinsic T e n legs positions shift
  obtain ⟨_, hLaw, hSym, hTrans⟩ :=
    packet8NativeRunY_initialAdmissibilityLaws_of_P188_and_covariant
      T a.property one_pos K.property hCorrected hCov
  obtain ⟨hLaw', hSym', hTrans'⟩ := routeBSourceEndpoint_laws (t : ℂ)
    hLaw hSym hTrans
  obtain ⟨hZero, hMass, _, _, _, _, hTable⟩ := hOrd
  refine ⟨t, ht, hZero, hMass, hLaw', hSym', hTrans', hEndpoint t ht (min_le_left ..), ?_⟩
  intro j hj
  obtain ⟨hQuartic, hRatio, hOut, _, hPair⟩ := hTable j hj
  refine ⟨hQuartic, hRatio, hOut, ?_, hPair⟩
  intro e v u
  simp only [zero_mul, Real.rpow_zero, mul_one]
  change ‖(t : ℂ) * X.source j e v u‖ ≤ 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left ((hContact j hj e v u).trans (le_max_right ..)) ht.le).trans
    ((le_div_iff₀ hM).mp (min_le_right ..))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
