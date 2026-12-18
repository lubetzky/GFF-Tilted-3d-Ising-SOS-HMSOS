-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # Both free vacuum determinants on compact moving charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff

/-- The chart assumptions identify the adapted low-pass on the entire
relative momentum plane, as an equality of functions. -/
theorem physicalTorusUVOuterCutoff_eq_of_physicalChart
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (h : S2PhysicalChart F z O) :
    adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff (sourceFastSetup F z) := by
  obtain ⟨hs, _, _, _, hA, hχ⟩ := h
  funext q
  unfold adaptedInfraredCutoff
  rw [funext hχ]
  simp only [infraredScale, pow_zero, div_one, hs, map_smul]
  unfold physicalDispersionAdaptedCutoff
  rw [← hA q]
  congr 1
  apply Prod.ext <;> change _ * _ = _ / F.s₀.val <;> ring

/-- A common positive outer-scale cap makes every free normalization
factor nonzero at both native survivors, including at singular twists.
Only the shared support bound of the moving Kasteleyn family enters the
choice of cap. §5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]. -/
theorem physicalTorusUVJetFactors_of_supportBound
    (B : ℝ) (hB : 0 < B) :
    ∃ cap > 0, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (S : LastModeMovingCoordinates T G.twist) (w : LiquidHoneycombWeights)
        (O : AdaptedInfraredCutoffData),
      S.family.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant S.family.source ≤ B →
      S.family.s₀.val ≤ cap → S2PhysicalChart S.family S.member O →
      ∀ (j : Fin 2) (i : Fin G.modes), physicalTorusUVJetFactor G S O j i ≠ 0 := by
  obtain ⟨I, M, S₀, A, R, E, Q, hI, _, hS₀, _, _, hE, _, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E) * (2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  refine ⟨min S₀ (min capD capJ), lt_min hS₀ (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity)), ?_⟩
  intro T G S w O hw hsup hcap hO j i
  obtain ⟨hinv, _, hjets, _⟩ :=
    hcharts w S.family hw hsup (hcap.trans (min_le_left _ _)) S.member O hO
  have hs : O.shell.dStar = S.family.s₀ := hO.1
  have hderiv q : ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ 4 * E := by
    have h := hjets 0 q
    norm_num at h ⊢
    linarith
  have hcapD : (4*E) * (2*I)^2 * O.shell.dStar.val ≤ 1/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < (4*E) * (2*I)^2)).mp
      (hcap.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [hs]
    simpa only [mul_comm S.family.s₀.val] using h
  have hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16 := by
    have h := (le_div_iff₀ (by positivity : 0 < (1+4*I))).mp
      (hcap.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hs]
    simpa only [mul_comm S.family.s₀.val] using h
  have hparam : physicalChartParameterNorm (sourceFastSetup S.family S.member).y ≤ O.shell.dStar.val := by
    rw [hs]
    exact S.member.property.trans (mul_le_of_le_one_left S.family.s₀.property.le
      (S.family.bStar_small.trans (dressedSourceFastScale_spec S.family.source).2.2.2.2))
  have hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) :=
    hO.2.1
  exact physicalTorusUVJetFactor_ne_zero_of_reserve G S O j i
    (physicalTorusUVJetFactor_reserve_of_chartBounds G S O hp
      (physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO) hs
      I (4*E) hI (by positivity) hinv hderiv hcapD hcapJ hparam j i)

end TiltedIsing.Impl.RG.Packet3

