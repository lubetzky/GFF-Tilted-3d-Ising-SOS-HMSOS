-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureFamily
import TiltedIsing.Impl.RG.SosRgTemperatureTorusTranslation
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBounds
import Mathlib.Tactic

/-! # Native SOS temperature slices with the physical marked budget -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Filter Topology
open scoped Classical ENNReal

/-- The physical budget is no greater than the ordinary fat-size cutoff
on every slice used in the marked construction. -/
theorem sosHistoryBudget_le_ordinaryCutoff {β : ℝ} (hβ : 1 ≤ β) :
    historyBudget β ≤ 2 * Real.sqrt β := by
  have hs : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  unfold historyBudget
  have hc : (⌈Real.sqrt β⌉₊ : ℝ) < Real.sqrt β + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg β)
  linarith

/-- Lower the shared size threshold to the physical marked budget and
reserve a smaller exponent for the overlapping-collection estimate. The
canonical coefficients, both ordinary envelopes and all torus data are
inherited from the native slice. -/
@[expose] noncomputable def sosRgSlice_withMarkedBudget (D : RGAdmissible (ℝ × ℝ))
    (hc : 1 / 16 ≤ D.c₀) (hcap : ∀ β ∈ D.betaRange, historyBudget β ≤ D.fatSize β) :
    RGAdmissible (ℝ × ℝ) where
  __ := D
  c₀ := 1/16
  c₀_pos := by norm_num
  fatSize := historyBudget
  fatSize_lower := by
    intro β _
    have hs := Real.sqrt_nonneg β
    exact (show (1 / 16 : ℝ) * Real.sqrt β ≤ Real.sqrt β by linarith).trans
      (Nat.le_ceil _)
  planar_thin_envelope := by
    intro β hb ξ hξ P
    refine (D.planar_thin_envelope β hb ξ hξ P).trans (Real.exp_le_exp.mpr ?_)
    gcongr
    exact Real.rpow_nonneg (D.beta_positive β hb).le _
  torus_thin_envelope := by
    intro β hb ξ hξ T hT P
    refine (D.torus_thin_envelope β hb ξ hξ T hT P).trans (Real.exp_le_exp.mpr ?_)
    gcongr
    exact Real.rpow_nonneg (D.beta_positive β hb).le _
  planar_fat_size := fun β hb ξ hξ P h => (hcap β hb).trans (D.planar_fat_size β hb ξ hξ P h)
  torus_fat_size := fun β hb ξ hξ T hT P h => (hcap β hb).trans (D.torus_fat_size β hb ξ hξ T hT P h)

/-- Native SOS admissibility with the physical marked budget. The extra
cutoff floor allows the marked geometry bounds to use the same tori as
the native coefficients. -/
theorem sosRgMarkedTemperatureFamily_exists (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (floor : ℝ → ℕ) :
    ∃ F : TemperatureIndexedFamily (ℝ × ℝ), F.parameterRange = K ∧
    ∃ cutoff : ℝ → ℕ, ∀ᶠ β : ℝ in atTop,
      (F.slice β).betaRange = {β} ∧
      (F.slice β).tori = sosRgTemperatureTori K β (cutoff β) ∧
      (F.slice β).diagonalTori = sosRgTemperatureDiagonalTori K β (cutoff β) ∧
      floor β ≤ cutoff β ∧ (F.slice β).c₀ = 1/16 ∧ (F.slice β).C₀ = 20736 ∧
      (F.slice β).fatSize β = historyBudget β ∧ (F.slice β).fatRadius β = historyRadius β ∧
      (∀ θ P, (F.slice β).planarCoefficient β θ P = (sosRGPlanarParts β P).1.toReal) ∧
      ∀ (ht : (F.slice β).tori = sosRgTemperatureTori K β (cutoff β))
        θ T (hT : T ∈ (F.slice β).tori) P,
        (F.slice β).torusCoefficient β θ T hT P =
          (sosRgTemperatureTorusParts K hK β (cutoff β) T (ht ▸ hT) P).1.toReal := by
  obtain ⟨Cp, hCp, hp⟩ := sosRgTemperaturePlanarParts_bounds
  obtain ⟨Ct, hCt, ht⟩ := sosRgTemperatureTorusParts_bounds
  obtain ⟨ηp, ep, hηp, hep, hpg⟩ := sosRgTemperaturePlanarFatFields
  obtain ⟨ηt, et, hηt, het, htg⟩ := sosRgTemperatureTorusFatFields K hK
  obtain ⟨C, _, hshape⟩ := sosRgTemperatureTori_bounded K hK
  obtain ⟨cstar, hcstar, hbulk⟩ := sosRgTemperatureCommonBulk K hK
  let ε (β : ℝ) := max (max (ηp β) (ep β))
    (max (max (ηt β) (et β)) (max (Cp * Real.exp (-β/64)) (Ct * Real.exp (-β/64))))
  have hrate : Tendsto (fun β : ℝ => Real.exp (-β/64)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 64))
  have hpRate : Tendsto (fun β : ℝ => Cp * Real.exp (-β/64)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrate.const_mul Cp
  have htRate : Tendsto (fun β : ℝ => Ct * Real.exp (-β/64)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrate.const_mul Ct
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, max_self] using (hηp.max hep).max ((hηt.max het).max (hpRate.max htRate))
  have hRlim : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  let good (β : ℝ) (cutoff : ℕ) (D : RGAdmissible (ℝ × ℝ)) :=
    D.parameterRange = K ∧
      D.shapeConstant = max 1 C ∧ D.cstar = cstar ∧ D.c₀ = 1/16 ∧ D.C₀ = 20736 ∧
      D.epsilon β = ε β ∧ D.fatRadius β = historyRadius β ∧
      D.betaRange = {β} ∧ D.tori = sosRgTemperatureTori K β cutoff ∧
      D.diagonalTori = sosRgTemperatureDiagonalTori K β cutoff ∧
      floor β ≤ cutoff ∧ D.fatSize β = historyBudget β ∧
      (∀ θ P, D.planarCoefficient β θ P = (sosRGPlanarParts β P).1.toReal) ∧
      (∀ (ht : D.tori = sosRgTemperatureTori K β cutoff)
        θ T (hT : T ∈ D.tori) P, D.torusCoefficient β θ T hT P =
        (sosRgTemperatureTorusParts K hK β cutoff T (ht ▸ hT) P).1.toReal)
  have hgood : ∀ᶠ β : ℝ in atTop, ∃ cutoff D, good β cutoff D := by
    filter_upwards [hp, ht, hpg, htg, tendsto_atTop.1 hRlim 2, eventually_ge_atTop (1 : ℝ)]
      with β hp ht hpg htg hR hβ
    have hβpos : 0 < β := zero_lt_one.trans_le hβ
    obtain ⟨hηpβ, hrp, hpg, hpc⟩ := hpg
    obtain ⟨hηtβ, hrt, Ng, htg⟩ := htg
    obtain ⟨Nt, htrans⟩ := sosRgTemperatureTorusParts_translation K hK β
    let N := max (max Ng Nt) (floor β)
    have hNg : Ng ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hNt : Nt ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hpε : ηp β ≤ ε β := (le_max_left _ _).trans (le_max_left _ _)
    have hpcε : ep β ≤ ε β := (le_max_right _ _).trans (le_max_left _ _)
    have htε : ηt β ≤ ε β :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have htcε : et β ≤ ε β :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hpEnv : Cp * Real.exp (-β/64) ≤ ε β :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have htEnv : Ct * Real.exp (-β/64) ≤ ε β :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hε : 0 < ε β := hηpβ.trans_le hpε
    have htorus := htg N hNg
    let D := sosRgTemperatureSlice_of_nativeFields K hK β hβpos hR N
      (max 1 C) cstar (le_max_left _ _) hcstar
      (fun T hT => (hshape β N T hT).trans (le_max_right _ _)) ε hε hεlim
      (fun P => ⟨(hp P).1, (hp P).2.1, (hp P).2.2.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpEnv (Nat.cast_nonneg _)))⟩)
      (fun T hT P => by
        have h := ht K hK N T hT P
        exact ⟨h.1, h.2.1, h.2.2.trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htEnv (Nat.cast_nonneg _)))⟩)
      (fun P hP => by
        obtain ⟨hs, hg⟩ := hpg P hP
        exact ⟨hs.le, hg.1, hg.2.mono_error hpε⟩)
      (fun root m => (hpc root m).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpcε (Nat.cast_nonneg _))))
      (fun T hT P hP => by
        obtain ⟨hs, hg⟩ := (htorus T hT).1 P hP
        exact ⟨hs.le, rgIsFatTorusPattern_mono_epsilon T P _ _ _ htε hg⟩)
      (fun T hT root m => ((htorus T hT).2 root m).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (add_le_add htcε (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
          (Nat.cast_nonneg _))))
      (hbulk β N)
      (fun T hT P Q h =>
        congrArg (fun p : ENNReal × ENNReal × ENNReal => p.1.toReal)
          (htrans N hNt T hT P Q h))
    let M := sosRgSlice_withMarkedBudget D (by change (1/16 : ℝ) ≤ 1/4; norm_num)
      (fun b hb => by
        have he : b = β := hb
        subst b
        exact sosHistoryBudget_le_ordinaryCutoff hβ)
    exact ⟨N, M, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_max_right _ _, rfl,
      fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨βref, Nref, fallback, href⟩ := hgood.exists
  let active (β : ℝ) := ∃ cutoff D, good β cutoff D
  let cutoff (β : ℝ) := if h : active β then Classical.choose h else 0
  let slice (β : ℝ) : RGAdmissible (ℝ × ℝ) :=
    if h : active β then Classical.choose (Classical.choose_spec h) else fallback
  have hslice {β : ℝ} (h : active β) : good β (cutoff β) (slice β) := by
    simpa only [cutoff, slice, dite_eq_left h] using
      Classical.choose_spec (Classical.choose_spec h)
  let F : TemperatureIndexedFamily (ℝ × ℝ) := {
    slice := slice
    parameterRange := K
    parameterRange_eq := fun β => by
      by_cases h : active β
      · exact (hslice h).1
      · simp only [slice, dite_eq_right h]
        exact href.1
    shapeConstant := max (max 1 C) fallback.shapeConstant
    shapeConstant_bound := fun β _ => by
      by_cases h : active β
      · rw [(hslice h).2.1]
        exact le_max_left _ _
      · simpa only [slice, dite_eq_right h] using le_max_right (max 1 C) fallback.shapeConstant
    cstar := min cstar fallback.cstar
    cstar_pos := lt_min hcstar fallback.cstar_pos
    cstar_bound := fun β _ => by
      by_cases h : active β
      · rw [(hslice h).2.2.1]
        exact min_le_left _ _
      · simpa only [slice, dite_eq_right h] using min_le_right cstar fallback.cstar
    c₀ := min (1/16) fallback.c₀
    c₀_pos := lt_min (by norm_num) fallback.c₀_pos
    c₀_bound := fun β _ => by
      by_cases h : active β
      · rw [(hslice h).2.2.2.1]
        exact min_le_left _ _
      · simpa only [slice, dite_eq_right h] using min_le_right (1/16) fallback.c₀
    C₀ := max 20736 fallback.C₀
    C₀_bound := fun β _ => by
      by_cases h : active β
      · rw [(hslice h).2.2.2.2.1]
        exact le_max_left _ _
      · simpa only [slice, dite_eq_right h] using le_max_right 20736 fallback.C₀
    epsilon_tendsto_zero := hεlim.congr' (by
      filter_upwards [hgood] with β h
      exact (hslice h).2.2.2.2.2.1.symm)
    fatRadius_tendsto_top := hRlim.congr' (by
      filter_upwards [hgood] with β h
      exact (hslice h).2.2.2.2.2.2.1.symm)
  }
  refine ⟨F, rfl, cutoff, ?_⟩
  filter_upwards [hgood] with β h
  obtain ⟨_, _, _, hc, hC, _, hR, hb, hT, hd, hf, hB, hp, ht⟩ := hslice h
  exact ⟨hb, hT, hd, hf, hc, hC, hB, hR, hp, ht⟩

end TiltedIsing.Impl.RG
