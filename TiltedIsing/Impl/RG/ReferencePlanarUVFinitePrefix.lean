-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarUVStep
import TiltedIsing.Impl.RG.ReferencePlanarBareQuarticDefect
import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderShellCancellation
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # Finite-prefix control of the ultraviolet quotient defect -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- At the empty band the source-free square reference action
coincides with the wrapped planar action, including the bare order. -/
theorem referencePlanar_p115_sourceFreeDefectNorm_emptyBand
    (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (M : ℕ) (h : ℤ) (hM : h ≤ M) (δ ε : ℝ) (γ : ℝ≥0∞) :
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    referencePlanar_p115_sourceFreeDefectNorm w L hL v M h 0 1 δ ε γ = 0 := by
  classical
  intro L hL v
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hv : Continuous v := (hpot R hR hR₁).continuous
  have he (r f : ℕ) (χ : Fin 0 → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
      referencePlanar_p115_defectVariation w L hL v M h 0 1 δ r 0 f χ α j = 0 := by
    have hχ : χ = (Fin.elim0 : Fin 0 → Bool) := Subsingleton.elim _ _
    subst χ
    unfold referencePlanar_p115_defectVariation
    cases r with
    | zero =>
      rw [referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources,
        referencePlanar_widthCoefficient_zeroOrder, map_zero, sub_zero,
        VectorMeasure.variation_zero, lintegral_zero_measure]
    | succ r =>
      cases r with
      | zero =>
        have H := referencePlanar_p115_sourceFree_firstOrder_eq_wrapped w R hw hR hR₁
          M h 0 (by simpa only [Nat.cast_zero, add_zero] using hM) α j
        dsimp only at H
        rw [H, sub_self, VectorMeasure.variation_zero, lintegral_zero_measure]
      | succ r =>
        let : Nonempty (Fin (r.succ.succ+0)) := ⟨⟨0, by omega⟩⟩
        rw [referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) _ _ v hv,
          referencePlanar_p115_planarEmptyBand_eq_zero_of_two_vertices (by omega) w hw,
          map_zero, sub_zero, VectorMeasure.variation_zero, lintegral_zero_measure]
  have hm (r f : ℕ) : referencePlanar_p115_inputMass (referenceUV_fermionFugacity ε h)
      (referencePlanar_p115_defectVariation w L hL v M h 0 1 δ) r 0 f = 0 := by
    unfold referencePlanar_p115_inputMass
    split_ifs <;> simp only [he, Finset.sum_const_zero, mul_zero]
  let m := referencePlanar_p115_inputMass (referenceUV_fermionFugacity ε h)
    (referencePlanar_p115_defectVariation w L hL v M h 0 1 δ)
  have hz : referenceUV_uvJointMass γ 0 m = 0 := by
    unfold referenceUV_uvJointMass
    apply ENNReal.tsum_eq_zero.mpr
    intro r
    apply ENNReal.tsum_eq_zero.mpr
    intro q
    apply ENNReal.tsum_eq_zero.mpr
    intro f
    by_cases hq : q = 0
    · simp only [hq, m, hm, mul_zero]
    · simp only [zero_pow hq, mul_zero, zero_mul]
  change referenceUV_uvNormScale h * referenceUV_uvJointMass γ 0 m = 0
  rw [hz, mul_zero]

/-- A finite ultraviolet prefix of the actual square reference
defect has at most geometric amplification in its cutoff length.
The spatial finite-size factor has the same exponent at every step. -/
theorem referencePlanar_p115_sourceFree_uvFinitePrefix_le
    (w : ℝ) (hw : 0 < w) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ ε > 0, ∃ δ > 0, ∃ γ₀ > 0, ∃ C ≥ 0, ∃ c > 0,
    ∀ (R : ℝ) (hR : 0 < R) (_hR₁ : 1 ≤ R) (_hL₁ : 1 ≤ w*R)
    (M : ℕ) (N : ℕ) (h : ℤ) (_hh : 0 ≤ h) (_hM : h+(N : ℤ) ≤ M)
    (_hstop : cstar ≤ w*R) (γ : ℝ) (_hγ : 0 ≤ γ) (_hγ₀ : γ ≤ γ₀),
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    referencePlanar_p115_sourceFreeDefectNorm w L hL v M h N 1 δ ε (ENNReal.ofReal γ) ≤
      (10 : ℝ≥0∞)^N * ENNReal.ofReal (C * Real.exp (-c * √L)) := by
  obtain ⟨ε,hε,δ,hδ,γ₀,hγ₀,C,hC,c,hc,H⟩ := referencePlanar_p115_sourceFree_uvStep_le w hw cstar hcstar
  refine ⟨ε,hε,δ,hδ,γ₀,hγ₀,C,hC,c,hc,?_⟩
  intro R hR hR₁ hL₁ M N
  induction N with
  | zero =>
    intro h hh hM hstop γ hγ hγ₀' L hL v
    rw [referencePlanar_p115_sourceFreeDefectNorm_emptyBand w R hw hR hR₁ M h
      (by simpa only [Nat.cast_zero, add_zero] using hM) δ ε (ENNReal.ofReal γ)]
    exact zero_le
  | succ N ih =>
    intro h hh hM hstop γ hγ hγ₀' L hL v
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
    have hh' : 1 ≤ h+1 := by omega
    have hM' : h+1+(N : ℤ) ≤ M := by push_cast at hM; omega
    have hstop' : cstar ≤ L*(2 : ℝ)^(h+1) :=
      hstop.trans (le_mul_of_one_le_right hL.le (one_le_zpow₀ (by norm_num) (by omega)))
    have hs := H R hR hR₁ hL₁ M (h+1) hh' N hM' hstop' γ hγ hγ₀'
    dsimp only at hs
    rw [add_sub_cancel_right, Nat.add_comm 1 N] at hs
    refine hs.trans ((add_le_add (mul_le_mul' le_rfl
      (ih (h+1) (by omega) hM' hstop γ hγ hγ₀')) le_rfl).trans ?_)
    let e := ENNReal.ofReal (C * Real.exp (-c * √L))
    have hten : 1 ≤ (10 : ℝ≥0∞)^N := one_le_pow_of_one_le' (by norm_num) _
    calc
      _ ≤ 9 * (10^N * e) + 10^N * e :=
        add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul' hten (le_rfl (a := e)))
      _ = _ := by
        change _ = (10 : ℝ≥0∞)^(N+1) * e
        rw [← add_one_mul, pow_succ, show (9 : ℝ≥0∞) + 1 = 10 by norm_num]
        ac_rfl

end TiltedIsing.Impl.RG
