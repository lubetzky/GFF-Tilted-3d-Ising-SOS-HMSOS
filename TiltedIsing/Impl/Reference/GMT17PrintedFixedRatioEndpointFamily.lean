-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTop
import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedEndpointFlow
import Mathlib.Tactic

/-! # Uniform joined admission of the printed bare endpoint -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem chartPhysicalBare_kernel_zero_of_degree_lt_four (a : ℝ) {n : ℕ}
    (hn : 2 ≤ n) (hm : n < 4) (α : Fin n → Fin 4) (x : Fin n → Position) :
    (chartPhysicalBare a).kernel n α x = 0 := by
  rw [← RenormalizedQuasiparticleInteraction.toJetKernel_zeroJets _ _ hn,
    chartPhysicalBare_toJetKernel]
  have he : n = 2 ∨ n = 3 := by omega
  rcases he with rfl | rfl
  · rw [chartCellBare_value a 0]
    simp [chartBareGeometry]
  · exact (chartCellBare a).support 3 _ (fun h => (by decide : ¬ Even 3) h.2.1) x

private theorem chartPhysicalBare_endpointNorm_mono_scale
    (a : ℝ) (ε : ConditionalRGDegreeParameter)
    (s S κ : {x : ℝ // 0 < x}) (hs : s.val ≤ S.val) :
    conditionalRGInfraredEndpointNorm ε s κ (chartPhysicalBare a).kernel ≤
      conditionalRGInfraredEndpointNorm ε S κ (chartPhysicalBare a).kernel := by
  have hbound := conditionalRGInfraredEndpointNorm_le_of_termwise ε ε s S κ κ
    (chartPhysicalBare a).kernel 1
  rw [one_mul] at hbound
  refine hbound fun n hn α x => ?_
  simp only [one_mul]
  by_cases hm : n < 4
  · simp only [chartPhysicalBare_kernel_zero_of_degree_lt_four a hn hm, norm_zero,
      zero_mul, ENNReal.ofReal_zero, mul_zero]
    exact le_rfl
  have hexp : 0 ≤ (n : ℝ) / 2 - 2 := by
    have h : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  have hscale : s.val ^ ((n : ℝ) / 2 - 2) ≤ S.val ^ ((n : ℝ) / 2 - 2) :=
    Real.rpow_le_rpow s.property.le hs hexp
  have hd := conditionalRGTupleDiameter_nonneg x
  have hmoment : (1 + s.val * conditionalRGTupleDiameter x) ^ 2 ≤
      (1 + S.val * conditionalRGTupleDiameter x) ^ 2 :=
    pow_le_pow_left₀ (by positivity [s.property])
      (add_le_add_right (mul_le_mul_of_nonneg_right hs hd) 1) 2
  have htree : Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x) ≤
      Real.exp (2 * κ.val * conditionalRGPositionTreeLength S.val x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (conditionalRGPositionTreeLength_mono hs x)
      (by positivity [κ.property]))
  gcongr
  · exact Real.rpow_nonneg ε.property.1.le _
  · exact hscale

/-- A scale ceiling and upper caps on the joined norm parameters suffice
for a single bare admission radius and slope bound. Degrees below
four vanish, so no lower bound on the member's scale enters the radius. -/
theorem chartTwoStartUnit_bare_joinedBound_of_scaleCeiling
    (S : {x : ℝ // 0 < x}) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (D : InfraredShellData), D.dStar.val ≤ S.val →
        ∀ (Q : JetKernelTreeNormParameters), Q.κ ≤ κ → Q.ρ ≤ b →
          Q.s = infraredScale D 0 → ∀ a : ℝ, |a| < r →
          (chartPhysicalBare a).fermiPoint = (chartTwoStartUnitCandidate D).p ∧
          wickJoinedNormAt (chartCellBare a) Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (C * |a|) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let δ : ConditionalRGDegreeParameter :=
    ⟨(2 * b)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hbδ : b ≤ δ.val⁻¹ := by
    change b ≤ ((2 * b)⁻¹)⁻¹
    rw [inv_inv]
    linarith
  obtain ⟨r, C, hr, hC, hBare⟩ := chartPhysicalBare_admitted δ S (κ / Real.sqrt 2)
    (by positivity)
  have hθ : (⟨Real.sqrt 2 * (κ / Real.sqrt 2), by positivity⟩ : {r : ℝ // 0 < r}) =
      ⟨κ, hκ⟩ := by
    apply Subtype.ext
    dsimp only
    field_simp
  refine ⟨r, C, hr, hC, ?_⟩
  intro D hD Q hQκ hQρ hQs a ha
  refine ⟨rfl, (wickJoinedNormAt_mono_rate (chartCellBare a) hQκ Q.ρ Q.s Q.scale_pos.le).trans ?_⟩
  rw [← chartPhysicalBare_toJetKernel, hQs, show infraredScale D 0 = D.dStar.val by simp [infraredScale]]
  have h := (hBare a ha).2.2
  rw [hθ] at h
  exact (wickJoinedNormAt_toJetKernel_le_endpointNorm (chartPhysicalBare a)
    δ D.dStar ⟨κ, hκ⟩ Q.ρ Q.rho_pos.le (hQρ.trans hbδ)).trans
    ((chartPhysicalBare_endpointNorm_mono_scale a δ D.dStar S ⟨κ, hκ⟩ hD).trans h)

end TiltedIsing.Impl.Reference.GMT17Native
