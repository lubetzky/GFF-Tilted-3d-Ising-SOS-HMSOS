-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineEndpointSeed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import Mathlib.Tactic

/-! # Joined-weight seed for the two physical sine endpoint addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The joined mass satisfies the triangle inequality on kernel sums. -/
theorem wickJoinedNormAt_add_le {p} (K J : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (K.add J) κ b s ≤ wickJoinedNormAt K κ b s + wickJoinedNormAt J κ b s := by
  unfold wickJoinedNormAt
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← mul_add, ← ENNReal.tsum_add]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro z
  rw [← mul_add]
  change _ * ‖K.value _ a z.val + J.value _ a z.val‖ₑ ≤ _
  exact mul_le_mul_right (enorm_add_le (K.value _ a z.val) (J.value _ a z.val)) _

/-- Changing the sign of a kernel preserves its joined mass. -/
theorem wickJoinedNormAt_neg {p} (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (K.smul (-1)) κ b s = wickJoinedNormAt K κ b s := by
  simp [wickJoinedNormAt, JetKernel.smul]

/-- On quadratic and quartic rows the spatial cover has exactly the
diameter cost. Thus any kernel supported in these degrees can use the
ordinary bound in the joined mass, with no change of rate. -/
theorem wickJoinedNormAt_le_normAt_of_degree_le_four {p} (K : JetKernel p) (κ b s : ℝ)
    (hs : 0 ≤ s) (hK : ∀ n : ℕ, 4 < n → ∀ a x, K.value n a x = 0) :
    wickJoinedNormAt K κ b s ≤ K.normAt κ b s := by
  unfold wickJoinedNormAt JetKernel.normAt JetKernel.degreeNorm
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← mul_assoc]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
  apply ENNReal.tsum_le_tsum
  intro z
  simp only [add_zero]
  by_cases hn : n + 2 ≤ 4
  · rw [wickSpatialLength_sites_eq_of_degree_le_four hn s hs, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
    exact le_rfl
  · rw [hK _ (by omega), enorm_zero, mul_zero]
    exact bot_le

private theorem sineEmbed_support_degree_le_four (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (v : JetLocalCoefficients) (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) : (D.embed k v).value n a x = 0 := by
  unfold KernelChart.embed
  rw [hD]
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  simp [JetKernel.localize, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
    JetKernel.add, JetKernel.finSum, JetKernel.smul, h2, h4,
    fun w e => sineSlope_value_eq_zero_of_ne_two D.p w e h2 a x]

private theorem wickJoinedNormAt_transport {p p' : Fin 2 → ℝ × ℝ}
    (h : p = p') (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (h ▸ K : JetKernel p') κ b s = wickJoinedNormAt K κ b s := by
  cases h
  rfl

/-- Both actual sine endpoint addresses have an absolute joined-weight
budget. The raw endpoint uses the spanning-tree weight. Its
embedded local part uses the two- and four-leg comparison, which is
uniform in the endpoint at the fixed initial scale. -/
theorem KernelChart.sineInitialRoots_joinedMass_of_endpoint
    (D : KernelChart) (hD : D.loc = .sine)
    (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ConditionalRGDegreeParameter), b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
        conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
        let V : JetKernel D.p := hp ▸ W.toJetKernel
        let R := D.initialRoots V
        (∑' i, wickJoinedNormAt (R.term i) κ.val b (infraredScale D.shell 0)) ≤
          ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, hseed⟩ := D.sineInitialInput_mass_of_endpoint hD κ b hb
  refine ⟨1 + 2 * C, by linarith, ?_⟩
  intro ε hbε W hp δ hδ hW V R
  let s := infraredScale D.shell 0
  let H : Hist 0 := fun _ => (0, 0)
  let L := D.embed 0 (V.localReadout s)
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hs₀ : s = D.shell.dStar.val := by simp [s, infraredScale]
  have hV : wickJoinedNormAt V κ.val b s ≤ ENNReal.ofReal δ := by
    have he : wickJoinedNormAt V κ.val b s = wickJoinedNormAt W.toJetKernel κ.val b s :=
      wickJoinedNormAt_transport hp W.toJetKernel _ _ _
    rw [he, hs₀]
    exact (wickJoinedNormAt_toJetKernel_le_endpointNorm W ε D.shell.dStar κ b (by linarith) hbε).trans hW
  have hnorm := hseed ε hbε W hp δ hδ hW H rfl
  have hL : L.normAt κ.val b s ≤ ENNReal.ofReal (C * δ) := by
    let i : (D.rootInput H R).Ix := Sum.inr false
    have hi : (D.rootInput H R).term i = L := by
      change ((R.term false).normalize (1 + KernelChart.z H)) = L
      apply JetKernel.ext_value
      funext n a x
      simp [R, KernelChart.initialRoots, JetKernel.normalize, H, KernelChart.z, L, s]
    have hm := ENNReal.le_tsum (f := fun k => ((D.rootInput H R).term k).normAt κ.val b s) i
    rw [hi] at hm
    exact hm.trans hnorm
  have hWLoc : wickJoinedNormAt L κ.val b s ≤ ENNReal.ofReal (C * δ) :=
    (wickJoinedNormAt_le_normAt_of_degree_le_four L _ _ _ hs
      (sineEmbed_support_degree_le_four D hD 0 (V.localReadout s))).trans hL
  change (∑' i : Bool, wickJoinedNormAt (if i then V.add (L.smul (-1)) else L) κ.val b s) ≤ _
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, add_comm]
  calc
    _ ≤ wickJoinedNormAt L κ.val b s +
        (wickJoinedNormAt V κ.val b s + wickJoinedNormAt L κ.val b s) := by
      apply add_le_add_right
      simpa only [wickJoinedNormAt_neg] using wickJoinedNormAt_add_le V (L.smul (-1)) κ.val b s
    _ ≤ ENNReal.ofReal (C * δ) + (ENNReal.ofReal δ + ENNReal.ofReal (C * δ)) :=
      add_le_add hWLoc (add_le_add hV hWLoc)
    _ = _ := by
      rw [← ENNReal.ofReal_add hδ (mul_nonneg hC.le hδ),
        ← ENNReal.ofReal_add (mul_nonneg hC.le hδ) (by positivity)]
      congr 1
      ring

end TiltedIsing.Impl.RG.Packet3
