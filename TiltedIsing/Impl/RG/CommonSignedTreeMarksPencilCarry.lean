-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSecondShell

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchSplit
import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCarry
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # The local and propagated carry contributions to the pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The carry contributes the same local mass at every point of the
covariance pencil. Its inherited remainder contributes at most the joined
incoming mass times the irrelevant carry gain of the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The explicit local term allows the raw kernel norm to
depend on the observation scale on the sine chart. -/
theorem KernelChart.positivePencil_normMass_le_of_contractedMass
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hz : ‖KernelChart.z H‖ ≤ 1 / 96) (hI : ∀ i, (R.term i).IsIrrelevant) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let O := U.contract g
    let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
    let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
    ∀ n m : ℝ, 0 ≤ n → 0 ≤ m →
      (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal n →
      ((∑' i : A, (O.term (.inr (.inl i))).normAt κ b t) +
        ∑' i : B, (O.term (.inr (.inr i))).normAt κ b t) ≤ ENNReal.ofReal m →
      (∑' i, (O.term i).normAt κ b t) ≤
        D.preparedLocalMass H κ b t + ENNReal.ofReal (jetFlowCarryDecay * n + m) := by
  intro s t U O A B n m hn hm hR hM
  let ζ := 1 + KernelChart.z H
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hc₀ : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
  have hc' i : ((R.term i).normalize ζ).normAt κ b t ≤
      ENNReal.ofReal jetFlowCarryDecay * wickJoinedNormAt (R.term i) κ b s := by
    rw [ht]
    exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ (by positivity)).trans
      (wickJoinedNormAt_irrelevant_carry_bound (hI i) ζ hζ κ b s hκ hb hs)
  have hc : (∑' i, ((R.term i).normalize ζ).normAt κ b t) ≤
      ENNReal.ofReal (jetFlowCarryDecay * n) := by
    refine (ENNReal.tsum_le_tsum hc').trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hc₀]
    exact mul_le_mul_right hR _
  have he := (U.contract_sum_split g (fun i => (O.term i).normAt κ b t)).1
  rw [he, add_assoc]
  change (∑' i, (U.term i).normAt κ b t) + _ ≤ _
  rw [D.rootInput_insert_mass, add_assoc, ENNReal.ofReal_add (mul_nonneg hc₀ hn) hm]
  exact add_le_add_right (add_le_add hc hM) _

/-- The literal prepared input used for the signed contraction can be
estimated at half the degree weight. The local mass is independent of the
perturbed endpoint and the perturbed covariances. -/
theorem KernelChart.positivePencil_inputNormMass_le_of_joined
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hz : ‖KernelChart.z H‖ ≤ 1 / 96) :
    let s := infraredScale D.shell (j + 1)
    let U := D.rootInput H (R.insert (D.oldLocal H))
    (∑' i, (U.term i).normAt κ (b / 2) s) ≤
      D.preparedLocalMass H κ (b / 2) s + ∑' i, wickJoinedNormAt (R.term i) κ b s := by
  intro s U
  let ζ := 1 + KernelChart.z H
  have hζ : ‖ζ⁻¹‖ ≤ 2 := by
    have h := norm_sub_le ζ (KernelChart.z H)
    have he : ζ - KernelChart.z H = 1 := add_sub_cancel_right 1 _
    rw [he, norm_one] at h
    have hh : 0 < ‖ζ‖ := by linarith
    rw [norm_inv, inv_le_iff_one_le_mul₀ hh]
    linarith
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [D.rootInput_insert_mass]
  apply add_le_add_right
  apply ENNReal.tsum_le_tsum
  intro i
  refine (normalize_normAt_le_of_degree_reserve _ _ (by positivity : 0 ≤ b / 2)
     hs.le (by norm_num) hζ).trans ?_
  rw [div_mul_cancel₀ _ (by norm_num)]
  exact wickNormAt_le_joinedNormAt _ _ _ _ hκ hs.le

private theorem localize_normAt_lt_top {p : Fin 2 → ℝ × ℝ}
    (c : JetLocalCoefficients) (σ κ b s : ℝ) (hs : 0 < s) :
    (JetKernel.localize p σ c).normAt κ b s < ⊤ := by
  let N (w : Fin 2) := jetLocalQuadratic p w JetMultiIndex.zero ((σ : ℂ) * c.nu w)
  let V (wa : Fin 2 × Fin 2) := jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2)
    (Complex.I * c.slope wa.1 wa.2)
  let Q := jetLocalQuartic p c.quartic
  change (((JetKernel.finSum N).add (JetKernel.finSum V)).add Q).normAt κ b s < ⊤
  refine (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · refine (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact (JetKernel.finSum_normAt_le N κ b s hs.le).trans_lt
        (ENNReal.sum_lt_top.mpr fun w _ =>
          (jetLocalQuadratic_normAt_le p w _ _ κ b s hs).trans_lt ENNReal.ofReal_lt_top)
    · exact (JetKernel.finSum_normAt_le V κ b s hs.le).trans_lt
        (ENNReal.sum_lt_top.mpr fun wa _ =>
          (jetLocalQuadratic_normAt_le p wa.1 _ _ κ b s hs).trans_lt ENNReal.ofReal_lt_top)
  · exact (jetLocalQuartic_normAt_le p _ κ b s hs).trans_lt ENNReal.ofReal_lt_top

private theorem embed_normAt_lt_top (D : KernelChart) (j : ℕ)
    (c : JetLocalCoefficients) (κ b s : ℝ) (hs : 0 < s) :
    (D.embed j c).normAt κ b s < ⊤ := by
  unfold KernelChart.embed
  cases hD : D.loc
  · exact localize_normAt_lt_top c _ κ b s hs
  · let F (wa : Fin 2 × Fin 2) := (sineSlope D.p wa.1 wa.2).smul (c.slope wa.1 wa.2)
    change ((JetKernel.localize D.p (infraredScale D.shell j) ⟨c.nu, 0, c.quartic⟩).add
      (JetKernel.finSum F)).normAt κ b s < ⊤
    refine (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans_lt (ENNReal.add_lt_top.mpr ⟨
      localize_normAt_lt_top _ _ κ b s hs, ?_⟩)
    refine (JetKernel.finSum_normAt_le F κ b s hs.le).trans_lt (ENNReal.sum_lt_top.mpr ?_)
    intro wa _
    dsimp only [F]
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sineSlope_finiteAt D.p wa.1 wa.2 κ b s)

/-- The prescribed local mass at any fixed positive scale is finite on
both charts, in every fixed degree weight. The local coefficients may
use the independent incoming ratio of §5.4.1 [`sec:infrared-scales`]. -/
theorem KernelChart.preparedLocalMass_lt_top (D : KernelChart) {j : ℕ} (H : Hist j)
    {κ b s : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    D.preparedLocalMass H κ b s < ⊤ := by
  let ζ := 1 + KernelChart.z H
  let r := max 1 ‖ζ⁻¹‖
  have hres (V : JetKernel D.p) (hv : V.normAt κ (b * r) s < ⊤) :
      (V.normalize ζ).normAt κ b s < ⊤ :=
    (normalize_normAt_le_of_degree_reserve V ζ hb hs.le (le_max_left _ _) (le_max_right _ _)).trans_lt hv
  unfold KernelChart.preparedLocalMass
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (jetLocalQuartic_normAt_le D.p _ _ _ _ hs).trans_lt ENNReal.ofReal_lt_top
  · apply hres
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (embed_normAt_lt_top D j _ κ (b * r) s hs)
  · apply hres
    apply (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans_lt
    exact ENNReal.add_lt_top.mpr ⟨embed_normAt_lt_top D j _ κ (b * r) s hs,
      embed_normAt_lt_top D j _ κ (b * r) s hs⟩

end TiltedIsing.Impl.RG.Packet3
