-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineFixedTrim

import TiltedIsing.Impl.RG.JetKernelGeneralTrimSectors
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
import Mathlib.Tactic

/-! # The joined mass of the fixed sine remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem wickSpatialSites_diam {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℤ × ℤ) :
    Metric.diam (wickSpatialSites s x : Set (ℝ × ℝ)) = s * jetPositionDiameter x := by
  have hd (i j : Fin n) :
      dist (s • rgIntegerDisplacement (x i)) (s • rgIntegerDisplacement (x j)) =
        s * ‖rgIntegerDisplacement (x i - x j)‖ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs, jetIntegerDisplacement_sub]
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hs (NNReal.coe_nonneg _))
    intro a ha b hb
    change a ∈ wickSpatialSites s x at ha
    change b ∈ wickSpatialSites s x at hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rw [hd]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr
      (Finset.le_sup (s := Finset.univ)
        (f := fun ij : Fin n × Fin n => ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊)
        (b := (i, j)) (Finset.mem_univ _))) hs
  · rcases eq_or_lt_of_le hs with rfl | hs
    · simpa only [zero_mul] using
        (Metric.diam_nonneg (s := (wickSpatialSites 0 x : Set (ℝ × ℝ))))
    rw [← le_div_iff₀' hs]
    have hn : 0 ≤ Metric.diam (wickSpatialSites s x : Set (ℝ × ℝ)) / s := by positivity
    let R : NNReal := ⟨_, hn⟩
    change (jetPositionDiameter x : ℝ) ≤ (R : ℝ)
    apply NNReal.coe_le_coe.mpr
    rw [jetPositionDiameter]
    apply Finset.sup_le
    rintro ⟨i,j⟩ _
    apply NNReal.coe_le_coe.mp
    change ‖rgIntegerDisplacement (x i - x j)‖ ≤
      Metric.diam (wickSpatialSites s x : Set (ℝ × ℝ)) / s
    rw [le_div_iff₀' hs, ← hd]
    exact Metric.dist_le_diam_of_mem (wickSpatialSites s x).finite_toSet.isBounded
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The ordinary weighted norm is dominated by the joined norm at
the very same rate. The joined spatial cost dominates the diameter
at every field degree. -/
theorem wickNormAt_le_joinedNormAt {p} (K : JetKernel p) (κ b s : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    K.normAt κ b s ≤ wickJoinedNormAt K κ b s := by
  unfold JetKernel.normAt JetKernel.degreeNorm wickJoinedNormAt
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← mul_assoc]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
  apply ENNReal.tsum_le_tsum
  intro z
  simp only [add_zero, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs _) (Real.exp_nonneg _)), mul_comm _ ‖_‖]
  apply ENNReal.ofReal_le_ofReal
  have h := sqrt_diam_le_wickSpatialLength (wickSpatialSites s z.val)
  rw [wickSpatialSites_diam s hs] at h
  unfold jetPositionWeight
  gcongr

/-- Above degree four the sine subtraction and the fixed sampler
preserve every original coefficient at any output scale. -/
theorem KernelChart.sineRem_value_eq_of_four_lt (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (K : JetKernel D.p) (n : ℕ) (hn : 4 < n)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (D.rem k K).value n a x = K.value n a x := by
  letI sampler : JetSamplingKernel := D.sampler
  unfold KernelChart.rem
  rw [hD]
  let s := infraredScale D.shell k
  let L := D.embed k (K.localReadout s)
  change ((K.add (L.smul (-1))).trim D.shell k).value n a x = _
  rw [JetKernel.trim_value_of_degree_ne _ _ _ _ (by omega) (by omega)]
  have hL : L.value n a x = 0 := by
    unfold L KernelChart.embed
    rw [hD]
    have h2 : n ≠ 2 := by omega
    simp only [JetKernel.add, JetKernel.finSum, JetKernel.smul,
      JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hn,
      fun w e => sineSlope_value_eq_zero_of_ne_two D.p w e h2 a x, mul_zero,
      Finset.sum_const_zero, add_zero]
  simp only [JetKernel.add, JetKernel.smul, hL, mul_zero, add_zero]

/-- The exact higher-degree part of the joined mass. Quadratic and
quartic estimates enter through the ordinary norm, since on those
degrees its geometric weight is already the joined weight. -/
@[expose] noncomputable def wickJoinedHighMassAt {p} (K : JetKernel p) (κ b s : ℝ) : ENNReal :=
  ∑' n : ℕ, if 4 < n + 2 then
    ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (n + 2) : ENNReal)⁻¹ *
    ∑' a : Fin (n + 2) → JetLeg, ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (s ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
        ‖K.value (n + 2) a z.val‖ₑ else 0

/-- The high-degree input to a sine trim is the actual untrimmed root.
The estimate uses only its higher-degree joined mass and the ordinary
norm of the actual trimmed kernel. -/
theorem KernelChart.sineRem_joinedNormAt_le (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (K : JetKernel D.p) (κ b s : ℝ) (hs : 0 ≤ s) :
    wickJoinedNormAt (D.rem k K) κ b s ≤
      (D.rem k K).normAt κ b s + wickJoinedHighMassAt K κ b s := by
  unfold wickJoinedNormAt JetKernel.normAt JetKernel.degreeNorm wickJoinedHighMassAt
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs with hn
  · simp_rw [D.sineRem_value_eq_of_four_lt hD k K _ hn]
    exact le_add_left (by rfl)
  · rw [add_zero, ← mul_assoc]
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    rw [(D.rem k K).sectorNorm_eq_at κ s (n + 1) a 0]
    apply ENNReal.tsum_le_tsum
    intro z
    simp only [add_zero, wickSpatialLength_sites_eq_of_degree_le_four (by omega : n + 2 ≤ 4) s hs,
      ← ofReal_norm]
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs _) (by
      exact Real.exp_nonneg _)), mul_comm _ ‖_‖]
    exact le_rfl

/-- The assembly works directly on the absolute root-address sum,
including any subtype of initial-tagged addresses. -/
theorem KernelChart.sineRem_sum_joinedNormAt_le (D : KernelChart) (hD : D.loc = .sine)
    {I : Type*} (F : I → JetKernel D.p) (k : ℕ) (κ b s : ℝ) (hs : 0 ≤ s) :
    (∑' i, wickJoinedNormAt (D.rem k (F i)) κ b s) ≤
      (∑' i, (D.rem k (F i)).normAt κ b s) + ∑' i, wickJoinedHighMassAt (F i) κ b s := by
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum (fun i => D.sineRem_joinedNormAt_le hD k (F i) κ b s hs)

/-- The higher-degree part of the first-shell carry can be read at
the halved scale with constant one. This uses the joined endpoint
weight before summing the Wick contractions. -/
theorem wickJoinedHighMassAt_half_le {p} (K : JetKernel p) (κ b s : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s) :
    wickJoinedHighMassAt K κ b (s / 2) ≤ wickJoinedNormAt K κ b s := by
  unfold wickJoinedHighMassAt wickJoinedNormAt
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs with hn
  · have hdim : 0 ≤ (n + 2 : ℝ) / 2 - 2 := by
      have hdegree : (4 : ℝ) ≤ n + 2 := by exact_mod_cast (show 4 ≤ n + 2 by omega)
      linarith
    have hs₂ : s / 2 ≤ s := by linarith
    have hweight : ENNReal.ofReal (b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) ≤
        ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hs₂ hdim) (pow_nonneg hb _))
    refine mul_le_mul' (mul_le_mul_left hweight _) ?_
    apply ENNReal.tsum_le_tsum
    intro a
    apply ENNReal.tsum_le_tsum
    intro z
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs z.val) hκ))
      (Real.exp_nonneg _) (pow_nonneg hs.le _)
  · exact bot_le

/-- At shell zero the carry addresses alone have the joined
higher-degree seed at the true physical endpoint. The normalization
ratio is one and the kinetic subtraction vanishes on this shell. -/
theorem KernelChart.sineFirst_carry_joinedHighMass_of_endpoint
    (D : KernelChart) (hD : D.loc = .sine)
    (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ConditionalRGDegreeParameter), b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
        conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
        ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
          let V : JetKernel D.p := hp ▸ W.toJetKernel
          let H : Hist 0 := fun i => h i.val
          let R := D.rootInput H (D.initialRoots V)
          (∑' i, wickJoinedHighMassAt (R.term i) κ.val b (infraredScale D.shell 1)) ≤
            ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, hseed⟩ := D.sineInitialRoots_joinedMass_of_endpoint hD κ b hb
  refine ⟨C, hC, ?_⟩
  intro ε hbε W hp δ hδ hW h hz V H R
  let Q := D.initialRoots V
  have hz' : KernelChart.z H = 0 := hz
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    rw [D.kin_sub_sine_value hD]
    simp [JetKernel.zero]
  have hn (K : JetKernel D.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have he : R = Q.insert (JetKernel.zero D.p) := by
    change (Q.insert ((D.kin 0 (KernelChart.z H)).smul (-1))).map
      (JetKernel.normalize (1 + KernelChart.z H)) = _
    rw [hz', add_zero, hkin]
    simp only [KernelRoots.map, show JetKernel.normalize (p := D.p) 1 = id from funext hn,
      Function.id_comp]
  rw [he, infraredScale_succ]
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  change (∑' i : Unit ⊕ Q.Ix, wickJoinedHighMassAt
    (Sum.elim (fun _ : Unit => JetKernel.zero D.p) Q.term i) κ.val b (s / 2)) ≤ _
  have hfun : (fun i : Unit ⊕ Q.Ix => wickJoinedHighMassAt
    (Sum.elim (fun _ : Unit => JetKernel.zero D.p) Q.term i) κ.val b (s / 2)) =
      Sum.elim (fun _ => 0) (fun i => wickJoinedHighMassAt (Q.term i) κ.val b (s / 2)) := by
    funext i
    cases i <;> simp [wickJoinedHighMassAt, JetKernel.zero]
  rw [hfun, ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' _ : Unit, (0 : ENNReal)) + (∑' i, wickJoinedHighMassAt (Q.term i) κ.val b (s / 2)) ≤ _
  rw [tsum_zero, zero_add]
  refine (ENNReal.tsum_le_tsum (fun i => wickJoinedHighMassAt_half_le
    (Q.term i) κ.val b s κ.property.le (by linarith) hs)).trans ?_
  exact hseed ε hbε W hp δ hδ hW

end TiltedIsing.Impl.RG.Packet3
