-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilMass

import TiltedIsing.Impl.RG.JetKernelLocalSupport
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-! # The prepared physical endpoint on the affine disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

theorem wickJoinedNormAt_smul {p} (K : JetKernel p) (z : ℂ) (κ b s : ℝ) :
    wickJoinedNormAt (K.smul z) κ b s = ENNReal.ofReal ‖z‖ * wickJoinedNormAt K κ b s := by
  unfold wickJoinedNormAt
  simp only [JetKernel.smul, enorm_mul, ofReal_norm]
  simp_rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  apply tsum_congr
  intro a
  apply tsum_congr
  intro x
  ac_rfl

private theorem embed_support_degree_le_four (D : KernelChart) (j n : ℕ) (l : JetLocalCoefficients)
    (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (D.embed j l).value n a x = 0 := by
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  cases hD : D.loc <;>
    simp [KernelChart.embed, hD, JetKernel.localize, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
      JetKernel.add, JetKernel.finSum, JetKernel.smul, h2, h4,
      fun w e => sineSlope_value_eq_zero_of_ne_two D.p w e h2 a x]

/-- Prepare a full anchored endpoint on the first shell using only its
joined norm. The same bound applies to an affine endpoint from the full
input space. The initial ratio is fixed to zero. -/
theorem KernelChart.firstPencilInput_joinedMass_of_joined
    (D : KernelChart) (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : JetKernel D.p) (m : ℝ), 0 ≤ m →
      wickJoinedNormAt X κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal m →
      ∀ (H : Hist 0), KernelChart.z H = 0 →
      let U := D.rootInput H (D.initialRoots X)
      (∑' i, wickJoinedNormAt (U.term i) κ.val b (infraredScale D.shell 0)) ≤
        ENNReal.ofReal (C * m) := by
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hemb : ∃ M : ℝ, 0 < M ∧ ∀ l : JetLocalCoefficients,
      (D.embed 0 l).normAt κ.val b s ≤ ENNReal.ofReal (M * (l.magnitude : ℝ)) := by
    cases hD : D.loc with
    | taylor =>
      refine ⟨6 * b ^ 2 + b ^ 4, by positivity, ?_⟩
      intro l
      simpa only [KernelChart.embed, hD] using JetKernel.localize_normAt_le D.p κ.val b s hs l
    | sine => exact D.sineEmbed_normAt_le_at_scale hD 0 κ.val b
  obtain ⟨M, hM, hemb⟩ := hemb
  obtain ⟨Q, hQ, hread⟩ := jetLocalReadout_norm_bound κ.val κ.property
  let L := M * (Q * b⁻¹ ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨1 + 2 * L, by linarith, ?_⟩
  intro X m hm hX H hz U
  have hXnorm : X.normAt κ.val b s ≤ ENNReal.ofReal m :=
    (wickNormAt_le_joinedNormAt X κ.val b s κ.property.le hs.le).trans hX
  let B := D.embed 0 (X.localReadout s)
  have hB : wickJoinedNormAt B κ.val b s ≤ ENNReal.ofReal (L * m) := by
    apply (wickJoinedNormAt_le_normAt_of_degree_le_four B _ _ _ hs.le
      (fun n hn a x => embed_support_degree_le_four D 0 n (X.localReadout s) hn a x)).trans
    refine (hemb (X.localReadout s)).trans ?_
    rw [ENNReal.ofReal_mul hM.le]
    have h := (hread D.p X b s hb hs (hXnorm.trans_lt ENNReal.ofReal_lt_top)).trans
      (mul_le_mul_right hXnorm _)
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul hL]
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    cases hD : D.loc <;>
      simp [KernelChart.kin, KernelChart.embed, hD, JetKernel.localize, JetKernel.add,
        JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.smul, JetKernel.zero]
  have hi : JetKernel.normalize (p := D.p) 1 = id := by
    funext J
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hInit : U = (D.initialRoots X).insert (JetKernel.zero D.p) := by
    change ((D.initialRoots X).insert ((D.kin 0 (KernelChart.z H)).smul (-1))).map
      (JetKernel.normalize (1 + KernelChart.z H)) = _
    rw [hz, add_zero, hkin, hi]
    rfl
  rw [hInit]
  have hsplit : (∑' i, wickJoinedNormAt (((D.initialRoots X).insert (JetKernel.zero D.p)).term i) κ.val b s) =
      ∑' i, wickJoinedNormAt ((D.initialRoots X).term i) κ.val b s := by
    let F : Unit ⊕ Bool → ENNReal := Sum.elim (fun _ => 0)
      (fun i => wickJoinedNormAt ((D.initialRoots X).term i) κ.val b s)
    have he : (fun i => wickJoinedNormAt (((D.initialRoots X).insert (JetKernel.zero D.p)).term i) κ.val b s) =
        F := by
      funext i
      cases i
      · change wickJoinedNormAt (JetKernel.zero D.p) κ.val b s = 0
        simp [wickJoinedNormAt, JetKernel.zero]
      · rfl
    rw [he]
    exact (ENNReal.summable.tsum_sum ENNReal.summable (f := F)).trans (by
      simp only [F, Sum.elim_inl, Sum.elim_inr, tsum_zero, zero_add]
      rfl)
  rw [hsplit]
  change (∑' i : Bool, wickJoinedNormAt (if i then X.add (B.smul (-1)) else B) κ.val b s) ≤ _
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have hrem := wickJoinedNormAt_add_le X (B.smul (-1)) κ.val b s
  rw [wickJoinedNormAt_neg] at hrem
  refine (add_le_add (hrem.trans (add_le_add hX hB)) hB).trans_eq ?_
  rw [← ENNReal.ofReal_add hm (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- At the initial scale the physical endpoint can move affinely in its
actual full-jet norm. The local/remainder decomposition is that of the
varied endpoint itself. The affine activity is `δ + ‖u‖ * μ`, at the
same fixed radius and weight as in Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.firstPencilInput_joinedMass_of_endpoint
    (D : KernelChart) (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ConditionalRGDegreeParameter), b ≤ ε.val⁻¹ →
      ∀ (W W' : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (hp' : W'.fermiPoint = D.p) (δ μ : ℝ), 0 ≤ δ → 0 ≤ μ →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W'.kernel ≤ ENNReal.ofReal μ →
      ∀ (H : Hist 0), KernelChart.z H = 0 → ∀ u : ℂ,
      let V : JetKernel D.p := hp ▸ W.toJetKernel
      let K : JetKernel D.p := hp' ▸ W'.toJetKernel
      let U := D.rootInput H (D.initialRoots (V.add (K.smul u)))
      (∑' i, wickJoinedNormAt (U.term i) κ.val b (infraredScale D.shell 0)) ≤
        ENNReal.ofReal (C * (δ + ‖u‖ * μ)) := by
  obtain ⟨C, hC, hInput⟩ := D.firstPencilInput_joinedMass_of_joined κ b hb
  refine ⟨C, hC, ?_⟩
  intro ε hbε W W' hp hp' δ μ hδ hμ hW hW' H hz u V K U
  let s := infraredScale D.shell 0
  have hs₀ : s = D.shell.dStar.val := by simp [s, infraredScale]
  have hphysical (Z : RenormalizedQuasiparticleInteraction) (hZ : Z.fermiPoint = D.p)
      (m : ℝ) (h : conditionalRGInfraredEndpointNorm ε D.shell.dStar κ Z.kernel ≤ ENNReal.ofReal m) :
      wickJoinedNormAt (hZ ▸ Z.toJetKernel : JetKernel D.p) κ.val b s ≤ ENNReal.ofReal m := by
    have he {p p' : Fin 2 → ℝ × ℝ} (e : p = p') (B : JetKernel p) :
        wickJoinedNormAt (e ▸ B : JetKernel p') κ.val b s = wickJoinedNormAt B κ.val b s := by
      cases e
      rfl
    rw [he, hs₀]
    exact (wickJoinedNormAt_toJetKernel_le_endpointNorm Z ε D.shell.dStar κ b
      (zero_le_one.trans hb) hbε).trans h
  have hX : wickJoinedNormAt (V.add (K.smul u)) κ.val b s ≤ ENNReal.ofReal (δ + ‖u‖ * μ) := by
    refine (wickJoinedNormAt_add_le V (K.smul u) κ.val b s).trans ?_
    rw [wickJoinedNormAt_smul, ENNReal.ofReal_add hδ (by positivity), ENNReal.ofReal_mul (norm_nonneg _)]
    exact add_le_add (hphysical W hp δ hW) (mul_le_mul_right (hphysical W' hp' μ hW') _)
  exact hInput (V.add (K.smul u)) _ (by positivity) hX H hz

end TiltedIsing.Impl.RG.Packet3
