-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount
import Mathlib.Tactic

/-! # A single endpoint insertion at the first shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem reweightedPretrim_carry_le {p} (K : JetKernel p) (κ b s : ℝ) (hs : 0 < s) :
    (wickJoinedReweight K κ s).pretrimNorm κ b s ≤ 2 * wickJoinedNormAt K κ b s := by
  unfold JetKernel.pretrimNorm wickJoinedNormAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  simp only [JetKernel.pretrimDegreeNorm, mul_assoc]
  have hn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ u ^ ((n + 2 : ℝ) / 2 - 2) :=
    Real.rpow_nonneg hu _
  have hpow : (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) ≤ 2 * s ^ ((n + 2 : ℝ) / 2 - 2) := by
    rw [show s / 2 = (1 / 2 : ℝ) * s by ring, Real.mul_rpow (by norm_num) hs.le]
    apply mul_le_mul_of_nonneg_right _ (hn s hs.le)
    calc
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = 2 := by norm_num
  have hp : ENNReal.ofReal (b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) ≤
      2 * ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) := by
    by_cases hb : 0 ≤ b ^ (n + 2)
    · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left hpow hb).trans_eq (by ring)
    · have h : b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (hn _ (by positivity))
      rw [ENNReal.ofReal_of_nonpos h]
      exact bot_le
  rw [← mul_assoc 2]
  apply mul_le_mul' hp
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  unfold RenormalizedCovariantKernel.anchorMass
  apply ENNReal.tsum_le_tsum
  intro x
  simp only [JetKernel.sector, add_zero, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs.le _) (Real.exp_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm ‖(wickJoinedReweight K κ s).value _ a x.val‖, wickJoinedReweight_norm_mul]
  calc
    _ ≤ s ^ jetWordOrder a * (‖K.value (n + 2) a x.val‖ *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by ring

/-- The first-shell address of a distinguished input kernel. The unmarked
siblings come from the actual prepared ordinary family. -/
abbrev EndpointMarkStepIx (I M : Type) :=
  M ⊕ (JetKernelOneStepCanonicalSelfIndex × M) ⊕ SingleMarkBranchIx I M

/-- Replace only one endpoint input in a signed canonical contraction. -/
@[expose] noncomputable def KernelRoots.endpointMarkedContract {p} (R : KernelRoots p)
    (g : JetKernelOneStepPairingData p) {I : Type} (K : I → JetKernel p) :
    EndpointMarkStepIx R.Ix I → JetKernel p :=
  Sum.elim K (Sum.elim
    (fun a => JetKernel.oneStepCanonicalSelf g a.1 (K a.2))
    (fun a => (JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1
      (singleMarkChildren R.term K a.2.2.1 a.2.2.2.1 a.2.2.2.2)).smul ((a.1 + 2).factorial : ℂ)⁻¹))

/-- The one-endpoint family has a common joined outgoing mass. This
bound uses the full positive degree and spatial budget on the actual
incoming direction, and comes before choosing a localization chart. -/
theorem KernelRoots.endpointMarkedContract_joinedMass_of_joined {p} (R : KernelRoots p)
    (g : JetKernelOneStepPairingData p) {I : Type} (K : I → JetKernel p)
    {κ b s c₁ cΓ x m : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hR : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x)
    (hK : (∑' i, wickJoinedNormAt (K i) κ b s) ≤ ENNReal.ofReal m) :
    (∑' a, wickJoinedNormAt (R.endpointMarkedContract g K a) κ b (s / 2)) ≤
      ENNReal.ofReal ((4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * m) := by
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  let P (V : JetKernel p) := wickJoinedNormAt V κ b (s / 2)
  let A (V : JetKernel p) := wickJoinedNormAt V κ b s
  have hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve
  have hnorm (V : JetKernel p) : V.normalize 1 = V := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hfin i : A (K i) < ⊤ := (ENNReal.le_tsum i).trans_lt (hK.trans_lt ENNReal.ofReal_lt_top)
  have hcarry : (∑' i, P (K i)) ≤ 2 * ENNReal.ofReal m := by
    refine (ENNReal.tsum_le_tsum (fun i =>
      (wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b s hκ S.scale_pos).trans
        (reweightedPretrim_carry_le (K i) κ b s S.scale_pos))).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hK _
  have hself :
      (∑' a : JetKernelOneStepCanonicalSelfIndex × I, P (JetKernel.oneStepCanonicalSelf g a.1 (K a.2))) ≤
        ENNReal.ofReal (L * m) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
    have hf i := wickJoined_canonical_self_estimate_of_finite S hb hκ 1
      (by simp) hres (K i) (hfin i)
    simp only [hnorm] at hf
    apply (ENNReal.tsum_le_tsum hf).trans
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hK _
  let B (a : SingleMarkBranchIx R.Ix I) := P ((JetKernel.oneStepColorContraction g
    (a.1 + 2) a.2.1 (singleMarkChildren R.term K a.2.2.1 a.2.2.2.1 a.2.2.2.2)).smul
      ((a.1 + 2).factorial : ℂ)⁻¹)
  have hbranch : (∑' a, B a) ≤ ENNReal.ofReal (2 * m) := by
    apply le_trans ?_ (ENNReal.ofReal_le_ofReal (show 2 * (c₁ / cΓ) * x * m ≤ 2 * m by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hm]))
    apply singleMarkBranchSeries_le_of_tuple_mass R.term K A (c₁ / cΓ) x m
      (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall hR hK B
    intro r slot mark siblings
    let u := singleMarkChildren R.term K slot mark siblings
    have hfin' i : A (u i) < ⊤ := by
      refine Fin.succAboveCases slot ?_ (fun a => ?_) i
      · have hp : u slot = K mark :=
          Fin.insertNth_apply_same (α := fun _ => JetKernel p) slot _ _
        rw [hp]
        exact hfin mark
      · have hp : u (slot.succAbove a) = R.term (siblings a) :=
          Fin.insertNth_apply_succAbove (α := fun _ => JetKernel p) slot _ _ a
        rw [hp]
        exact (ENNReal.le_tsum (siblings a)).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
    have h := wickJoined_canonical_branching_estimate_of_finite
      S hb hκ 1 (r := r + 1) (by omega) one_ne_zero hres u hfin'
    simpa only [B, P, A, u, hnorm, show r + 1 + 1 = r + 2 from rfl,
      show r + 2 - 1 = r + 1 from by omega, one_div, inv_pow] using h
  change (∑' a, P (R.endpointMarkedContract g K a)) ≤ ENNReal.ofReal ((4 + L) * m)
  simp only [KernelRoots.endpointMarkedContract, ENNReal.summable.tsum_sum ENNReal.summable,
    Sum.elim_inl, Sum.elim_inr]
  refine (add_le_add hcarry (add_le_add hself hbranch)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← ENNReal.ofReal_add (mul_nonneg hL hm) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
