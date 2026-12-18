-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedContract
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineEndpointSeed

import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import Mathlib.Tactic

/-! # The joined seed at the physical sine endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

private theorem wickJoinedNormAt_mono_rate {p} (K : JetKernel p) {κ θ : ℝ}
    (h : κ ≤ θ) (b s : ℝ) (hs : 0 ≤ s) : wickJoinedNormAt K κ b s ≤ wickJoinedNormAt K θ b s := by
  unfold wickJoinedNormAt
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  apply ENNReal.tsum_le_tsum
  intro z
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have hL : 0 ≤ wickSpatialLength (wickSpatialSites s z.val) :=
    (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hL)) (pow_nonneg hs _)

private theorem one_normalize_eq {p} (K : JetKernel p) : K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The shell-zero joined bound for the actual contracted sine addresses.
The physical endpoint supplies the incoming joined mass and the same
primitive shell bounds used for the first-shell signed sum supply both
the contracted subfamilies. -/
theorem KernelChart.sineFirst_contracted_joinedHighMass_of_endpoint
    (D : KernelChart) (hD : D.loc = .sine)
    (κ : ℝ) (hκ : 0 < κ) (b c₁ cΓ : ℝ) (hb : 1 ≤ b)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1) :
    let θ : {x : ℝ // 0 < x} :=
      ⟨Real.sqrt 2 * κ, mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ⟩
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
          (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
          conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
          ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
            let H : Hist 0 := fun i => h i.val
            JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
            let V : JetKernel D.p := hp ▸ W.toJetKernel
            let R := D.rootInput H (D.initialRoots V)
            let O := R.contract (D.pair H)
            let A := JetKernelOneStepCanonicalSelfIndex × R.Ix
            let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → R.Ix)
            (∑' i : A ⊕ B, wickJoinedHighMassAt (O.term (Sum.inr i)) κ b (infraredScale D.shell 1)) ≤
              ENNReal.ofReal (C * δ) := by
  intro θ
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨M, hM, hseed⟩ := D.sineInitialRoots_joinedMass_of_endpoint hD θ b hb
  let N := max 1 ((c₁ / cΓ) * M)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  refine ⟨min b⁻¹ N⁻¹, (L + 2) * M, lt_min (inv_pos.mpr hb') (inv_pos.mpr hN),
    mul_pos (by linarith) hM, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H S V R O A B
  let s := infraredScale D.shell 0
  let Q := D.initialRoots V
  have hbε : b ≤ ε.val⁻¹ :=
    (le_inv_comm₀ hb' ε.property.1).mpr (hε.trans (min_le_left _ _))
  have hsmall : (c₁ / cΓ) * (M * δ) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul (le_max_right _ _) (hδε.trans (hε.trans (min_le_right _ _)))
      hδ hN.le).trans_eq (mul_inv_cancel₀ hN.ne')
  have hκθ : κ ≤ θ.val := by
    change κ ≤ Real.sqrt 2 * κ
    exact le_mul_of_one_le_left hκ.le (by norm_num)
  have hline : κ * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
    change κ * Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 * κ
    rw [mul_comm κ]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num : Real.sqrt 2 ≤ 2)) hκ.le
  obtain ⟨P⟩ := referencePlanar_shellControl_mono S (by positivity) hline
  have hz' : KernelChart.z H = 0 := hz
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    rw [D.kin_sub_sine_value hD]
    simp [JetKernel.zero]
  have hR : R = Q.insert (JetKernel.zero D.p) := by
    change (Q.insert ((D.kin 0 (KernelChart.z H)).smul (-1))).map
      (JetKernel.normalize (1 + KernelChart.z H)) = _
    rw [hz', add_zero, hkin]
    simp only [KernelRoots.map, show JetKernel.normalize (p := D.p) 1 = id from funext one_normalize_eq,
      Function.id_comp]
  have hin : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (M * δ) := by
    rw [hR]
    change (∑' i : Unit ⊕ Q.Ix, wickJoinedNormAt
      (Sum.elim (fun _ : Unit => JetKernel.zero D.p) Q.term i) κ b s) ≤ _
    have he : (fun i : Unit ⊕ Q.Ix => wickJoinedNormAt
        (Sum.elim (fun _ : Unit => JetKernel.zero D.p) Q.term i) κ b s) =
        Sum.elim (fun _ => 0) (fun i => wickJoinedNormAt (Q.term i) κ b s) := by
      funext i
      cases i <;> simp [wickJoinedNormAt, JetKernel.zero]
    rw [he, ENNReal.summable.tsum_sum ENNReal.summable]
    change (∑' _ : Unit, (0 : ENNReal)) + _ ≤ _
    rw [tsum_zero, zero_add]
    exact (ENNReal.tsum_le_tsum (fun i => wickJoinedNormAt_mono_rate (Q.term i) hκθ b s S.scale_pos.le)).trans
      (hseed ε hbε W hp δ hδ hW)
  have hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    simpa only [norm_one, mul_one, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
      Real.sqrt_eq_rpow, one_div] using hreserve
  have ho := R.joinedContract_contractedMass_of_shellControl (D.pair H)
    P hκ.le hb' 1 one_ne_zero (by simp) hres (mul_nonneg hM.le hδ) hin hsmall
  change (∑' i : A ⊕ B, wickJoinedNormAt ((O.term (Sum.inr i)).normalize 1) κ b (s / 2)) ≤ _ at ho
  simp only [one_normalize_eq] at ho
  rw [infraredScale_succ]
  refine (ENNReal.tsum_le_tsum (fun i => wickJoinedHighMassAt_le_joinedNormAt
    (O.term (Sum.inr i)) κ b (s / 2))).trans (ho.trans (ENNReal.ofReal_le_ofReal ?_))
  change L * (M * δ) + 2 * (c₁ / cΓ) * (M * δ) ^ 2 ≤ (L + 2) * M * δ
  have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2 * (M * δ) by positivity)
  nlinarith

end TiltedIsing.Impl.RG.Packet3
