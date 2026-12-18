-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialReadout
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
import TiltedIsing.Impl.RG.NativeFixedMarkBudget
import TiltedIsing.Impl.RG.NativeFieldReadout
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # Uniform initial local readout of the corrected physical density -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Packet3 Weak51
open scoped NNReal

set_option backward.isDefEq.respectTransparency false in
/-- The corrected mass bounds the four physical local channels at
birth, including the off-diagonal black-white reads. -/
theorem Packet8NativeTrajectoryAt.physicalSourceReadout_zero_le_of_corrected
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) {a c K : P188.Pos} {R : ℝ≥0}
    (hR : 0 < R) (hCorrected : P188.Corrected T a c K R)
    {κFlow ρFlow : ℝ} (O : CoefficientRgMatchedBulkFlowOutput T.native κFlow ρFlow)
    (e : CoefficientRgEdge) :
    ‖coefficientRgPhysicalSourceReadout T.native O (T.sourceField (E := {e})) (fun _ => 1) 0‖ ≤
      (c.val ^ 2 / 2)⁻¹ * (max 1 (K.val * (d + (R / 2 : ℝ))) * (R / 2 : ℝ)⁻¹) := by
  let ev : Fin 1 → CoefficientRgEdge := fun _ => e
  let f (i : SourceRGFixedMarkWord) :=
    sourceRGFixedMarkWordWeight 0 c.val 1 ev i *
      ‖T.correctedSource [e] i.1.val (fun j => (i.2 j).1) (fun j => (i.2 j).2)‖
  have hB := T.fixedMarkWordBudget_of_P188Corrected hCorrected hR
    (κ := 0) (ρ := c.val) (s := 1) le_rfl c.property le_rfl zero_lt_one le_rfl
    (by simpa using a.property.le) (m := 1) one_ne_zero ev
  have hRead (i : SourceRGFixedMarkWord) :=
    T.sourceField_tupleReadout_eq_correctedSource hCorrected hR (Nat.zero_lt_succ 0)
      ev (lt_of_lt_of_le (by decide : 0 < 2) i.1.property)
      (fun j => (i.2 j).1) (fun j => (i.2 j).2)
  dsimp only at hB
  simp_rw [hRead] at hB
  have hf : Summable f ∧ (∑' i, f i) ≤
      max 1 (K.val * (d + (R / 2 : ℝ))) * (R / 2 : ℝ)⁻¹ := by
    simpa only [f, ev, mul_zero, pow_one, List.ofFn_succ, List.ofFn_zero] using hB
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hc : 0 < c.val ^ 2 / 2 := by positivity [c.property]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ω
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ω'
  let α : Fin 2 → JetLeg :=
    ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω', JetMultiIndex.zero)]
  let v (z : Fin 2 → ℤ × ℤ) : SourceRGFixedMarkWord := ⟨⟨2, le_rfl⟩, fun i => (α i, z i)⟩
  have hv : Function.Injective v := by
    intro z z' h
    have hh := eq_of_heq (Sigma.mk.inj h).2
    exact funext fun i => congrArg Prod.snd (congrFun hh i)
  let g := T.correctedSource [e] 2 α
  have hvf (z : Fin 2 → ℤ × ℤ) : f (v z) = (c.val ^ 2 / 2) * ‖g z‖ := by
    simp [f, v, g, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
  have hsub : Summable (fun z => f (v z)) := hf.1.comp_injective hv
  have hsum : Summable (fun z => ‖g z‖) := by
    have h := hsub.mul_left (c.val ^ 2 / 2)⁻¹
    change Summable (fun z => (c.val ^ 2 / 2)⁻¹ * f (v z)) at h
    simpa only [hvf, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  have hle := hsub.tsum_le_tsum_of_inj v hv
    (fun i _ => by unfold f sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
                   positivity [c.property])
    (fun _ => le_rfl) hf.1
  simp_rw [hvf, tsum_mul_left] at hle
  change ‖sourceRGRawBilinearReadout
    (sourceRGRawOneSource
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.sourceField (E := {e})) 0) (fun _ => 1)) ω ω'‖ ≤ _
  rw [T.initialSingleton_eq_correctedSource_of_P188 hR hCorrected]
  change ‖∑' z, g z‖ ≤ _
  calc
    _ ≤ ∑' z, ‖g z‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hle.trans hf.2)

/-- A corrected estimate along the selection supplies the uniform initial
local bound for its physical-flow inputs. -/
theorem P188.Selection.physicalSourceReadout_zero_uniform_of_corrected
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (P : P188.Selection F W support) {a c K : P188.Pos} {R : ℝ≥0}
    (hR : 0 < R) (hCorrected : P188.Along P fun _ T => P188.Corrected T a c K R) :
    ∃ Q ≥ 1, P188.Along P fun _ T =>
      ∀ {κFlow ρFlow : ℝ} (O : CoefficientRgMatchedBulkFlowOutput T.native κFlow ρFlow)
        (r : Fin 3),
        ‖coefficientRgPhysicalSourceReadout T.native O
          (T.sourceField (E := {(0, r)})) (fun _ => 1) 0‖ ≤ Q := by
  let Q := (c.val ^ 2 / 2)⁻¹ * (max 1 (K.val * (1 + (R / 2 : ℝ))) * (R / 2 : ℝ)⁻¹)
  have hCold := (firstBulkRate_tendsto_zero P.B.val P.q.val P.q.property).eventually_le_const
    (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨max 1 Q, le_max_left .., ?_⟩
  unfold P188.Along at hCorrected ⊢
  filter_upwards [hCorrected, hCold] with β hCorrected hd
  intro hb ξ i sites κFlow ρFlow O r
  let T := P188.run P β hb ξ i sites
  apply (T.physicalSourceReadout_zero_le_of_corrected hR (hCorrected hb ξ i sites) O (0, r)).trans
  apply le_trans _ (le_max_right 1 Q)
  unfold Q
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (mul_le_mul_of_nonneg_left (add_le_add_left hd _) K.property.le))
      (by positivity)) (by positivity)

end TiltedIsing.Impl.RG
