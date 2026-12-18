-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalEndpointLift
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedInputMass
import Mathlib.Tactic

/-! # Activity-scaled coordinates for the actual physical endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4Physical_joinedNorm_smul {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) (κ b s : ℝ) (hs : 0 ≤ s) :
    wickJoinedNormAt (K.smul c) κ b s = ENNReal.ofReal ‖c‖ * wickJoinedNormAt K κ b s := by
  have he : wickJoinedReweight (K.smul c) κ s = (wickJoinedReweight K κ s).smul c := by
    apply JetKernel.ext_value
    funext n a x
    simp only [wickJoinedReweight, JetKernel.smul]
    ring
  rw [← wickJoinedReweight_normAt _ κ b s hs, he, JetKernel.smul_normAt,
    wickJoinedReweight_normAt _ κ b s hs]

/-- Pay the full joined endpoint with the independent kernel coordinate
on the activity-scaled inner ball. No physical coefficient is projected. -/
theorem Item4EndpointCoordinates.exists_scaledEndpoint_of_joinedMass
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (J : ℕ)
    (V : JetKernel p) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hV : wickJoinedNormAt V Q.κ Q.ρ Q.s < ENNReal.ofReal (ε * r)) :
    ∃ x : Item4EndpointCoordinates p Q J,
      x.endpoint.smul (ε : ℂ) = V ∧ x.2 = 0 ∧ x ∈ ball 0 r
    := by
  let V' := V.smul (ε : ℂ)⁻¹
  let B := wickJoinedNormAt V' Q.κ Q.ρ Q.s
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hB : B < ENNReal.ofReal r := by
    dsimp only [B, V']
    rw [item4Physical_joinedNorm_smul _ _ _ _ _ Q.scale_pos.le, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hε]
    calc
      _ < ENNReal.ofReal (ε⁻¹) * ENNReal.ofReal (ε * r) := by
        apply ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)).ne'
          ENNReal.ofReal_ne_top hV
      _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le), ← mul_assoc,
          inv_mul_cancel₀ hε.ne', one_mul]
  have hFin : B ≠ ⊤ := (hB.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨x, hEnd, hz, hx⟩ := Item4EndpointCoordinates.exists_endpoint_of_joinedMass Q J V'
    (δ := B.toReal) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hFin).ge
  refine ⟨x, ?_, hz, mem_ball_zero_iff.mpr (hx.trans_lt ?_)⟩
  · rw [hEnd]
    apply JetKernel.ext_value
    funext n a z
    change (ε : ℂ) * ((ε : ℂ)⁻¹ * V.value n a z) = _
    rw [← mul_assoc, mul_inv_cancel₀ hεc, one_mul]
  · exact (ENNReal.toReal_lt_toReal hFin ENNReal.ofReal_ne_top).mpr hB |>.trans_eq
      (ENNReal.toReal_ofReal hr.le)

/-- Retain the separated Fermi geometry of a physical input and set
the interaction to zero. The full endpoint can then enter independently
through the activity-scaled kernel coordinate. -/
theorem physicalItem4_exists_zeroEndpoint (W : RenormalizedQuasiparticleInteraction) :
    ∃ Z : RenormalizedQuasiparticleInteraction, ∃ hp : Z.fermiPoint = W.fermiPoint,
      (hp ▸ Z.toJetKernel) = JetKernel.zero W.fermiPoint ∧
      ∀ (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}),
        conditionalRGInfraredEndpointNorm ε s κ Z.kernel = 0 := by
  let Z : RenormalizedQuasiparticleInteraction := {
    W with
    lattice := {
      coefficient := fun _ _ _ => 0
      translation_invariant := fun _ _ _ _ => rfl
      alternating := fun _ _ _ _ _ _ => by simp
      moment_summable := fun _ _ _ => by simp }
    balanced := fun _ _ _ _ => rfl }
  have hZ (n : ℕ) (a : Fin n → Fin 4) (x : Fin n → Pt) : Z.kernel n a x = 0 := by
    simp [Z, RenormalizedQuasiparticleInteraction.kernel]
  refine ⟨Z, rfl, ?_, ?_⟩
  · apply JetKernel.ext_value
    funext n a x
    change Z.toJetKernel.value n a x = 0
    simp [RenormalizedQuasiparticleInteraction.toJetKernel, hZ]
  · intro ε s κ
    unfold conditionalRGInfraredEndpointNorm
    simp [hZ]

end TiltedIsing.Impl.RG.Packet3
