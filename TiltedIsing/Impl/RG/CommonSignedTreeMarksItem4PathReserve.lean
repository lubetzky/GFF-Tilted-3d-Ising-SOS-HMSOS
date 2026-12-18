-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ScaledReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import Mathlib.Tactic

/-! # Strict field reserve on the activity-scaled history ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4_inv_ratio_lt (z : ℂ) (hz : ‖z‖ ≤ 1 / 96) :
    1 + z ≠ 0 ∧ ‖(1 + z)⁻¹‖ < 4 / 3 := by
  have h := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at h
  have hpos : 0 < ‖1 + z‖ := by linarith
  refine ⟨norm_pos_iff.mp hpos, ?_⟩
  rw [norm_inv, inv_lt_iff_one_lt_mul₀ hpos]
  linarith

/-- The same strict degree reserve pays every moving incoming divisor
on the activity-scaled ball, independently of depth and covariance activity.
This reserve is smaller than the pretrim carry allowance `√2`. -/
theorem Item4Pencil.scaledIncomingDivisor_of_admissible {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (r : ℝ) (hr : r ≤ 1) (hε : 0 ≤ P.activity)
    (hcap : (1 + r) * P.activity ≤ 1 / 96)
    (hη : ∀ k ≤ J, 0 < P.relativeActivity k)
    (h₀ : (P.history 0).2 = 0) (hRef : 1 + P.ratio ≠ 0)
    (hh : ∀ k < J, ‖(P.history (k + 1)).1‖ ≤ P.activity ∧
      ‖(P.history (k + 1)).2‖ ≤ P.activity) :
    (1 : ℝ) ≤ 4 / 3 ∧ 4 / 3 ≤ Real.sqrt 2 ∧
      ∀ k < J, ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
        let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
        let ζ := 1 + (u (k + 1)).2
        ζ ≠ 0 ∧ ‖ζ⁻¹‖ < 4 / 3 := by
  refine ⟨by norm_num, (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num), ?_⟩
  intro k hk x hx
  have h := P.scaledBall_of_admissible r hr hε hcap hη h₀ hRef hh x hx
  exact item4_inv_ratio_lt _ (h.2.2.1 (k + 1) (Nat.succ_le_of_lt hk)).2.1

/-- On the activity-scaled ball, the endpoint budget and the
primitive shell controls suffice for differentiability at every ordinary
address. The output weights may be narrowed when choosing the common
normal reserve. See §5.4.1 [`sec:infrared-scales`]. -/
theorem KernelChart.item4CanonicalPaths_of_endpoint_and_scaledBall
    (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (P : Item4Pencil D) (κ : {x : ℝ // 0 < x}) (b : ℝ) (_ : κ.val ≤ cap)
        (hb : 1 ≤ b) (J : ℕ) (Qout : JetKernelTreeNormParameters) (r : ℝ),
    let Q : JetKernelTreeNormParameters :=
      ⟨κ.val, b, infraredScale D.shell 0, zero_lt_one.trans_le hb,
        div_pos D.shell.dStar.property (by positivity)⟩
    letI normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Q
    letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Q
    let E := Item4EndpointCoordinates D.p Q J
    Qout.s = infraredScale D.shell (J + 1) → Qout.κ ≤ κ.val → Qout.ρ ≤ b →
    0 < r → r ≤ 1 → 0 ≤ P.activity → (1 + r) * P.activity ≤ 1 / 96 →
    (∀ k ≤ J, 0 < P.relativeActivity k) →
    (P.history 0).2 = 0 → 1 + P.ratio ≠ 0 →
    (∀ k < J, ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity) →
    (∀ k ≤ J, ∃ c₁ cΓ d : ℝ, 0 < d ∧
      Nonempty (JetKernelTreeShellControl (P.basePair k) κ.val (infraredScale D.shell k) c₁ cΓ) ∧
      Nonempty (JetKernelTreeShellControl (P.covarianceDirection k) κ.val (infraredScale D.shell k)
        (d * c₁) (d * cΓ))) →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
      (ε : ConditionalRGDegreeParameter) (δ : ℝ),
    P.V = (hp ▸ W.toJetKernel) → b ≤ ε.val⁻¹ →
    conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
    ∃ F T : Item4RootIx J → E → JetKernelTreeFullSpace D.p Qout,
      (∀ i, DifferentiableOn ℂ (F i) (ball 0 r) ∧ DifferentiableOn ℂ (T i) (ball 0 r)) ∧
      ∀ x ∈ ball (0 : E) r, ∀ i, (F i x).val = (P.roots x).term i ∧
        (T i x).val = D.rem (J + 1) ((P.roots x).term i) := by
  obtain ⟨cap, hcap, h⟩ := D.item4CanonicalPaths_of_shellControl A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro P κ b hκcap hb J Qout r Q E hs hRate hWeight hr hr₁ hε hCap hη h₀ hRef hh
    hShell W hp ε δ hTie hWeightIn hEndpoint
  let H : Hist 0 := fun i => P.history i.val
  have hz : KernelChart.z H = 0 := h₀
  have hNorm := D.firstInput_norm_le_of_endpoint κ b hb ε hWeightIn W hp δ hEndpoint H hz
  rw [D.first_input_eq_endpoint H hz, ← hTie] at hNorm
  have hV : P.V.FiniteAt κ.val b (infraredScale D.shell 0) :=
    hNorm.trans_lt ENNReal.ofReal_lt_top
  letI normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Q
  letI complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Q
  letI normedDomain : NormedAddCommGroup E :=
    inferInstanceAs (NormedAddCommGroup (Item4EndpointCoordinates D.p Q J))
  obtain ⟨hR, hR₂, hDiv⟩ := P.scaledIncomingDivisor_of_admissible (Q := Q)
    r hr₁ hε hCap hη h₀ hRef hh
  have hball : (ball (0 : E) r).Nonempty := ⟨0, mem_ball_self hr⟩
  exact h P κ.val b κ.property hκcap hb J Qout hs hRate hWeight (ball (0 : E) r)
    hball (4 / 3) hR hR₂ hV h₀ hShell hDiv

end TiltedIsing.Impl.RG.Packet3
