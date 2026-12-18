-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PathReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidCanonicalPaths
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import Mathlib.Tactic

/-! # Strict field reserve on the activity-scaled history ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- On the activity-scaled ball, the endpoint budget and the
primitive shell controls suffice for differentiability at every ordinary
address. The output weights may be narrowed when choosing the common
normal reserve. See §5.4.1 [`sec:infrared-scales`]. -/
theorem KernelChart.item4CanonicalPaths_of_endpoint_and_scaledBall_of_valid
    (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1)) :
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
  obtain ⟨cap, hcap, h⟩ := D.item4CanonicalPaths_of_shellControl_of_valid hValid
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
