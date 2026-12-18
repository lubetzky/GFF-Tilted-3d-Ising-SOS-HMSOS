-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRestartGeometry
public import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.C3QuarticRestartVolume

/-! # The scale-zero quartic estimate on the selected C.3 family -/

public section

namespace TiltedIsing.Impl.Reference

open Metric Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At scale zero the actual normalized quartic has a common holomorphic
disc, unit derivative and a linear value bound. The scale cap precedes
the member; the disc and bound precede its weights and dressed parameters. -/
theorem packet7C3Selected_zeroStop_on_disc (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R A : ℝ, 0 < R ∧ 0 ≤ A ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b),
          let q := packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0
          AnalyticOnNhd ℂ q (ball 0 R) ∧ HasDerivAt q 1 0 ∧
            ∀ g ∈ ball (0 : ℂ) R, ‖q g‖ ≤ A * ‖g‖ := by
  obtain ⟨S,d,M,hS,hd,hM,H⟩ := packet7C3Selected_restartGeometry support hsupport
  refine ⟨S,hS,?_⟩
  intro W s b P hs
  let K := Icc (s.val / 2 / Real.sqrt M) (s.val / 2 / Real.sqrt d)
  have hK : K ⊆ Ioi 0 := fun _ h =>
    (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hM)).trans_le h.1
  obtain ⟨R,A,hR,hA,hJet⟩ := packet7C3ComplexQuartic_zeroStop_on_compact K isCompact_Icc hK d hd
  exact ⟨R,A,hR,hA,fun i => hJet (packet7C3SelectedChart P i)
    (H W s b P hs i).2.2 (H W s b P hs i).1⟩

end TiltedIsing.Impl.Reference
