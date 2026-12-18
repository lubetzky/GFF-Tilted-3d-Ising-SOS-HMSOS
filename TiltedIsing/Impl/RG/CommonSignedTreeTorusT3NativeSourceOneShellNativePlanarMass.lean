-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarRunningMass
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution

/-! # The actual native incoming Taylor rows in planar BBF units -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The running fixed-source word envelope controls the actual planar
sourced BBF input at the same spatial exponent. The factor (s_j^{-1})
converts the running word units to the chart's units. -/
theorem runningSource_planarMass_eq_of_wordSummable
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    (hρ : 0 ≤ ρ) {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (hT : Summable (T.runningSourceWordRow j κ ρ e)) :
    let s := infraredScale T.native.shell j
    let K : PlanarSourcedJetRows := fun n a x => coefficientRgSourceTupleReadout
      (fun E A => T.runningSourceInput j E A (n + 2) a x) e
    planarSourcedJetRowNorm (fun i => selectedPatchFourierCoord (e i).1) K 2 κ ρ s =
      ENNReal.ofReal (s⁻¹ * ∑' z, T.runningSourceWordRow j κ ρ e z) := by
  intro s K
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hrow (z : SourceRGFixedMarkWord) :
      sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖K (z.1.val - 2) (fun j => (z.2 (Fin.cast (by have := z.1.property; omega) j)).1)
          (fun j => (z.2 (Fin.cast (by have := z.1.property; omega) j)).2)‖ =
        T.runningSourceWordRow j κ ρ e z := by
    rcases z with ⟨⟨n, hn⟩, z⟩
    have h : n - 2 + 2 = n := Nat.sub_add_cancel hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, h.symm⟩
    rfl
  have h := planarSourcedJetRowNorm_eq_of_fixedMarkWordMass e K κ ρ s hρ hs
    (hT.congr (fun z => (hrow z).symm))
  simpa only [hrow] using h

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
