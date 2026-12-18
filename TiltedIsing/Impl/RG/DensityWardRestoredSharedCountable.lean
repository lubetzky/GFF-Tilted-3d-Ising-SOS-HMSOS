-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardRestoredSharedTrack
public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
import all TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.PlanePureScalarReadout

/-! # Countable labels for the shared Ward track -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The sampled singleton and centered ordinary seed remain countably
indexed after adjoining every Wick and contact label. -/
theorem wardRestoredSharedLabels_countable (χ : Bool) (j : ℕ) (m : Fin 2) :
    Countable ((wardRestoredSharedLabels nativePositionOrdinaryTrackSeedLabels
      ⟨_, nativeInitialColumnLabels χ⟩ j).1 m) := by
  let O := nativePositionOrdinaryTrackSeedLabels
  let M : Σ I : Fin 2 → Type, NativePositionWordLabels I := ⟨_, nativeInitialColumnLabels χ⟩
  change Countable ((wardRestoredSharedLabels O M j).1 m)
  induction j generalizing m with
  | zero =>
    fin_cases m
    · exact nativePositionOrdinaryTrackLabels_countable 0 0
    · change Countable (NativeUVMarkedIndex ⊕ Unit)
      infer_instance
  | succ j ih =>
    fin_cases m
    · exact nativePositionOrdinaryTrackLabels_countable (j+1) 0
    · let prev := wardRestoredSharedLabels O M j
      letI (m : Fin 2) : Countable (prev.1 m) := ih m
      change Countable (NativePositionShellLabel prev.2 (C := NativePositionLocalLabel) 1)
      exact Countable.of_equiv _ (positionShellLabelEquiv prev.2 (C := NativePositionLocalLabel) 1)

end TiltedIsing.Impl.RG.Weak51.WardMerger
