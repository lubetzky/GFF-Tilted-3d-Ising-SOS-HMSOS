-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSingletonAtomFourier
import TiltedIsing.Impl.RG.RouteBReferenceSuccessorChildFactor
import TiltedIsing.Impl.RG.JetKernelSymbolJets

/-! # The ordered singleton contact at zero momentum -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Packet3.PhysicalT3Successor TiltedIsing.Impl.Reference

/-- At a positive receiving shell the zero-momentum singleton read is exactly
the stored lattice contact. The nonzero jets have zero Fourier multiplier. -/
theorem packet9RouteB_sourcePrepared_singleton_hasSum_atZero
    {D : KernelChart} (Q : Item5PrimitivePrefix D) (k : ℕ)
    (col : Fin 3) (i j : Fin 2) :
    let s := nativeUVC3LatticeSlots 2 1 (by decide)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    HasSum (fun y : (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 2 =>
      let x := y.2.val ∘ s.symm
      let e : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr 0)), col)
      Q.sourcePrepared (k+1) [e] 2 (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α 0 (x ∘ Sum.inl) * jetWordMultiplier α y.1 0) *
        o4WardSamplingPhase 0 (rgIntegerDisplacement (x (.inr 0))))
      (Q.source (k+1) (0,col) i j) := by
  classical
  intro s α
  refine (packet9RouteB_singletonContact_hasSum col (Q.source (k+1)) i j 0 0).congr_fun ?_
  intro y
  dsimp only
  change _ * (jetSymbolPhase α 0 _ * jetWordMultiplier α y.1 0) * _ =
    _ * (jetSymbolPhase α 0 _ * jetWordMultiplier α y.1 0) * _
  rw [jetWordMultiplier_at_zero]
  split_ifs with h
  · rw [show y.1 = fun _ => JetMultiIndex.zero from h]
    rw [packet9RouteB_preparedSingleton_zeroJet_eq_contact]
  · simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
