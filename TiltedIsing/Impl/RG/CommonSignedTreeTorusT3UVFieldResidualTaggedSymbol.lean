-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualPeriodPairing

/-! # Order-zero tagged symbols on the shifted receiving grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

/-- The quotient receiving symbol of the primitive-zero history family
is the pinned Fourier readout of the same signed plane histories. All
external jet multipliers remain in the finite outer sum. -/
theorem physicalT3_uvPlanarTaggedResidual_rowSymbol_eq_pinnedFourier_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → Raw)
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)] (τ : Fin 2 → AddChar Pt ℂ)
    (hτ : ∀ w x, ‖τ w x‖ = 1)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (c : Fin (n+2) → AddChar (Pt ⧸ Γ) ℂ) :
    let q j := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α j), c j)
    let F (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Pt) (j : OrderedFieldRoot) :=
      physicalT3NativeUVPlanarTaggedRoot g K 0 j (n+2) a (Fin.cons 0 x)
    let row (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Pt ⧸ Γ) :=
      ∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ l, finiteVolumeBBFGridRowPhase Γ τ (a l.succ).1 (u.1 l)) *
          F n a (finiteVolumeRelativeImageEquiv Γ _ (x,u.1)) u.2
    (∀ m : Fin (n+2) → JetMultiIndex,
      Summable (fun u : (Fin (n+1) → Pt) × OrderedFieldRoot =>
        ‖F n (fun j => (α j,m j)) u.1 u.2‖)) →
    finiteVolumeJetRowSymbol Γ row n α q =
      ∑ m : Fin (n+2) → JetMultiIndex,
        (∑' u : (Fin (n+1) → Pt) × OrderedFieldRoot,
          (∏ j, finiteVolumeJetChargeCharacter (α j.succ) (q j.succ) (u.1 j)) *
            F n (fun j => (α j,m j)) u.1 u.2) * jetWordMultiplier α m q := by
  intro q F row hMass
  unfold finiteVolumeJetRowSymbol
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_fintype]
  exact congrArg (fun z => z * jetWordMultiplier α m q)
    (physicalT3_uvPlanarPinnedRootImages_pairing_on_grid Γ τ hτ n
      (fun j => (α j,m j)) c (F n (fun j => (α j,m j))) (hMass m))

end TiltedIsing.Impl.RG.Packet3
