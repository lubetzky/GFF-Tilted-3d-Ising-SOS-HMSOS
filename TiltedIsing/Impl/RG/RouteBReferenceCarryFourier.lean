-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

/-! # The carry term on the outgoing Fourier band -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The carry root uses the complete incoming Fourier readout on the smaller
outgoing band, with the complete summed receiver on the conserved branch. -/
theorem packet9RouteB_carryFieldFourier_hasSum
    (D : AdaptedInfraredCutoffData) (j M : ℕ) (band : ℝ)
    (G : JetKernelOneStepPairingData D.shell.p) (U : SourceWord → Raw) (B : SelectedPlaneWords)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : m ≤ M)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hNeutral : (∑ l, referenceFlavorCharge (α l)) = 0)
    (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band) :
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    InfraredReciprocalMomentum total →
    let slots := nativeUVC3LatticeSlots f m hf
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1) =>
      let x := y.2.val ∘ slots.symm
      let e := List.ofFn (fun l => (selectedPatchFourierCoord (x (.inr l)),col l))
      orderedFieldRoot G U e (.inl ()) f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        ((jetSymbolPhase α u (x ∘ Sum.inl) * jetWordMultiplier α y.1 u) *
          ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x (.inr l)))))
      (if total = 0 then ((f.factorial : ℂ) / (m.factorial : ℂ)) *
        (packet7C3SeedPhysicalFactor D f : ℂ) *
          ∑ δ : Fin f → JetMultiIndex,
            let β l := routeBVacuumJetLegEquiv D (α l, δ l)
            receiverLeaf D (B f m β col) (selectedPlaneDirections ∘ β)
              (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
                (fun l => referenceWickCenterMomentum (η l)))
        else 0) := by
  intro total hRec slots
  have hScale : infraredScale D.shell (j+1) ≤ infraredScale D.shell j := by
    rw [infraredScale_succ]
    exact div_le_self (div_pos D.shell.dStar.property (by positivity)).le (by norm_num)
  have hRead := hIncoming f m hf he hm α u (fun l => referenceWickCenterMomentum (η l)) col hNeutral
    (fun l => (hu l).trans_le (mul_le_mul_of_nonneg_left hScale (by norm_num)))
    (fun l => by simpa only [referenceWickAngularMomentum_center] using hη l)
  simp only [referenceWickAngularMomentum_center] at hRead
  have h := hRead hRec
  refine h.congr_fun fun y => ?_
  simp only [orderedFieldRoot, mul_assoc]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
