-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
import TiltedIsing.Impl.RG.RouteBReferenceIncomingConstantMomentum

/-! # The label-indexed incoming readout on physical momenta -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The label-indexed incoming clause supplies the
angular-momentum form of the exact Fourier readout. The conversion
retains every source ordinal and each fixed independent field jet. -/
theorem packet9RouteB_preparedIncomingOnBand_of_labelReadout
    (D : AdaptedInfraredCutoffData) (j M : ℕ) (b : ℝ)
    (U : SourceWord → Raw) (W : SelectedPlaneWords)
    (hRead : ∀ n, n ≤ M → ∀ (col : Fin n → Fin 3) f (hf : 2 ≤ f), Even f →
      ∀ χ τ : Fin f → Bool,
      let α l := ((routeBVacuumJetLegEquiv D).symm ((χ l, τ l), JetMultiIndex.zero)).1
      (∑ l, referenceFlavorCharge (α l)) = 0 →
      ∀ (p : Fin f → ℝ × ℝ) (η : Fin n → ℝ × ℝ),
      (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell j) →
      (∀ i, ‖η i‖ ≤ b) →
      let z := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ i, η i
      InfraredReciprocalMomentum z →
      let s := nativeUVC3LatticeSlots f n hf
      let μ := Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l))
        (referenceWickCenterMomentum ∘ η)
      HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1) =>
        let x := y.2.val ∘ s.symm
        let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
        U (List.ofFn e) f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
          (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
          ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (x (.inr i))))
        (if z = 0 then ((f.factorial : ℂ) / n.factorial) * (packet7C3SeedPhysicalFactor D f : ℂ) *
          ∑ δ : Fin f → JetMultiIndex,
            let β := fun l => ((χ l, τ l), δ l)
            receiverLeaf D (W f n β col) (selectedPlaneDirections ∘ β) μ
         else 0)) :
    Packet9RouteBPreparedIncomingOnBand D j b M U W := by
  intro f n hf he hn α p ζ col hCharge hp hBand ξ z hRecip
  let β (l : Fin f) := (routeBVacuumJetLegEquiv D (α l, JetMultiIndex.zero)).1
  let χ (l : Fin f) := (β l).1
  let τ (l : Fin f) := (β l).2
  have hα : (fun l => ((routeBVacuumJetLegEquiv D).symm ((χ l, τ l), JetMultiIndex.zero)).1) = α :=
    funext fun l => routeBVacuumZeroJetLabel_decode D (α l)
  have h := hRead n hn col f hf he χ τ
  dsimp only at h
  have hαAt := congrFun hα
  simp only [hαAt] at h
  have h' := h hCharge p (referenceWickAngularMomentum ∘ ζ) hp hBand hRecip
  have hLeg (δ : Fin f → JetMultiIndex) (l : Fin f) :
      ((χ l, τ l), δ l) = routeBVacuumJetLegEquiv D (α l,δ l) := rfl
  have hζ : referenceWickCenterMomentum ∘ (referenceWickAngularMomentum ∘ ζ) = ζ :=
    funext fun l => referenceWickCenterMomentum_angular (ζ l)
  simp only [hLeg, hζ] at h'
  exact h'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
