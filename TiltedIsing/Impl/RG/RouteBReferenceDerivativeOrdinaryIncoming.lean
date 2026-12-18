-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryContacts
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary

/-! # Ordinary incoming Fourier reads on the full reciprocal carrier -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The zero-source specialization of the selected incoming Fourier read.
The grouped prepared plane rows supply the conserved branch through the
ordinary receiving symbol invariant. Exact momentum support of the same
sampled kernel supplies the zero value at nonzero reciprocal transfer. -/
theorem packet9RouteB_derivativeOrdinaryIncoming_of_groupedRead_and_exactSupport
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    {I : Type*} (deg : I → ℕ) (colour : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2)) (rows : ∀ l, VM (deg l) 0)
    (K : JetKernel D.shell.p) (Q : SourceWord → Raw) (hQ : Q [] = K.value)
    (B : SelectedPlaneWords)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s)
    (hSupport : K.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hInv : PlaneLeafSymbolInv D deg colour dirs rows j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) K)
    (hGroup : ∀ n, Even (n+2) → ∀ (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ),
      HasSum (fun l => planeLabelTerm D deg colour dirs rows (n+2) l α u)
        (receiverAction D B Fin.elim0 (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u))) :
    ∀ f (hf : 2 ≤ f), Even f → ∀ (α : Fin f → Fin 4)
      (p : Fin f → ℝ × ℝ) (ζ : Fin 0 → ReferenceSamplingPlane) (c₀ : Fin 0 → Fin 3),
      (∑ l, referenceFlavorCharge (α l)) = 0 →
      (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell j) →
      let ξ (l : Fin 0) := referenceWickAngularMomentum (ζ l)
      let charge := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ l, ξ l
      InfraredReciprocalMomentum charge →
      let e := nativeUVC3LatticeSlots f 0 hf
      HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+0-1) =>
        let x : Fin f ⊕ Fin 0 → Pt := y.2.val ∘ e.symm
        let u (l : Fin 0) : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr l)), c₀ l)
        Q (List.ofFn u) f (fun l => (α l, y.1 l)) (x ∘ Sum.inl) *
          (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
          ∏ l, o4WardSamplingPhase (ξ l) (rgIntegerDisplacement (x (.inr l))))
        (if charge = 0 then ((f.factorial : ℂ) / ((0 : ℕ).factorial : ℂ)) *
          (packet7C3SeedPhysicalFactor D f : ℂ) *
            ∑ δ : Fin f → JetMultiIndex,
              let β l := routeBVacuumJetLegEquiv D (α l, δ l)
              receiverLeaf D (routeBReceiverAlternated B f 0 β c₀)
                (selectedPlaneDirections ∘ β)
                (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l)) ζ)
          else 0) := by
  intro f hf he α p ζ c₀ _ hBand ξ charge hRec e
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hf
  have hf' : f = n + 2 := by omega
  clear hn
  subst f
  have hCharge : charge = ∑ l, infraredPhysicalMomenta D.shell.p α p l := by
    simp [charge]
  have hz : ζ = Fin.elim0 := funext (fun i => i.elim0)
  have hc : c₀ = Fin.elim0 := funext (fun i => i.elim0)
  rw [hCharge]
  simp only [List.ofFn_zero, Finset.prod_of_isEmpty, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one, hz, hc]
  by_cases hZero : (∑ l, infraredPhysicalMomenta D.shell.p α p l) = 0
  · rw [ite_eq_left hZero]
    exact packet9RouteB_ordinaryIncoming_conserved_of_symbolInv_and_groupedRead
      D j n deg colour dirs rows K Q hQ B α p hκ hρ hs hK hInv hBand hZero
      (fun _ => complexMeasure_isFiniteMeasure_variation _) (hGroup n he α p)
  · rw [ite_eq_right hZero]
    have hCarrier : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α p :=
      ⟨fun i => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hBand i)).le,
        hCharge ▸ hRec⟩
    have hSymbol : K.symbol (n+1) α p = 0 := by
      by_contra h
      exact hZero (hSupport (n+1) α p hCarrier h)
    have hSum := finiteSymbolHasSum hK hκ hρ hs n α p
    rw [hSymbol] at hSum
    have hPin (y : RGAnchoredPositionTuple (n+1)) : (y.val ∘ e.symm) ∘ Sum.inl = y.val := by
      funext l
      exact congrArg y.val (Fin.ext rfl)
    exact hSum.congr_fun fun y => by rw [hQ, hPin]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
