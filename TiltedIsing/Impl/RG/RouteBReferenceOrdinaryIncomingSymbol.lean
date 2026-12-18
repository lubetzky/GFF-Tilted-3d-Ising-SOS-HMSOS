-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedOrdinaryFourier
public import TiltedIsing.Impl.RG.RouteBReferenceProjectedChildFactorial
public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import Mathlib.Tactic

/-! # The native ordinary symbol invariant from the prepared Fourier read -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- When the native ordinary grouping is the unprojected word table in the prepared
readout, the ordinary lattice kernel satisfies the native signed symbol invariant.
This applies at the seed of the derivative-Dirac track. -/
theorem packet9RouteB_nativeOrdinarySymbolInv_of_preparedIncoming
    {I : Fin 2 → Type*} [Countable (I 0)] (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    (j M : ℕ) (band : ℝ) (U : SourceWord → Raw)
    (K : JetKernel D.shell.p) (hValue : K.value = U [])
    (hK : K.ReferenceFlavorNeutral) {κK ρK sK : ℝ}
    (hκK : 0 ≤ κK) (hρK : 0 < ρK) (hsK : 0 < sK) (hFinite : K.FiniteAt κK ρK sK)
    (R κ : ℝ) (hr : 0 < R) (hκ : 0 < κ)
    (hNeutral : ∀ t, PlaneFlavourNeutral D (L.colors 0 t) ∨ Y 0 t = 0) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let tag := nativePositionGroupedWordIndex L hd
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
    let P : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (B q.1.val 0 q.2 Fin.elim0 E)) →
    Packet9RouteBPreparedIncomingOnBand D j band M U P →
    PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (Y 0) j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) K := by
  intro tag x P hMass hSet hIncoming
  letI : JetSamplingKernel := jetF54SamplingKernel D
  refine packet9RouteB_nativeOrdinarySymbolInv_of_groupedReadout L Y hd D B j K hK
    R κ hr hκ hNeutral hMass hSet ?_
  intro n he α u hα hu hTotal
  let f := n+2
  have hf : 2 ≤ f := by omega
  let μ : Slots f 0 → Plane := Sum.elim
    (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l)) Fin.elim0
  have hμ : μ = planeRetainedMomenta α u := by
    funext l
    rcases l with l | l
    · rfl
    · exact l.elim0
  have hRec : InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p α u l) +
      ∑ l : Fin 0, referenceWickAngularMomentum (Fin.elim0 l)) := by
    simp only [hTotal, Finset.sum_of_isEmpty, add_zero]
    exact ⟨0,0,by simp; rfl⟩
  have hIn := hIncoming f 0 hf he (Nat.zero_le _) α u Fin.elim0 Fin.elim0 hα hu
    (fun l => l.elim0) hRec
  simp only [Finset.sum_of_isEmpty, add_zero] at hIn
  have hPin (y : RGAnchoredPositionTuple (n+1)) :
      (y.val ∘ (nativeUVC3LatticeSlots f 0 hf).symm) ∘ Sum.inl = y.val := by
    funext l
    have hl : (nativeUVC3LatticeSlots f 0 hf).symm (.inl l) = l := Fin.ext rfl
    exact congrArg y.val hl
  simp only [Nat.add_zero, List.ofFn_zero, Finset.prod_of_isEmpty, mul_one, hPin] at hIn
  have hKRead := finiteSymbolHasSum hFinite hκK hρK hsK n α u
  rw [hValue] at hKRead
  have hRead := hKRead.unique hIn
  rw [ite_eq_left hTotal] at hRead
  have hCancel := routeB_projectedChildFactorial_cancel D B Fin.elim0 α μ
    (fun β => complexMeasure_isFiniteMeasure_variation _)
  rw [← hμ]
  exact hRead.trans (by simpa only [Nat.factorial_zero, Nat.cast_one, div_one, P, f] using hCancel)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
