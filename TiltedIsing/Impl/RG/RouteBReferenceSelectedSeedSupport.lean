-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredReceivingBilinear
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredZeroTransferSeed
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsFitting
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.Reference.W4MarkedReadSymbol
import TiltedIsing.Impl.Reference.W4MarkedLabelSum
import all TiltedIsing.Impl.RG.RouteBReferencePhaseZeroRun

/-! # Exact momentum support at the restored compact marked seed -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The restored shell-zero marked seed has only derivative-free field labels. -/
theorem restoredSeed_singleton_eq_zero_of_jet
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (e : CoefficientRgEdge) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (h : ¬ ∀ i, (a i).2 = JetMultiIndex.zero) :
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    X.sourcePrepared 0 [e] n a x = 0 := by
  classical
  intro X
  rw [X.sourcePrepared_zero_eq_endpoint rfl]
  change (packet8RouteBReferencePhaseZeroTaylorRun A b g (-c) V hfin).initial (e, []) n a x = 0
  unfold packet8RouteBReferencePhaseZeroTaylorRun routeBTaylorSeed packet8RouteBReferencePhaseZeroRun
  simp only [sourceRGRawNormalize, routeBReferencePhaseZeroSource, routeBSourceEndpoint]
  split_ifs
  · have hz π (y : Fin n → Pt) :
        routeBReferencePhaseZeroOrderedSource (physicalNativeShellChart A) b g (-c)
          (fun f m hf χ α => routeBReferenceUVMeasure (physicalNativeShellChart A) g V f m hf χ α
            (hfin f m hf χ α)) (e, []) n (a ∘ (π : Equiv.Perm (Fin n))) y = 0 := by
      have hπ : ¬ ∀ i, (a (π i)).2 = JetMultiIndex.zero :=
        fun h' => h fun i => by simpa only [Function.comp_apply, π.apply_symm_apply] using h' (π.symm i)
      simp [routeBReferencePhaseZeroOrderedSource, Function.comp_apply, hπ]
    simp [jetAntisymmetrize, hz]
  · simp

/-- On the compact seed's zero-transfer marginal, every off-zero reciprocal
sector of the conserving carrier vanishes. This is the support property
needed by the marked Wick comparison. -/
theorem routeBRestoredInitialOrdinaryQuartic_zeroTransferSeed_exactSupport_of_marginal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hGuard : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (e : Fin 3) (J : JetKernel (physicalKernelChart A false).p)
    (hFin : J.FiniteAt κ ρ s)
    (hPin : ∀ f hf χ α r,
      ∀ᵐ x ∂(V f 1 hf χ α r).variation, x (.inl ⟨0, by omega⟩) = 0) :
    let G := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n a x)
      (J.value n a x)) →
    J.ExactMomentumSupport (jetEnlargedSamplingRadius G 0) := by
  classical
  intro G X hJ k α q hCarrier hNonzero
  by_contra hNe
  have hNeutral := routeBRestoredInitialOrdinaryQuartic_zeroTransfer_neutral_of_marginal
    A b g c V hfin hV hGuard 0 e J hJ
  have hFlavor : (∑ i, referenceFlavorCharge (α i)) = 0 := by
    by_contra h
    exact hNonzero (hNeutral.symbol_eq_zero α q h)
  have hDeg : 2 ≤ k+1 ∧ Even (k+1) ∧ InfraredBalancedLabels α := by
    by_contra h
    apply hNonzero
    unfold JetKernel.symbol
    have hz (m : Fin (k+1) → JetMultiIndex) (y : RGAnchoredPositionTuple k) :
        J.value (k+1) (fun i => (α i,m i)) y.val = 0 := J.support _ _ h _
    simp only [hz, zero_mul, tsum_zero, Finset.sum_const_zero]
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  let f := n+2
  let a : Fin f → JetLeg := fun i => (α i,JetMultiIndex.zero)
  let E := nativeUVC3LatticeSlots f 1 hDeg.1
  let Q (i : Fin f) := jetLabelSign (α i) • q i
  let P (i : Fin (f+1-1+1)) := (E i).elim Q (fun _ => 0)
  have hTotal : (∑ i, infraredPhysicalMomenta (physicalKernelChart A false).p α q i) = ∑ i, P i := by
    have he (i : Fin f) :
        infraredPhysicalMomenta (physicalKernelChart A false).p α q i =
          infraredSignedMomentum (α i) ((physicalKernelChart A false).p (infraredLabelFlavor (α i))) + Q i := by
      by_cases h : (α i).val % 2 = 0 <;>
        simp [infraredPhysicalMomenta, infraredSignedMomentum, Q, jetLabelSign, h, add_comm]
    have hQ : (∑ i, P i) = ∑ i, Q i := by
      rw [Fintype.sum_equiv E P (Sum.elim Q (fun _ => 0)) (fun _ => rfl), Fintype.sum_sum_type]
      simp
    simp only [he, Finset.sum_add_distrib, hQ]
    change jetWordMomentum (physicalKernelChart A false).p a + _ = _
    rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hFlavor, zero_add]
  have hR : ∀ i, ‖P i‖ ≤ routeBReferenceSlotRadius G f 1 hDeg.1 b i := by
    intro i
    unfold P routeBReferenceSlotRadius
    cases E i with
    | inl l =>
      have hNorm : ‖Q l‖ = ‖q l‖ := by
        simp only [Q, jetLabelSign]
        split <;> simp
      exact hNorm.le.trans ((norm_le_momentumNorm_marked _).trans (hCarrier.1 l))
    | inr l => simpa using hb.le
  have hJ0 : ∀ y : RGAnchoredPositionTuple (n+1),
      HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] f a y.val)
        (J.value f a y.val) := fun y => hJ f a y.val
  have hPin0 (π : Equiv.Perm (Fin f)) χ r := hPin f hDeg.1 χ
    ((packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)) ∘ π) r
  have hLattice := routeBOrientedTaylorRun_prepared_hasSum_zero_of_reciprocal A b g c V hfin
    1 f le_rfl (by omega) (fun _ => e) a hDeg (fun _ => rfl) hb hbπ P
    (hTotal ▸ hCarrier.2) (hTotal ▸ hNe) hR hPin0
  have hJoint : HasSum (fun y : RGAnchoredPositionTuple (f+1-1) =>
      X.sourcePrepared 0 [(selectedPatchFourierCoord (y.val (E.symm (.inr 0))),e)]
        f a (fun i => y.val (E.symm (.inl i))) *
          ∏ i, o4WardSamplingPhase (P i) (rgIntegerDisplacement (y.val i))) 0 :=
    hLattice.congr_fun fun y => by
    have hWord : List.ofFn (fun i : Fin 1 => (selectedPatchFourierCoord (y.val (E.symm (.inr i))), e)) =
        [(selectedPatchFourierCoord (y.val (E.symm (.inr 0))),e)] := by
      simp [List.ofFn_succ]
    change X.sourcePrepared 0 [(selectedPatchFourierCoord (y.val (E.symm (.inr 0))),e)]
      f a (fun i => y.val (E.symm (.inl i))) * _ =
      (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0
        (List.ofFn (fun i : Fin 1 => (selectedPatchFourierCoord (y.val (E.symm (.inr i))), e)))
        f a (fun i => y.val (E.symm (.inl i))) * _
    have hInit (v : CoefficientRgEdge) : X.sourcePrepared 0 [v] =
        (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0 [v] := by
      rw [X.sourcePrepared_zero_eq_endpoint rfl, Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint _ rfl]
      rfl
    rw [hWord, hInit]
  have hZero := routeB_zeroTransferKernel_hasSum_of_jointFourier (X.sourcePrepared 0) J e n a P 0
    (by change P (E.symm (.inr 0)) = 0; simp [P]) hJ0 hJoint
  have hSym := hasSum_anchored_symbol_of_finiteAt hFin hκ hρ hs (n+1) α q
  have hEq := hSym.congr_fun (fun y => show J.value f a y.val *
      (∏ i, o4WardSamplingPhase (P (E.symm (.inl i))) (rgIntegerDisplacement (y.val i))) = _ from by
    simp only [P, E.apply_symm_apply, Sum.elim_inl, Q, ← markedSignedPhase_product]
    rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
    · simp [f, a, jetWordMultiplier]
    · intro m _ hm
      have hz (t : Pt) : X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] f
          (fun i => (α i,m i)) y.val = 0 :=
        restoredSeed_singleton_eq_zero_of_jet A b g c V hfin _ _ _ _
          (fun hm' => hm (funext hm'))
      have hv : J.value f (fun i => (α i,m i)) y.val = 0 :=
        (hJ f _ y.val).unique (hasSum_zero.congr_fun hz)
      rw [hv, zero_mul, zero_mul]
    · simp)
  exact hNonzero (hEq.unique hZero)

end TiltedIsing.Impl.RG.Packet3
