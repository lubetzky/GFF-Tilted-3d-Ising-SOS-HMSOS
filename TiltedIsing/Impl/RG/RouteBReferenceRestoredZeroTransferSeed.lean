-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedFourier
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferKernel
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # The zero-transfer singleton at the restored Route B seed -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The Fourier test of the shell-zero singleton after summing the source
position. The ordinary quartic restore leaves this marked input unchanged. -/
theorem routeBRestoredInitialOrdinaryQuartic_zeroTransferSeed_hasSum_of_marginal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (e : Fin 3) (n : ℕ) (a : Fin (n+2) → JetLeg)
    (hf : Even (n+2) ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (n+2+1-1+1) → ℝ × ℝ) (hsum : ∑ i, q i = 0) :
    let G := physicalNativeShellChart A
    let hn : 2 ≤ n+2 := by omega
    let hBalanced : 2 ≤ n+2 ∧ Even (n+2) ∧ InfraredBalancedLabels (fun i => (a i).1) :=
      ⟨hn, hf⟩
    let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let α := packet7C3SeedLabelEquiv G (n+2) (fun i => referenceTorus_jetToLabel (a i).1)
    let s := nativeUVC3LatticeSlots (n+2) 1 hn
    let p := routeBReferenceFieldPerm (m := 1) hn
    let W π χ := routeBReferenceUVMeasure G g V (n+2) 1 hn χ (α ∘ π) (hfin (n+2) 1 hn χ (α ∘ π))
    ∀ (J : JetKernel (physicalKernelChart A false).p),
      (∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius G (n+2) 1 hBalanced.1 b i) →
      q (s.symm (.inr 0)) = 0 →
      (∀ (π : Equiv.Perm (Fin (n+2))) χ k,
        ∀ᵐ x ∂(V (n+2) 1 hn χ (α ∘ π) k).variation, x (.inl 0) = 0) →
      (∀ y : RGAnchoredPositionTuple (n+1),
        HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] (n+2) a y.val)
          (J.value (n+2) a y.val)) →
      let weight (χ : Fin 1 → Bool) :=
        ∏ i, (-c ((fun _ : Fin 1 => e) i) (referenceLatticeOrientedFlavor G (if χ i then 0 else 1))) /
          ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
      let N := (1 + nativeStepRatio G g 0)⁻¹ ^ ((n+2) / 2) *
        (((n+2).factorial : ℂ) * (packet7C3SeedPhysicalFactor G (n+2) : ℂ))
      HasSum (fun y : RGAnchoredPositionTuple (n+1) => J.value (n+2) a y.val *
        ∏ i, o4WardSamplingPhase (q (s.symm (.inl i))) (rgIntegerDisplacement (y.val i)))
        (N * (((n+2).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n+2)), (Equiv.Perm.sign π : ℂ) *
          ∑ χ, weight χ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
            ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q (p π i)))
            (x (s i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W π χ])) := by
  intro G hn hBalanced X α s p W J hq hzero hpin hJ weight N
  apply routeB_zeroTransferKernel_hasSum_of_jointFourier (X.sourcePrepared 0) J e n a q _ hzero hJ
  have h := routeBOrientedTaylorRun_prepared_hasSum A b g c V hfin
    1 (n+2) le_rfl (by omega) (fun _ => e) a hBalanced ha hb hbπ q hsum hq hpin
  refine h.congr_fun fun y => ?_
  have hWord (t : Pt) : List.ofFn (fun _ : Fin 1 => (selectedPatchFourierCoord t,e)) =
      [(selectedPatchFourierCoord t,e)] := by simp
  have hInit (v : CoefficientRgEdge) :
      X.sourcePrepared 0 [v] =
        (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0 [v] := by
    rw [X.sourcePrepared_zero_eq_endpoint rfl,
      Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint _ rfl]
    rfl
  have hw : List.ofFn (fun i : Fin 1 => (selectedPatchFourierCoord (y.val (s.symm (.inr i))), e)) =
      [(selectedPatchFourierCoord (y.val (s.symm (.inr 0))),e)] := by
    have he : (fun i : Fin 1 => (selectedPatchFourierCoord (y.val (s.symm (.inr i))), e)) =
        fun _ : Fin 1 => (selectedPatchFourierCoord (y.val (s.symm (.inr 0))),e) :=
      funext fun i => congrArg (fun k => (selectedPatchFourierCoord (y.val (s.symm (.inr k))), e))
        (Subsingleton.elim i 0)
    rw [he, hWord]
  change X.sourcePrepared 0 [(selectedPatchFourierCoord (y.val (s.symm (.inr 0))),e)]
    (n+2) a (fun i => y.val (s.symm (.inl i))) * _ =
      (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0
        (List.ofFn fun i : Fin 1 => (selectedPatchFourierCoord (y.val (s.symm (.inr i))), e))
        (n+2) a (fun i => y.val (s.symm (.inl i))) * _
  rw [hw, hInit]

end TiltedIsing.Impl.RG.Packet3
