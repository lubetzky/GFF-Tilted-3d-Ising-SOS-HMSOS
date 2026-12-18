-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOutgoingReceiverFourier
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExhaustionEnvelope

/-! # The ordinary raw symbol for the selected incoming induction -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- At zero sources the conserved outgoing Fourier sum is the symbol of
the canonical ordinary integration on the same prefix. -/
theorem packet9RouteB_ordinaryRawSymbol_of_outgoingFourier
    (A : AdaptedInfraredCutoffData) (Q : Item5PrimitivePrefix (physicalKernelChart A false))
    (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    (V : SelectedPlaneWords) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let K := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
      ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val) (Q.ordinaryPrefix j))
    let μ : Slots (n+2) 0 → Plane :=
      Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l)) Fin.elim0
    let I := (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1)
    let x (y : I) := y.2.val ∘ (nativeUVC3LatticeSlots (n+2) 0 (by omega)).symm
    let a (y : I) (l : Fin (n+2)) := (α l, y.1 l)
    HasSum (fun y : I => orderedField (Q.paired j) (Q.sourcePrepared j) [] (n+2)
        (a y) (x y ∘ Sum.inl) *
        (jetSymbolPhase α u (x y ∘ Sum.inl) * jetWordMultiplier α y.1 u))
      ((packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
        receiverAction D V Fin.elim0 (planeColourOfLabel D ∘ α) μ) →
    K.symbol (n+1) α u =
      (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
        receiverAction D V Fin.elim0 (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u) := by
  intro D K μ I x a hRaw
  have hPin (y : I) : x y ∘ Sum.inl = y.2.val := by
    funext l
    have hSlot : (nativeUVC3LatticeSlots (n+2) 0 (by omega)).symm (.inl l) = l := Fin.ext rfl
    exact congrArg y.2.val hSlot
  simp only [hPin, Q.orderedField_nil_eq_ordinaryIntegration j] at hRaw
  have hμ : μ = planeRetainedMomenta α u := by
    funext l
    rcases l with l | l
    · rfl
    · exact l.elim0
  rw [← hμ, ← hRaw.tsum_eq, hRaw.summable.tsum_prod, tsum_fintype]
  simp only [a, K, JetKernel.symbol, ← tsum_mul_right, mul_assoc, jetSymbolPhase] <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
