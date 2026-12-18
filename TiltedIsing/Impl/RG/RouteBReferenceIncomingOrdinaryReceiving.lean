-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceIncomingOrdinaryRaw
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryReceivingFourier
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryContactDifference
import Mathlib.Tactic.Ring

/-! # The conserved zero-source successor in the incoming Fourier induction -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Insert the ordinary contact difference into the receiving Fourier sum
and pass from the prepared raw successor to the selected receiving state. -/
theorem packet9RouteB_ordinaryIncoming_hasSum_of_contacts
    (A : AdaptedInfraredCutoffData) (Q : Item5PrimitivePrefix (physicalKernelChart A false))
    (g : ℝ) (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    (V T : SelectedPlaneWords) {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
      ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val) (Q.ordinaryPrefix j))
    let S := infraredScale D.shell (j+1)
    let ℓ := (Q.history (j+1)).1
    let L := JetKernel.localize D.shell.p S (B.localReadout S)
    let N := JetKernel.localize D.shell.p S ⟨ℓ.1,ℓ.2.1,0⟩
    let C := JetKernel.localize D.shell.p S ⟨0,0,ℓ.2.2⟩
    let w := ((1 + (Q.history (j+1)).2)⁻¹) ^ ((n+2)/2)
    let μ := planeRetainedMomenta α u
    let γ := planeColourOfLabel D ∘ α
    let p := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
    let I := (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1)
    let x (y : I) := y.2.val ∘ (nativeUVC3LatticeSlots (n+2) 0 (by omega)).symm ∘ Sum.inl
    let a (y : I) (l : Fin (n+2)) := (α l,y.1 l)
    let test (y : I) := jetSymbolPhase α u (x y) * jetWordMultiplier α y.1 u
    B.FiniteAt κ ρ s → (B.trim D.shell (j+1)).FiniteAt κ ρ s →
    SourceRGPhysicalMomenta D (j+1) α u →
    (Q.history (j+1)).2 = nativeStepRatio D g (j+1) →
    HasSum (fun y : I => orderedField (Q.paired j) (Q.sourcePrepared j) [] (n+2)
      (a y) (x y) * test y) (p * receiverAction D V Fin.elim0 γ μ) →
    w * (N.symbol (n+1) α u - L.symbol (n+1) α u) + C.symbol (n+1) α u =
      p * receiverAction D (selectedP180KineticSubtraction D g (j+1)) Fin.elim0 γ μ →
    receiverAction D (prepared D g (j+1) T) Fin.elim0 γ μ =
      receiverAction D (prepared D g (j+1) V) Fin.elim0 γ μ →
    HasSum (fun y : I => Q.sourcePrepared (j+1) [] (n+2) (a y) (x y) * test y)
      (p * receiverAction D (prepared D g (j+1) T) Fin.elim0 γ μ) := by
  intro D B S ℓ L N C w μ γ p I x a test hB hTrim hu hRatio hRaw hContacts hMatch
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hx (y : I) : x y = y.2.val := by
    funext l
    have hSlot : (nativeUVC3LatticeSlots (n+2) 0 (by omega)).symm (.inl l) = l :=
      Fin.ext rfl
    exact congrArg y.2.val hSlot
  have hSum := packet9RouteB_ordinaryReceiving_hasSum_of_untrimmed A Q j n α u hκ hρ hs
    (p * receiverAction D V Fin.elim0 γ μ) hB hTrim hu
    (by simpa only [test, hx] using hRaw)
  have hValue :
      w * (p * receiverAction D V Fin.elim0 γ μ - L.symbol (n+1) α u + N.symbol (n+1) α u) +
        C.symbol (n+1) α u = p * receiverAction D (prepared D g (j+1) T) Fin.elim0 γ μ := by
    rw [hMatch, packet9RouteB_preparedOrdinaryAction_eq_add_kinetic]
    have hw : w = (1 + nativeStepRatio D g (j+1))⁻¹ ^ ((n+2)/2) := by
      dsimp only [w]
      rw [hRatio]
    rw [← hw]
    calc
      _ = p * (w * receiverAction D V Fin.elim0 γ μ) +
          (w * (N.symbol (n+1) α u - L.symbol (n+1) α u) + C.symbol (n+1) α u) := by ring
      _ = _ := by rw [hContacts, mul_add]
  change HasSum _ (w * (p * receiverAction D V Fin.elim0 γ μ - L.symbol (n+1) α u +
    N.symbol (n+1) α u) + C.symbol (n+1) α u) at hSum
  rw [hValue] at hSum
  simpa only [test, hx] using hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
