-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedNativeShellRemainder
public import TiltedIsing.Impl.RG.RouteBReferencePreparedExterior

/-! # Matching the complete ordinary receiver from its local and remainder reads -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The prepared ordinary receiver matches the grouped native track at
the conserved tuple when the generated cut sum and the local read agree. -/
theorem packet9RouteB_groupedNativeShellReceiver_eq_of_local_and_cutSum
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (a : ∀ m, NativePositionLocalLabel m → ℂ)
    (V W : SelectedPlaneWords) {f : ℕ} (he : Even f) (hf : 0 < f)
    (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane) (hp : ∑ k, p k = 0)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    [Countable (NativePositionShellLabel L (C := NativePositionLocalLabel) 0)] :
    let O := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let U := nativePositionShellRowsP L nativePositionLocalWordLabels D g j Y a
    ∀ (hOut : ∀ t k, (O.directions 0 t k).length ≤ 2),
    let tag := nativePositionGroupedWordIndex O hOut
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (U 0 t.val)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (V q.1.val 0 q.2 Fin.elim0 E)) →
    (∀ i k l, Integrable (fun x : Pos (L.degree 0 i) 0 => ‖x k - x l‖ ^ 2) (Y 0 i).variation) →
    (∀ q : Packet9RouteBNativeOrdinaryCut L, ∀ k l, Integrable
      (fun x : Pos q.2.2.val.degree 0 => ‖x k - x l‖ ^ 2)
        (packet9RouteB_nativeOrdinaryCutRow L D g j Y q).variation) →
    (∀ (β : ReceiverLegs f) k l, Integrable (fun x => ‖x k - x l‖) (W f 0 β Fin.elim0).variation) →
    HasSum (Sum.elim
      (fun t : I 0 => packet9RouteB_retainedCutReceiver D α p
        (nativePositionGroupedWordIndex L hd t).2 (L.directions 0 t) (Y 0 t))
      (fun q : Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (nativePositionGroupedWordIndex L hd ∘ t) =>
        packet9RouteB_nativeParentCutReceiver L Y hd D g j α p q.2.1 q.2.2))
      (receiverAction D W Fin.elim0 α p - receiverLocalAction D W Fin.elim0 α p) →
    receiverLocalAction D V Fin.elim0 α p =
      receiverLocalAction D (prepared D g (j+1) W) Fin.elim0 α p →
    receiverAction D V Fin.elim0 α p =
      receiverAction D (prepared D g (j+1) W) Fin.elim0 α p := by
  intro O U hOut tag x hMass hSet hmCarry hmWick hmW hSum hLocal
  have hNative := packet9RouteB_groupedNativeShellRemainder_eq_of_hasSum L Y hd D g j a V
    he hf α p hp R κ hR hκ hOut hMass hSet hmCarry hmWick _ hSum
  have hPrepared := packet9RouteB_preparedExteriorRemainder_eq D g (j+1) W Fin.elim0 α p hmW
  rw [hLocal, ← hPrepared] at hNative
  exact sub_left_inj.mp hNative

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
