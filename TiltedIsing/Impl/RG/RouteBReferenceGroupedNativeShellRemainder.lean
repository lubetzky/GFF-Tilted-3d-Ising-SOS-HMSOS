-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceExteriorShellCutIndex
import TiltedIsing.Impl.RG.RouteBReferenceNativeCarrySeries

/-! # Grouped outgoing remainder of the ordinary native shell -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The Taylor remainder of the grouped outgoing table is the normalized
native cut series. The grouping and the raw series both refer to the
actual native plane shell. -/
theorem packet9RouteB_groupedNativeShellRemainder_eq_of_hasSum
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (a : ∀ m, NativePositionLocalLabel m → ℂ)
    (V : SelectedPlaneWords) {f : ℕ} (he : Even f) (hf : 0 < f)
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
    ∀ z, HasSum (Sum.elim
      (fun t : I 0 => packet9RouteB_retainedCutReceiver D α p
        (nativePositionGroupedWordIndex L hd t).2 (L.directions 0 t) (Y 0 t))
      (fun q : Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (nativePositionGroupedWordIndex L hd ∘ t) =>
        packet9RouteB_nativeParentCutReceiver L Y hd D g j α p q.2.1 q.2.2)) z →
    receiverAction D V Fin.elim0 α p - receiverLocalAction D V Fin.elim0 α p =
      (nativeDivisor D g (j+1))⁻¹ ^ (f/2) * z := by
  intro O U hOut tag x hMass hSet hmC hmK z hZ
  let Lread (β : ReceiverLegs f) q := receiverLeaf D (V f 0 β Fin.elim0) (selectedPlaneDirections ∘ β) q
  let Tread (β : ReceiverLegs f) q := receiverLocal D (selectedPlaneDirections ∘ β) (V f 0 β Fin.elim0) q
  have hOutSum := packet9RouteB_nativeCarryReceiver_hasSum O U hOut D V he hf α p R κ hR hκ hMass hSet
  have hBranches := packet9RouteB_nativeShellReceiver_tsum_of_branches L D g j Y a α p hp
    (fun l => (tag l).2) (fun _ _ => rfl) hOutSum.summable hmC hmK
  have hCarry :
      (∑' i, packet9RouteB_retainedCutReceiver D α p
        (fun k => (L.colors 0 i k, receiverJet [] (by decide))) (L.directions 0 i) (Y 0 i)) =
      ∑' i : I 0, packet9RouteB_retainedCutReceiver D α p
        (nativePositionGroupedWordIndex L hd i).2 (L.directions 0 i) (Y 0 i) := by
    refine tsum_congr fun i => ?_
    apply packet9RouteB_retainedCutReceiver_eq_of_colors
    intro k
    rfl
  have hK := packet9RouteB_nativeOrdinaryCutReceiver_tsum_eq L Y hd D g j α p
  have hSum := hZ.tsum_eq
  rw [Summable.tsum_sum (hZ.summable.comp_injective Sum.inl_injective)
    (hZ.summable.comp_injective Sum.inr_injective)] at hSum
  change receiverAlt α p Lread - receiverAlt α p Tread = _
  have hAlt : receiverAlt α p Lread - receiverAlt α p Tread =
      receiverAlt α p (fun β q => Lread β q - Tread β q) := by
    simp only [receiverAlt, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hAlt, ← hOutSum.tsum_eq]
  exact hBranches.trans (congrArg ((nativeDivisor D g (j+1))⁻¹ ^ (f/2) * ·)
    ((congrArg₂ (· + ·) hCarry hK).trans hSum))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
