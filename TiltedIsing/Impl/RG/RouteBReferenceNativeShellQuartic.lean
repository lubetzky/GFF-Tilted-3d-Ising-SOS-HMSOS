-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeShellLocal
public import TiltedIsing.Impl.RG.RouteBReferenceLocalizedQuarticRead
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Quartic Taylor contacts in the grouped outgoing native shell -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Grouping the outgoing native shell gives the alternating sum of its
stored quartic contact amplitudes on the ordinary zero-jet fibre. -/
theorem packet9RouteB_groupedNativeShellLocal_quartic
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (a : ∀ m, NativePositionLocalLabel m → ℂ)
    (V : SelectedPlaneWords) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    [Countable (NativePositionShellLabel L (C := NativePositionLocalLabel) 0)] :
    let O := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let U := nativePositionShellRowsP L nativePositionLocalWordLabels D g j Y a
    ∀ (hOut : ∀ t k, (O.directions 0 t k).length ≤ 2),
    let tag := nativePositionGroupedWordIndex O hOut
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (U 0 t.val)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (V q.1.val 0 q.2 Fin.elim0 E)) →
    ∀ (α : Fin 4 → Bool × Bool) (p : Slots 4 0 → Plane),
      receiverLocalAction D V Fin.elim0 α p =
        ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) * a 0 (.inr (α ∘ π)) := by
  classical
  intro O U hOut tag x hMass hSet α p
  rw [packet9RouteB_receiverLocalAction_quartic]
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  let β : Fin 4 → Bool × Bool := α ∘ π
  let l : NativePositionLocalLabel 0 := .inr β
  let q : SelectedScalarInputWord := ⟨⟨4, by decide, by decide⟩, fun k => (β k, JetMultiIndex.zero)⟩
  have hTag (γ : Fin 4 → Bool × Bool) :
      tag (.contact (.inr γ)) =
        (⟨q.1, fun k => (γ k, JetMultiIndex.zero)⟩ : SelectedScalarInputWord) := by
    change (⟨q.1, fun k => (γ k, receiverJet [] _)⟩ : SelectedScalarInputWord) = _
    rfl
  let root : {l : NativePositionLocalLabel 0 // tag (.contact l) = q} := ⟨l,hTag β⟩
  have hOnly (w : {l : NativePositionLocalLabel 0 // tag (.contact l) = q}) : w = root := by
    apply Subtype.ext
    obtain ⟨w,hw⟩ := w
    rcases w with γ | γ
    · have hd := congrArg (fun v : SelectedScalarInputWord => v.1.val) hw
      change (2 : ℕ) = 4 at hd
      omega
    · rw [hTag γ] at hw
      change (Sum.inr γ : NativePositionLocalLabel 0) = .inr β
      have hz : (fun k => (γ k, JetMultiIndex.zero)) = fun k => (β k, JetMultiIndex.zero) :=
        eq_of_heq (Sigma.mk.inj_iff.mp hw).2
      exact congrArg Sum.inr (funext fun k => congrArg Prod.fst (congrFun hz k))
  have h := packet9RouteB_groupedNativeShellLocal_eq_contacts L Y D g j a V R κ hR hκ
    hOut q (hMass q) (hSet q) p
  have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ q.2) = 0 := by
    simp [q, selectedPlaneDirections, ordinaryJetOrder, JetMultiIndex.zero]
  have hRoot : x q ⟨.contact root.val, root.property⟩ =
      VectorMeasure.dirac 0 (a 0 l) := rfl
  change receiverLocal D (selectedPlaneDirections ∘ q.2) (V 4 0 q.2 Fin.elim0) p =
    ∑' w : {l : NativePositionLocalLabel 0 // tag (.contact l) = q},
      receiverLocal D (selectedPlaneDirections ∘ q.2) (x q ⟨.contact w.val,w.property⟩) p at h
  rw [tsum_eq_single root (fun w hw => (hw (hOnly w)).elim), hRoot] at h
  change receiverLocal (f := 4) D (selectedPlaneDirections ∘ q.2) (V 4 0 q.2 Fin.elim0) p =
    receiverLocal (f := 4) D (selectedPlaneDirections ∘ q.2) (VectorMeasure.dirac 0 (a 0 l)) p at h
  change V 4 0 q.2 Fin.elim0 Set.univ = a 0 l
  simpa only [receiverLocal, planeTrimLocal, hOrder, eq_self, and_self, ite_true,
    VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
