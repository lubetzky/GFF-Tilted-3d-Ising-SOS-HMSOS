-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeShellLocal
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Vanishing quadratic local read on the outgoing native track -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem zero_under_word_cast {q v : SelectedScalarInputWord} (h : q = v) :
    cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) h)
      (0 : VM q.1.val 0) = 0 := by
  subst v
  rfl

/-- The grouped native shell has zero quadratic local read when the
stored ordinary contacts are the native prescribed quartic contacts. -/
theorem packet9RouteB_groupedNativeShellLocal_quadratic_zero
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    [Countable (NativePositionShellLabel L (C := NativePositionLocalLabel) 0)] :
    let O := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let a := nativePositionPrescribedContacts D g 1 (j+1)
    let U := nativePositionShellRowsP L nativePositionLocalWordLabels D g j Y a
    ∀ (hOut : ∀ t k, (O.directions 0 t k).length ≤ 2),
    let tag := nativePositionGroupedWordIndex O hOut
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (U 0 t.val)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (V q.1.val 0 q.2 Fin.elim0 E)) →
    ∀ (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane),
      receiverLocalAction D V Fin.elim0 α p = 0 := by
  intro O a U hOut tag x hMass hSet α p
  have hRead (β : ReceiverLegs 2) (v : Slots 2 0 → Plane) :
      receiverLocal D (selectedPlaneDirections ∘ β) (V 2 0 β Fin.elim0) v = 0 := by
    let q : SelectedScalarInputWord := ⟨⟨2,even_two,by decide⟩,β⟩
    have h := packet9RouteB_groupedNativeShellLocal_eq_contacts L Y D g j a V R κ hR hκ
      hOut q (hMass q) (hSet q) v
    change _ = ∑' l : {l : NativePositionLocalLabel 0 // tag (.contact l) = q},
      receiverLocal D (selectedPlaneDirections ∘ q.2) (x q ⟨.contact l.val,l.property⟩) v at h
    rw [h]
    suffices hzero : ∀ l : {l : NativePositionLocalLabel 0 // tag (.contact l) = q},
        receiverLocal D (selectedPlaneDirections ∘ q.2) (x q ⟨.contact l.val,l.property⟩) v = 0 by
      simp only [hzero, tsum_zero]
    intro l
    have hAmplitude : a 0 l.val = 0 := by
      obtain ⟨l,hl⟩ := l
      rcases l with γ | γ
      · rfl
      · have hDegree := congrArg (fun w : SelectedScalarInputWord => w.1.val) hl
        change (4 : ℕ) = 2 at hDegree
        omega
    have hX : x q ⟨.contact l.val,l.property⟩ = 0 := by
      unfold x
      have hU : U 0 (.contact l.val) = 0 := by
        change VectorMeasure.dirac 0 (a 0 l.val) = 0
        simp [hAmplitude]
      rw [hU]
      exact zero_under_word_cast l.property
    simp [hX, receiverLocal, planeTrimLocal, planeFirstMoment]
  simp [receiverLocalAction, receiverAlt, hRead]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
