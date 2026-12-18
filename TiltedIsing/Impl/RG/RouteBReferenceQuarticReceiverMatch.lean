-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceQuarticNativeRegroup
public import TiltedIsing.Impl.RG.RouteBReferenceNativeShellQuartic
public import TiltedIsing.Impl.RG.RouteBReferencePreparedExterior
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # The prepared quartic receiver at conserved momenta -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "canonical" => nativePositionLocalQuarticColors

private theorem preparedQuarticLocal_eq
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (W : SelectedPlaneWords)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane) :
    receiverLocalAction D (prepared D g j W) Fin.elim0 α μ =
      (nativeDivisor D g j)⁻¹ ^ 2 * receiverLocalAction D W Fin.elim0 α μ := by
  rw [packet9RouteB_receiverLocalAction_quartic, packet9RouteB_receiverLocalAction_quartic,
    Finset.mul_sum, nativeDivisor_eq_one_add_stepRatio]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [prepared, Nat.reduceDiv, sub_zero, smul_apply, smul_eq_mul]
  ring

/-- The quartic local read matches the prescribed outgoing contact when
the generated cut read has been regrouped at the undivided divisor. -/
theorem packet9RouteB_preparedQuarticLocal_eq_of_nativeContact
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V W : SelectedPlaneWords)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane) :
    let C (ζ : ℂ) := nativePositionShellTaylorContacts L (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) ζ Y 0 (.inr canonical)
    HasSum (finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U
      (.inr canonical)) (C 1) →
    HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
          (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
        (receiverLocalAction D W Fin.elim0 α μ) →
    C (nativeDivisor D g (j+1)) =
      nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr canonical) →
    receiverLocalAction D V Fin.elim0 α μ =
      (∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr (α ∘ π))) →
    receiverLocalAction D V Fin.elim0 α μ =
      receiverLocalAction D (prepared D g (j+1) W) Fin.elim0 α μ := by
  classical
  intro C hC hW hNative hV
  have hscale : C (nativeDivisor D g (j+1)) = (nativeDivisor D g (j+1))⁻¹ ^ 2 * C 1 := by
    exact nativePositionShellTaylorContacts_eq_rescale L (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y 0 (.inr canonical)
  rw [preparedQuarticLocal_eq, packet9RouteB_generatedQuarticLocal_eq_of_cutSum D g j U W α μ
    (C 1) hC hW, ← mul_left_comm, ← hscale]
  rw [hV, hNative, nativePositionQuarticContactSign_canonical, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 4))) _ _ fun π => ?_
  have hiff : α ∘ π = canonical ↔ α = canonical ∘ π.symm := by
    constructor
    · intro h
      funext k
      simpa using congrFun h (π.symm k)
    · intro h
      funext k
      simpa using congrFun h (π k)
  change (π.sign : ℂ) * nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr (α ∘ π)) =
    (if α = canonical ∘ π.symm then ((π⁻¹).sign : ℂ) else 0) *
      nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr canonical)
  by_cases hπ : α ∘ π = canonical
  · rw [ite_eq_left (hiff.mp hπ), Equiv.Perm.sign_inv, hπ]
  · rw [ite_eq_right (mt hiff.mpr hπ), zero_mul]
    simp [nativePositionPrescribedOrdinaryContacts, hπ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
