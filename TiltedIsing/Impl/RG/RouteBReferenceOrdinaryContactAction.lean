-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryContactDifference
import TiltedIsing.Impl.RG.RouteBReferencePlaneSeedNeutral
import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf

/-! # Ordinary contact actions at a fixed receiving momentum -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The kinetic atoms used to prepare ordinary words have zero exterior action
on a charged word in every receiving shell. -/
theorem packet9RouteB_kineticAction_eq_zero_of_charged
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {f : ℕ}
    (α : Fin f → Fin 4) (μ : Slots f 0 → Plane)
    (hCharge : (∑ l, referenceFlavorCharge (α l)) ≠ 0) :
    receiverAction D (selectedP180KineticSubtraction D g j) Fin.elim0
      (planeColourOfLabel D ∘ α) μ = 0 := by
  classical
  unfold receiverAction receiverAlt
  refine Finset.sum_eq_zero fun π _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun β _ => ?_
  split_ifs with hMatch
  · have hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) := by
      intro hNeutral
      apply hCharge
      change (∑ l, referenceFlavorCharge (labelOfColour D ((β l).1))) = 0 at hNeutral
      have hLeg (l : Fin f) : (β l).1 = planeColourOfLabel D (α (π l)) :=
        congrFun hMatch l
      calc
        (∑ l, referenceFlavorCharge (α l)) = ∑ l, referenceFlavorCharge (α (π l)) :=
          (Equiv.sum_comp π (fun l => referenceFlavorCharge (α l))).symm
        _ = ∑ l, referenceFlavorCharge (labelOfColour D ((β l).1)) :=
          Finset.sum_congr rfl fun l _ => by rw [hLeg l, labelOfColour_planeColourOfLabel]
        _ = 0 := hNeutral
    have hZero : selectedP180KineticSubtraction D g j f 0 β Fin.elim0 = 0 :=
      packet9RouteBReference_prepared_eq_zero_of_not_neutral D g j _ β Fin.elim0 hβ rfl
    simp [hZero, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
  · rw [zero_mul]

/-- The charged successor symbol agrees with the prepared action of any raw
receiver identified by the untrimmed symbol at the tested momentum. -/
theorem packet9RouteB_preparedOrdinarySymbol_of_charged
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j n : ℕ)
    (K B : JetKernel D.shell.p) (V : SelectedPlaneWords)
    (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    (hK : K.ReferenceFlavorNeutral) (hB : B.ReferenceFlavorNeutral)
    (hCharge : (∑ l, referenceFlavorCharge (α l)) ≠ 0) :
    let γ := planeColourOfLabel D ∘ α
    let μ := planeRetainedMomenta α u
    let p := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
    K.symbol (n+1) α u = p * receiverAction D V Fin.elim0 γ μ →
    B.symbol (n+1) α u = p * receiverAction D (prepared D g j V) Fin.elim0 γ μ := by
  intro γ μ p hRaw
  have hZero := (symbol_eq_zero_of_not_flavorNeutral K hK α u hCharge).symm.trans hRaw
  rw [symbol_eq_zero_of_not_flavorNeutral B hB α u hCharge,
    packet9RouteB_preparedOrdinaryAction_eq_add_kinetic,
    packet9RouteB_kineticAction_eq_zero_of_charged D g j α μ hCharge, add_zero,
    mul_left_comm, ← hZero, mul_zero]

/-- A generated raw read and an arbitrary raw read with the same scaled
symbol give the same scaled successor action after preparation. -/
theorem packet9RouteB_preparedOrdinaryAction_eq_of_raw_reads
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {f : ℕ} (U V : SelectedPlaneWords)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (p : ℂ)
    (hRaw : p * receiverAction D U Fin.elim0 α μ = p * receiverAction D V Fin.elim0 α μ) :
    p * receiverAction D (prepared D g j U) Fin.elim0 α μ =
      p * receiverAction D (prepared D g j V) Fin.elim0 α μ := by
  simp only [packet9RouteB_preparedOrdinaryAction_eq_add_kinetic, mul_add]
  congr 1
  calc
    _ = (1 + nativeStepRatio D g j)⁻¹ ^ (f/2) * (p * receiverAction D U Fin.elim0 α μ) :=
      mul_left_comm _ _ _
    _ = _ := by rw [hRaw, mul_left_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
