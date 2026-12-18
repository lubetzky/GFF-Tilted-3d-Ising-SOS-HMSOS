-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVEndpoint
import TiltedIsing.Impl.RG.RouteBReferenceSelectedOrdinarySeed
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import all TiltedIsing.Impl.RG.RouteBReferenceCompactMatchedSeed

/-! # Ordinary preparation for the signed short-lag comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun

/-- The weighted ordinary measure of a pinned table is the selected endpoint. -/
theorem shortLag_pinnedOrdinaryEndpoint_eq
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (g : ℝ) (V : RouteBReferenceOrders) :
    let D := packet7C3SelectedChart P i
    ∀ (hfin : ∀ f hf α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f 0 hf Fin.elim0 α r).variation univ) ≠ ⊤),
    V.PinnedViaUV D →
    (fun f α => if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
      routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 α (hfin f hf α)
      else 0) = selectedOrdinaryUVEndpoint P i g := by
  classical
  intro D hfin hUV
  funext f α
  by_cases hf : 2 ≤ f
  · simp only [dite_eq_left hf]
    exact routeB_referenceOrdinaryMeasure_eq_selected_of_orders P i g V f hf α
      (fun r => compact_ordinaryOrders_eq_of_viaUV P i hf α (r+1) _
        (hUV f 0 hf Fin.elim0 α (r+1)).2)
      (hUV.ordinary_zero f hf α) (hfin f hf α)
  · simp only [selectedOrdinaryUVEndpoint, dite_eq_right hf]

private theorem shortLag_bulk_value_eq_of_ordinaryEndpoint
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (ν₁ ν₂ : ℂ → OrdinaryEndpoint)
    (hν : ν₁ g = ν₂ g) :
    (bulk D ν₁ g j).value = (bulk D ν₂ g j).value := by
  unfold bulk
  rw [hν]

/-- Any pinned table used by the fixed-price reference expansion gives
the selected ordinary preparation of the birth track. -/
theorem shortLag_restoredPreparedOrdinary_eq_selectedBulk_of_pinnedUV
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (bWide g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) :
    let A := movingNativeChart (P.O i.1 i.2)
    let D := physicalNativeShellChart A
    ∀ (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
    V.PinnedViaUV D →
    (∀ j, 1 + routeBReferenceIncoming D g j ≠ 0) →
    ∀ j, (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A bWide g c V hfin)).toPrimitive.sourcePrepared j [] =
      (bulk D (selectedOrdinaryUVEndpoint P i) g j).value := by
  intro A D hfin hUV hguard j
  let ν : OrdinaryEndpoint := fun f α => if hf : 2 ≤ f then
    (packet7C3SeedPhysicalFactor D f : ℂ) •
      routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 α (hfin f 0 hf Fin.elim0 α)
    else 0
  have hν : ν = selectedOrdinaryUVEndpoint P i g :=
    shortLag_pinnedOrdinaryEndpoint_eq P i g V (fun f hf α => hfin f 0 hf Fin.elim0 α) hUV
  have hBulk := shortLag_bulk_value_eq_of_ordinaryEndpoint D (g : ℂ) j
    (fun _ => ν) (selectedOrdinaryUVEndpoint P i) hν
  exact (routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_bulk
    A bWide g c V hfin hguard j).trans hBulk

end TiltedIsing.Impl.RG.Packet3
