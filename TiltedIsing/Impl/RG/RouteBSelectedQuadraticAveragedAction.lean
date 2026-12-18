-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedQuadraticAveragedSeed
import TiltedIsing.Impl.RG.RouteBReferencePlaneSeedNeutral
import TiltedIsing.Impl.RG.RouteBReferencePlaneSeedRestored
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Quadratic averaging in the unflipped field convention -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The compensated quadratic seed and the prepared pinned seed have equal
exterior actions whenever the neutral word has a conserving lattice read. -/
theorem routeB_p267QuadraticAction_eq_of_neutralRead
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (Y : ∀ q : SectorWord 0, VM q.1 0) (hOrd : finiteWindowCompensatedPlaneSeedRead D g Y)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → ReferenceSamplingPlane)
    (hRead : PlaneFlavourNeutral D α → ∃ (β : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ),
      planeColourOfLabel D ∘ β = α ∧ planeRetainedMomenta β q = p ∧
      (∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0) ∧
      (∑ i, infraredPhysicalMomenta D.shell.p β q i) = 0) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    receiverAction D (finiteWindowOrdinaryAsPlaneWords Y) Fin.elim0 α p =
      receiverAction D B Fin.elim0 α p := by
  classical
  intro B
  let S := packet9RouteBReferencePlaneSeed D g c V hfin
  by_cases hα : PlaneFlavourNeutral D α
  · obtain ⟨β, q, rfl, rfl, hq, hCons⟩ := hRead hα
    exact routeB_compensatedQuadraticAction_eq_prepared_of_restoredSeed D g _ S
      (packet9RouteB_planeSeed_restoredSeed_of_pinnedViaUV D g c V hV hfin) Y hOrd
      (fun β => complexMeasure_isFiniteMeasure_variation (B 2 0 β Fin.elim0)) β q hq hCons
  · have hZero (γ : Fin 2 → Bool × Bool) (hγ : ¬ PlaneFlavourNeutral D γ)
        (q : Slots 2 0 → ReferenceSamplingPlane) :
        routeBOrderedQuadraticLeaf D (finiteWindowOrdinaryAsPlaneWords Y) γ q = 0 ∧
          routeBOrderedQuadraticLeaf D B γ q = 0 := by
      constructor <;> unfold routeBOrderedQuadraticLeaf <;> apply Finset.sum_eq_zero <;>
        intro δ _
      · change receiverLeaf D (Y ⟨2, (fun l => (γ l, δ l)), Fin.elim0⟩)
          (selectedPlaneDirections ∘ fun l => (γ l, δ l)) q = 0
        rw [routeB_p267QuadraticWord_eq_zero_of_not_neutral D g c V hV hfin Y hOrd
          (fun l => (γ l, δ l)) hγ]
        simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
      · have hS := packet9RouteBReferencePlaneSeed_eq_zero_of_not_neutral D g c V hfin hV
          (by decide) even_two (fun l => (γ l, δ l)) Fin.elim0 hγ
        have hB := packet9RouteBReference_prepared_eq_zero_of_not_neutral D g 0 S
          (fun l => (γ l, δ l)) Fin.elim0 hγ hS
        change receiverLeaf D (prepared D g 0 S 2 0 (fun l => (γ l, δ l)) Fin.elim0) _ q = 0
        rw [hB]
        simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
    let τ := Equiv.swap (0 : Fin 2) 1
    have hτ : ¬ PlaneFlavourNeutral D (α ∘ τ) := by
      intro hn
      exact hα ((Equiv.sum_comp τ (fun l => referenceFlavorCharge (labelOfColour D (α l)))).symm.trans hn)
    obtain ⟨h1, h2⟩ := hZero α hα p
    obtain ⟨h3, h4⟩ := hZero (α ∘ τ) hτ (p ∘ τ.sumCongr (Equiv.refl (Fin 0)))
    rw [routeB_receiverAction_quadratic_eq_ordered_sub_swap,
      routeB_receiverAction_quadratic_eq_ordered_sub_swap]
    change _ - routeBOrderedQuadraticLeaf D _ (α ∘ τ) _ =
      _ - routeBOrderedQuadraticLeaf D _ (α ∘ τ) _
    rw [h1, h2, h3, h4]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
