-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedQuadraticBareSymmetry
public import TiltedIsing.Impl.RG.RouteBSelectedQuadraticContactCharge
public import TiltedIsing.Impl.RG.RouteBSelectedMatchingRead
public import TiltedIsing.Impl.RG.RouteBSelectedOrdinaryQuadraticRead
public import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import all TiltedIsing.Impl.RG.RouteBSelectedRestoredSeedReads
import TiltedIsing.Impl.RG.RouteBReferencePlaneSeedRestored
import TiltedIsing.Impl.RG.RouteBReferencePlaneSeedNeutral
import all TiltedIsing.Impl.RG.RouteBSelectedOrdinaryQuadraticRead
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral

/-! # The conserving quadratic seed after averaging its two field orders -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The normalized bare measure and the kinetic subtraction both preserve
the depth-zero quadratic action under reversal of the two field charges. -/
theorem routeB_quadraticPreparedAction_reverseCharge_of_pinnedUV
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → ReferenceSamplingPlane) (hp : ∑ i, p i = 0) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    receiverAction D B Fin.elim0 (fun i => ((α i).1, !(α i).2)) p =
      receiverAction D B Fin.elim0 α p := by
  intro B
  let S := packet9RouteBReferencePlaneSeed D g c V hfin
  let N : SelectedPlaneWords := fun f m β col =>
    (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) • S f m β col
  let flip (b : Bool × Bool) := (b.1, !b.2)
  have hFinite (b : ReceiverLegs 2) : IsFiniteMeasure (B 2 0 b Fin.elim0).variation :=
    complexMeasure_isFiniteMeasure_variation _
  have hNorm : receiverAction D N Fin.elim0 (flip ∘ α) p =
      receiverAction D N Fin.elim0 α p := by
    rw [routeB_receiverAction_quadratic_eq_ordered_sub_swap,
      routeB_receiverAction_quadratic_eq_ordered_sub_swap]
    let τ := Equiv.swap (0 : Fin 2) 1
    let p' := p ∘ τ.sumCongr (Equiv.refl (Fin 0))
    have hp' : ∑ i, p' i = 0 := (Equiv.sum_comp _ _).trans hp
    exact congrArg₂ (· - ·)
      (routeB_orderedQuadraticBareLeaf_symmetries D g c V hV hfin α p hp 1).1
      (routeB_orderedQuadraticBareLeaf_symmetries D g c V hV hfin (α ∘ τ) p' hp' 1).1
  change receiverAction D (prepared D g 0 S) Fin.elim0 (flip ∘ α) p =
    receiverAction D (prepared D g 0 S) Fin.elim0 α p
  rw [restoredQuadraticPreparedAction_add_kinetic D g S hFinite,
    restoredQuadraticPreparedAction_add_kinetic D g S hFinite]
  exact congrArg₂ (· + ·) hNorm (routeB_quadraticKineticContact_reverseCharge D g 0 α p hp)

/-- Averaging the physical quadratic seed in its two field orders gives
the restored projected quadratic read at the same labels and momenta. -/
theorem routeB_p267QuadraticAveragedSeed_eq_of_pinnedUV
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (Y : ∀ q : SectorWord 0, VM q.1 0) (hOrd : finiteWindowCompensatedPlaneSeedRead D g Y)
    (β : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hq : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0)
    (hCons : (∑ i, infraredPhysicalMomenta D.shell.p β q i) = 0)
    (hp : ∑ i, planeRetainedMomenta β q i = 0) :
    let α := planeColourOfLabel D ∘ β
    let p := planeRetainedMomenta β q
    let R := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let U := routeBReceiverAlternated R
    let τ := Equiv.swap (0 : Fin 2) 1
    routeBOrderedQuadraticLeaf D (finiteWindowOrdinaryAsPlaneWords Y) α p -
      routeBOrderedQuadraticLeaf D (finiteWindowOrdinaryAsPlaneWords Y)
        (α ∘ τ) (p ∘ τ.sumCongr (Equiv.refl (Fin 0))) =
      2 * routeBOrderedQuadraticLeaf D U α p := by
  intro α p R U τ
  let S := packet9RouteBReferencePlaneSeed D g c V hfin
  have hR (b : ReceiverLegs 2) : IsFiniteMeasure (R 2 0 b Fin.elim0).variation :=
    complexMeasure_isFiniteMeasure_variation _
  rw [← routeB_receiverAction_quadratic_eq_ordered_sub_swap]
  rw [routeB_compensatedQuadraticAction_eq_prepared_of_restoredSeed D g _ S
    (packet9RouteB_planeSeed_restoredSeed_of_pinnedViaUV D g c V hV hfin) Y hOrd hR β q hq hCons]
  have h := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D R Fin.elim0
    (fun i => (α i).1) (fun i => (α i).2) p hR
  change routeBOrderedQuadraticLeaf D U α p =
    ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ * receiverAction D R Fin.elim0
      (fun i => ((α i).1, !(α i).2)) p at h
  rw [h, routeB_quadraticPreparedAction_reverseCharge_of_pinnedUV D g c V hV hfin α p hp]
  norm_num [Nat.factorial, ← mul_assoc] <;> rfl

/-- In a nonneutral quadratic colour sector both the pinned measure and
the compensated kinetic term vanish before alternating the fields. -/
theorem routeB_p267QuadraticWord_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (Y : ∀ q : SectorWord 0, VM q.1 0) (hOrd : finiteWindowCompensatedPlaneSeedRead D g Y)
    (β : ReceiverLegs 2) (hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β)) :
    Y ⟨2, β, Fin.elim0⟩ = 0 := by
  classical
  let S := packet9RouteBReferencePlaneSeed D g c V hfin
  let label (w : ℤˣ) : ReceiverLegs 2 :=
    fun i => (nativeCenteredZeroColors (.inr w) i, JetMultiIndex.zero)
  letI : IsEmpty {w // label w = β} := ⟨fun w => hβ (by
    rw [← w.property]
    exact planeFlavourNeutral_kineticColors D w.val)⟩
  have hs : S 2 0 β Fin.elim0 = 0 :=
    packet9RouteBReferencePlaneSeed_eq_zero_of_not_neutral D g c V hfin hV
      (by decide) even_two β Fin.elim0 hβ
  have h := compensatedQuadraticGrouped D g _ S
    (packet9RouteB_planeSeed_restoredSeed_of_pinnedViaUV D g c V hV hfin) Y hOrd β
  change _ = (∑ _ : {w // label w = β}, _) + (1 + nativeStepRatio D g 0)⁻¹ • S 2 0 β Fin.elim0 at h
  simpa only [Fintype.sum_empty, hs, smul_zero, add_zero] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
