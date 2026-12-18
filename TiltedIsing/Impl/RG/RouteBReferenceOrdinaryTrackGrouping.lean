-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUntrimmedSymbol
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.RouteBReferenceLocalizedSeedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The ordinary plane track at the grouped Route B field price -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- Grouping actual ordinary plane words by their ordered colours and jet
counts preserves the setwise sums and costs no activity at the same price. -/
theorem packet9RouteB_groupedOrdinaryTrack_of_planeMass
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (hd : ∀ i k, (labels.directions 0 i k).length ≤ 2)
    (U : NativePositionWords labels) (κ A : ℝ) (j M : ℕ)
    (hκ : 0 ≤ κ) (hA : 0 < A) :
    let R := ((2 : ℝ)^j)⁻¹
    let mass := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R
      (labels.directions 0) (U 0)
    let label (i : I 0) : SectorWord 0 :=
      let p := nativePositionGroupedWordIndex labels hd i
      ⟨p.1.val,p.2,Fin.elim0⟩
    mass < ⊤ →
    ∃ V : SelectedPlaneWords,
      (∀ q : SectorWord 0, ∀ E, MeasurableSet E →
        HasSum (fun i : label ⁻¹' {q} =>
          (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
            (show label i.val = q from i.property)) (U 0 i.val)) E) (V q.1 0 q.2.1 q.2.2 E)) ∧
      (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
        boundedSourceInputActivity M κ A 1 j V ⟨f,0,v⟩) ≤ mass := by
  intro R mass label hMass
  have hR : 0 < R := by dsimp [R]; positivity
  have hOrder (i : I 0) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (label i).2.1) =
        ordinaryJetOrder (labels.directions 0 i) := by
    unfold ordinaryJetOrder
    refine Finset.sum_congr rfl fun k _ => List.Perm.length_eq ?_
    exact List.perm_iff_count.mpr (receiverJet_counts _ _ _)
  obtain ⟨v,hRead,hBound⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κ A R hκ hA hR label (labels.positive 0) (labels.directions 0) (U 0) hOrder hMass
  let V : SelectedPlaneWords := fun f m =>
    match m with
    | 0 => fun β col => v ⟨f,β,col⟩
    | _+1 => fun _ _ => 0
  refine ⟨V,hRead,?_⟩
  refine le_trans ?_ hBound
  unfold nativeJetPlaneFamilyMass
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun w => ?_
  unfold boundedSourceInputActivity
  dsimp only
  split
  · simp only [V, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, add_zero, mul_pow]
    rfl
  · exact bot_le

/-- Putting a grouped table on the native derivative-labelled carrier costs
at most its existing ordinary activity, with the same radii and field price. -/
theorem packet9RouteB_nativeOrdinaryWords_mass_le_activity
    (U : SelectedPlaneWords) (κ A : ℝ) (j M : ℕ) :
    let L := finiteWindowSelectedOrdinaryWordLabels
    let R := ((2 : ℝ)^j)⁻¹
    nativeJetPlaneFamilyMass (L.degree 0) κ A R R (L.directions 0)
      (finiteWindowSelectedOrdinaryWordRows U 0) ≤
      ∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
        boundedSourceInputActivity M κ A 1 j U ⟨f,0,v⟩ := by
  intro L R
  let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  let a (p : SectorWord 0) := boundedSourceInputActivity M κ A 1 j U ⟨p.1,0,p.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨f,hfe,hfp⟩,β⟩ ⟨⟨f',hfe',hfp'⟩,β'⟩ h
    have hf : f = f' := congrArg Sigma.fst h
    subst f'
    have hβ : β = β' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    subst β'
    rfl
  change _ ≤ ∑' f, ∑' v, a ⟨f,v⟩
  rw [← ENNReal.tsum_sigma']
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective he a)
  apply le_of_eq
  unfold nativeJetPlaneFamilyMass
  apply tsum_congr
  intro p
  have hp : Even p.1.val ∧ 0 < p.1.val ∧ 0 ≤ M :=
    ⟨p.1.property.1,p.1.property.2,Nat.zero_le _⟩
  simp only [a, e, boundedSourceInputActivity, hp, ite_true, L, ordinaryJetOrder,
    finiteWindowSelectedOrdinaryWordLabels, finiteWindowSelectedOrdinaryWordRows,
    Fin.cases_zero, Function.comp_apply, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one, add_zero, mul_pow] <;> rfl

/-- The derivative-labelled prepared seed has the compact linear-coupling
bound on the native track carrier, with a spatial exponent fixed before the
field price. -/
theorem packet9RouteB_derivativeOrdinarySeed_mass_le_on_selected
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ A : ℝ, 0 < A → ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ : ℝ),
        ‖g‖ < r → 0 ≤ κ → κ ≤ κ₀ →
        let D := packet7C3SelectedChart P i
        ∀ (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin),
          V.PinnedViaUV D →
          let U := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
          let L := finiteWindowSelectedOrdinaryWordLabels
          nativeJetPlaneFamilyMass (L.degree 0) κ A 1 1 (L.directions 0)
            (finiteWindowSelectedOrdinaryWordRows U 0) ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨κ₀,hκ₀,H⟩ := packet9RouteBReferencePreparedSeed_ordinary_le_on_selected P
  refine ⟨κ₀,hκ₀,?_⟩
  intro A hA
  obtain ⟨r,C,hr,hC,hCap⟩ := H A hA
  refine ⟨r,C,hr,hC,?_⟩
  intro i g κ hg hκ hκ₀ D c V hfin hPin U L
  have hMass := packet9RouteB_nativeOrdinaryWords_mass_le_activity U κ A 0 0
  simpa only [pow_zero, inv_one] using hMass.trans (hCap i g κ hg hκ hκ₀ c V hfin 0 hPin)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
