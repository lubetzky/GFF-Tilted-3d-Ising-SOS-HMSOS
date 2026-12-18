-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Spatial fibre guards from the ordinary engineering mass -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At a fixed output degree and derivative count, the engineering
weight is positive and constant across the fibre. -/
theorem packet9RouteB_planeFibre_spatial_lt_top
    {I : Type*} {m : ℕ} (p : I → SectorWord m) (κ ρ R : ℝ)
    (hρ : 0 < ρ) (hR : 0 < R)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (Y : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (d i) = ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1))
    (hMass : nativeJetPlaneFamilyMass (fun i => (p i).1) κ ρ R R d Y < ⊤)
    (q : SectorWord m) :
    (∑' i : p ⁻¹' {q}, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(cast
      (congrArg (fun v : SectorWord m => VM v.1 m) (show p i.val = q from i.property))
      (Y i.val)).variation) < ⊤ := by
  let w (q : SectorWord m) := ENNReal.ofReal
    (ρ^q.1 * (Real.sqrt R)^q.1 * R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)+m) / R^2)
  let cost (i : I) := w (p i) * ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y i).variation
  have hCost : (∑' i, cost i) < ⊤ := by
    simpa only [cost, w, nativeJetPlaneFamilyMass, hd] using hMass
  let x (i : p ⁻¹' {q}) : VM q.1 m :=
    cast (congrArg (fun v : SectorWord m => VM v.1 m) (show p i.val = q from i.property)) (Y i.val)
  have hTerm (i : p ⁻¹' {q}) :
      w q * (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x i).variation) = cost i.val := by
    have H (j : SectorWord m) (h : p i.val = j) :
        w j * (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(cast
          (congrArg (fun v : SectorWord m => VM v.1 m) h) (Y i.val)).variation) = cost i.val := by
      subst j
      rfl
    exact H q i.property
  have hSum : w q * (∑' i : p ⁻¹' {q},
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x i).variation) < ⊤ := by
    rw [← ENNReal.tsum_mul_left]
    simp_rw [hTerm]
    exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective cost).trans_lt hCost
  have hw : w q ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact ENNReal.lt_top_of_mul_ne_top_right hSum.ne hw

/-- The absolute spatial price is summable in each ordinary native word
fibre at the same engineering price as the incoming or outgoing track. -/
theorem packet9RouteB_groupedOrdinaryFibre_spatial_lt_top
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hd : ∀ i k, (labels.directions 0 i k).length ≤ 2)
    (U : NativePositionWords labels) (κ ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (hMass : nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (U 0) < ⊤)
    (q : SelectedScalarInputWord) :
    let tag := nativePositionGroupedWordIndex labels hd
    let x (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (U 0 t.val)
    (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x t).variation) < ⊤ := by
  intro tag x
  let e (q : SelectedScalarInputWord) : SectorWord 0 := ⟨q.1.val,q.2,Fin.elim0⟩
  let inc : {t // tag t = q} → (e ∘ tag) ⁻¹' {e q} :=
    fun t => ⟨t.val, congrArg e t.property⟩
  have hi : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun t : (e ∘ tag) ⁻¹' {e q} => t.val) h)
  have hOrd (i : I 0) : ordinaryJetOrder (labels.directions 0 i) =
      ordinaryJetOrder (selectedPlaneDirections ∘ ((e ∘ tag) i).2.1) := by
    apply Finset.sum_congr rfl
    intro k _
    exact ((List.perm_iff_count.mpr (receiverJet_counts _ _ (hd i k))).length_eq).symm
  have h := packet9RouteB_planeFibre_spatial_lt_top (e ∘ tag) κ ρ R hρ hR
    (labels.directions 0) (U 0) hOrd hMass (e q)
  have hCompare (t : {t // tag t = q}) :
      x t = cast (congrArg (fun v : SectorWord 0 => VM v.1 0)
        (show (e ∘ tag) (inc t).val = e q from (inc t).property)) (U 0 t.val) := by
    obtain ⟨t,ht⟩ := t
    subst q
    rfl
  simp_rw [hCompare]
  exact (ENNReal.tsum_comp_le_tsum_of_injective hi _).trans_lt h

/-- Every row of a finite engineering mass has finite spatial mass at
the same spatial price. -/
theorem packet9RouteB_planeRow_spatial_lt_top
    {I : Type*} {m : ℕ} (f : I → ℕ) (κ ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (d : ∀ i, Fin (f i) → List (Fin 2)) (Y : ∀ i, VM (f i) m)
    (hMass : nativeJetPlaneFamilyMass f κ ρ R R d Y < ⊤) (i : I) :
    (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y i).variation) < ⊤ := by
  let w (i : I) := ENNReal.ofReal
    (ρ^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (d i)+m) / R^2)
  let e (i : I) := w i * ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y i).variation
  have hE : (∑' i, e i) < ⊤ := hMass
  have hw : w i ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact ENNReal.lt_top_of_mul_ne_top_right ((ENNReal.le_tsum i).trans_lt hE).ne hw

/-- A setwise grouped table has finite engineering mass when its
graded occurrence family has finite mass. -/
theorem packet9RouteB_groupedPlaneMass_lt_top_of_setwise
    {I : Type*} [Countable I] {m : ℕ} (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (p : I → SectorWord m) (hp : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (hMass : nativeJetPlaneFamilyMass (fun i => (p i).1) κ ρ R R d row < ⊤)
    (V : ∀ q : SectorWord m, VM q.1 m)
    (hV : ∀ q E, MeasurableSet E → HasSum (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord m => VM y.1 m)
          (show p i.val = q from i.property)) (row i.val)) E) (V q E)) :
    nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ ρ R R
      (fun q => selectedPlaneDirections ∘ q.2.1) V < ⊤ := by
  obtain ⟨U,hU,hu⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κ ρ R hκ hρ hR p hp d row hd hMass
  have hEq : U = V := by
    funext q
    ext E hE
    exact (hU q E hE).unique (hV q E hE)
  exact hEq ▸ hu.trans_lt hMass

/-- The ordinary positive-word fibre and its sector-word image carry
the same setwise coefficient sum. -/
theorem packet9RouteB_groupedOrdinaryFibre_hasSum_of_sector
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hd : ∀ i k, (labels.directions 0 i k).length ≤ 2)
    (Y : NativePositionWords labels) (U : SelectedPlaneWords) :
    let tag := nativePositionGroupedWordIndex labels hd
    let e (q : SelectedScalarInputWord) : SectorWord 0 := ⟨q.1.val,q.2,Fin.elim0⟩
    (∀ q E, MeasurableSet E → HasSum (fun t : (e ∘ tag) ⁻¹' {q} =>
      (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) (show (e ∘ tag) t.val = q from t.property))
        (Y 0 t.val)) E) (U q.1 0 q.2.1 q.2.2 E)) →
    ∀ q E, MeasurableSet E → HasSum (fun t : {t // tag t = q} =>
      (cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)) E)
      (U q.1.val 0 q.2 Fin.elim0 E) := by
  intro tag e h q E hE
  have he : Function.Injective e := by
    rintro ⟨⟨f,hfe,hfp⟩,β⟩ ⟨⟨f',hfe',hfp'⟩,β'⟩ h
    have hf : f = f' := congrArg Sigma.fst h
    subst f'
    have hβ : β = β' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    subst β'
    rfl
  let φ : {t // tag t = q} ≃ (e ∘ tag) ⁻¹' {e q} :=
    Equiv.subtypeEquivRight (fun _ => ⟨fun h => congrArg e h,fun h => he h⟩)
  refine (φ.hasSum_iff.mpr (h (e q) E hE)).congr_fun ?_
  rintro ⟨t,ht⟩
  subst q
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
