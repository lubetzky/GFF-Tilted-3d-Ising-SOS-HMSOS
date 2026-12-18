-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneCarry
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneCarry
import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference

/-! # Difference of the uncontracted grouped plane carries -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters

private theorem groupedPlaneCarry_sub
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U V : SelectedPlaneWords)
    (p : FiniteWindowGroupedCutIndex 0)
    (hPairless : (finiteWindowGroupedCut p.1 p.2).pairs = 0)
    (hU : ∀ i, IsFiniteMeasure (U (p.1 i).1.val 0 (p.1 i).2 Fin.elim0).variation)
    (hV : ∀ i, IsFiniteMeasure (V (p.1 i).1.val 0 (p.1 i).2 Fin.elim0).variation) :
    let geom := nativePositionShellGeometryPAtRatio D j z
    finiteWindowGroupedOrdinaryCutAt geom (U-V) p =
      finiteWindowGroupedOrdinaryCutAt geom U p - finiteWindowGroupedOrdinaryCutAt geom V p := by
  classical
  intro geom
  let K := finiteWindowGroupedCut p.1 p.2
  let f (i : Fin 1) := (p.1 i).1.val
  let dirs (i : Fin 1) := selectedPlaneDirections ∘ (p.1 i).2
  let row (W : SelectedPlaneWords) (i : Fin 1) := W (f i) 0 (p.1 i).2 Fin.elim0
  let cut (W : SelectedPlaneWords) := finiteWindowGroupedOrdinaryCutAt geom W p
  let occurrence (a : Fin K.degree) : Fin (f 0) :=
    Fin.cast (congrArg f (Fin.eq_zero (K.pick (.inr (.inr a))).1)) (K.pick (.inr (.inr a))).2
  let out (x : Pos (f 0) 0) (k : Slots K.degree 0) :=
    k.elim (fun a => x (.inl (occurrence a))) Fin.elim0
  let pin : Slots K.degree 0 := .inl ⟨0,K.degree_pos⟩
  let reindex := referenceUV_reanchor pin ∘ out
  have hCut (W : SelectedPlaneWords) (hW : ∀ i, IsFiniteMeasure (row W i).variation) :
      cut W = K.occurrences.wickSign • (row W 0).map reindex := by
    let _ := hW
    unfold cut finiteWindowGroupedOrdinaryCutAt
    simp only [Nat.cast_zero, zero_add, inv_one]
    rw [planeSingleton_coefficient_eq_native K hPairless D z j dirs (row W)]
    exact K.coefficient_plane_oneVertex_of_pairs_eq_zero hPairless D 0 j dirs (row W)
  have hSub (i : Fin 1) : IsFiniteMeasure (row (U - V) i).variation := by
    let _ := hU i
    let _ := hV i
    change IsFiniteMeasure (row U i - row V i).variation
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  change cut (U - V) = cut U - cut V
  rw [hCut (U - V) hSub, hCut U hU, hCut V hV]
  let push : VM (f 0) 0 →ₗ[ℂ] VM K.degree 0 := VectorMeasure.mapₗ reindex
  change K.occurrences.wickSign • push (row U 0 - row V 0) =
    K.occurrences.wickSign • push (row U 0) - K.occurrences.wickSign • push (row V 0)
  rw [map_sub, smul_sub]

/-- The difference of the pairless grouped branches pays the same
`51/100` carry factor. The relevant words agree before trimming. -/
theorem finiteWindowGroupedOrdinaryPlaneCarry_differenceMass_le
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (κ ρ R : ℝ)
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (hζ : ‖ζ⁻¹‖ ≤ 201/200)
    (U V : SelectedPlaneWords)
    (hU : ∀ v : SelectedScalarInputWord,
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U v.1.val 0 v.2 Fin.elim0).variation) < ⊤)
    (hV : ∀ v : SelectedScalarInputWord,
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V v.1.val 0 v.2 Fin.elim0).variation) < ⊤)
    (hSame : ∀ v : SelectedScalarInputWord,
      ¬ 3 ≤ v.1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ v.2) →
      U v.1.val 0 v.2 Fin.elim0 = V v.1.val 0 v.2 Fin.elim0) :
    let C := {p : FiniteWindowGroupedCutIndex 0 // (finiteWindowGroupedCut p.1 p.2).pairs = 0}
    let K (p : C) := finiteWindowGroupedCut p.val.1 p.val.2
    let trim (p : C) := (K p).trim (fun i => selectedPlaneDirections ∘ (p.val.1 i).2)
      (nativePositionSourceDegree_le 0)
    let ν (W : SelectedPlaneWords) (p : C) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) W p.val
    let branch (W : SelectedPlaneWords) := nativePositionTrimFamily trim nativePositionTrimGeometryP ζ (ν W)
    nativeJetPlaneFamilyMass (fun b : NativePositionTrimFamilyLabel trim => (K b.1).degree)
      κ ρ (R/2) (R/2) (fun b => (trim b.1).directions b.2) (branch U-branch V) ≤
      (51/100 : ℝ≥0∞) * ∑' v : SelectedScalarInputWord,
        nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ v.2)
          ((U-V) v.1.val 0 v.2 Fin.elim0) := by
  intro C K trim ν branch
  have hFinite (W : SelectedPlaneWords)
      (hW : ∀ v : SelectedScalarInputWord,
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(W v.1.val 0 v.2 Fin.elim0).variation) < ⊤)
      (v : SelectedScalarInputWord) : IsFiniteMeasure (W v.1.val 0 v.2 Fin.elim0).variation := by
    let : Nonempty (Slots v.1.val 0) := ⟨.inl ⟨0,v.1.property.2⟩⟩
    refine ⟨?_⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt (hW v)
  have hFiniteSub (v : SelectedScalarInputWord) : IsFiniteMeasure ((U-V) v.1.val 0 v.2 Fin.elim0).variation := by
    letI := hFinite U hU v
    letI := hFinite V hV v
    simp only [Pi.sub_apply]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hContacts (v : SelectedScalarInputWord)
      (h : ¬ 3 ≤ v.1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ v.2)) :
      ∃ c, (U-V) v.1.val 0 v.2 Fin.elim0 = VectorMeasure.dirac 0 c := by
    exact ⟨0, by simp only [Pi.sub_apply, hSame v h, sub_self, VectorMeasure.dirac_zero]⟩
  have hSub : branch U-branch V = branch (U-V) := by
    funext b
    obtain ⟨p,t⟩ := b
    let v := p.val.1 0
    obtain ⟨_,_,hUcut,hUfin,_⟩ := finiteWindowGroupedOrdinaryPlaneCarry_pretrim D z j κ R hκ.le
      U p.val p.property (hFinite U hU v)
    obtain ⟨_,_,hVcut,hVfin,_⟩ := finiteWindowGroupedOrdinaryPlaneCarry_pretrim D z j κ R hκ.le
      V p.val p.property (hFinite V hV v)
    letI : IsFiniteMeasure (ν U p).variation := hUfin
    letI : IsFiniteMeasure (ν V p).variation := hVfin
    have hCutSub : ν (U-V) p = ν U p - ν V p :=
      groupedPlaneCarry_sub D z j U V p.val p.property
        (fun i => hFinite U hU (p.val.1 i)) (fun i => hFinite V hV (p.val.1 i))
    simp only [Pi.sub_apply, branch, nativePositionTrimFamily]
    rw [hCutSub, (trim p).plane_measure_sub_of_weighted R κ hR hκ _ _
      (hUcut.trans_lt (hU v)) (hVcut.trans_lt (hV v)), smul_sub]
  rw [hSub]
  exact finiteWindowGroupedOrdinaryPlaneCarry_mass_le_of_atomicContacts D z ζ j κ ρ R
    hκ.le hρ hR hζ (U-V) hFiniteSub hContacts

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
