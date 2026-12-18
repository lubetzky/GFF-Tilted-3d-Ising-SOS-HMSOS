-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import TiltedIsing.Impl.RG.JetKernelOneStepFinite

/-! # Complete internal sections of the native plane correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Keep all ordered internal words supported by the section. The map
to plane positions preserves distinct positions in each occurrence slot,
including coincident positions at different slots. -/
@[expose] noncomputable def uvPlaneSectionInternal (V : Finset Pt) (q : ℕ) :
    Finset (Fin (q + q) → JetLeg × Pt) :=
  let toPlane (z : Fin (q + q) → JetLeg × V) (i : Fin (q + q)) : JetLeg × Pt :=
    ((z i).1, (z i).2.val)
  Finset.univ.map ⟨toPlane, fun z w h => funext fun i =>
    Prod.ext (congrArg (Prod.fst : JetLeg × Pt → JetLeg) (congrFun h i))
      (Subtype.ext (congrArg (Prod.snd : JetLeg × Pt → Pt) (congrFun h i)))⟩

private theorem finiteContraction_eq_restricted
    {s q n : ℕ} (family : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (V : Finset Pt) (S : Finset (Fin (q + q) → JetLeg × Pt))
    (hS : uvPlaneSectionInternal V q ⊆ S)
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (L : (i : Fin s) → (Fin (family.words i).length → JetLeg) →
      (Fin (family.words i).length → Pt) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (hx : ∀ i, x i ∈ V) :
    let restricted := fun i b y => if ∀ j, y j ∈ V then L i b y else 0
    jetKernelOneStepFiniteContraction family g S restricted a x =
      jetKernelOneStepContraction family g restricted a x := by
  intro restricted
  dsimp only [restricted]
  rw [jetKernelOneStepFiniteContraction_apply]
  unfold jetKernelOneStepContraction
  let term (z : Fin (q + q) → JetLeg × Pt) :=
    jetKernelOneStepInputProduct family L
        (jetKernelOneStepOccurrences z a x) *
      renormalizedVertexCumulant family (jetKernelOneStepCovariance g z)
  have hterm (z : Fin (q + q) → JetLeg × Pt) :
      jetKernelOneStepInputProduct family (fun i b y => if ∀ j, y j ∈ V then L i b y else 0)
          (jetKernelOneStepOccurrences z a x) *
        renormalizedVertexCumulant family (jetKernelOneStepCovariance g z) =
      if ∀ j, (z j).2 ∈ V then term z else 0 := by
    rw [vacuumPlanarSpatial_inputProduct_restrict]
    have hfit : (∀ j, (jetKernelOneStepOccurrences z a x j).2 ∈ V) ↔
        ∀ j, (z j).2 ∈ V := by
      refine ⟨fun h j => ?_, fun h => ?_⟩
      · simpa only [jetKernelOneStepOccurrences, Fin.append_left] using
          h (Fin.castAdd n j)
      · intro j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa only [jetKernelOneStepOccurrences, Fin.append_left] using h i
        · simpa only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply] using
            hx i
    by_cases hz : ∀ j, (z j).2 ∈ V
    · rw [ite_eq_left (hfit.mpr hz), ite_eq_left hz]
    · rw [ite_eq_right (mt hfit.mp hz), ite_eq_right hz, zero_mul]
  simp_rw [hterm]
  rw [vacuumPlanarSpatial_occurrence_tsum_eq_finset V term]
  calc
    _ = ∑ z ∈ uvPlaneSectionInternal V q, if ∀ j, (z j).2 ∈ V then term z else 0 := by
      symm
      apply Finset.sum_subset hS
      intro z _ hz
      rw [ite_eq_right]
      intro hv
      exact hz (Finset.mem_map.mpr ⟨fun i => ((z i).1, ⟨(z i).2, hv i⟩),
        Finset.mem_univ _, funext fun i => rfl⟩)
    _ = _ := by
      rw [uvPlaneSectionInternal, Finset.sum_map]
      exact Finset.sum_congr rfl (fun z _ => ite_eq_left fun j => (z j).2.property)

/-- At a complete spatial section the finite production datum reads the
same normalized native contraction as restricting each child to that
section. The factor for the ordered children occurs once. -/
theorem PhysicalT3PlaneShellCutoff.fieldDatum_eq_spatialRestriction_of_internal
    {p : Fin 2 → ℝ × ℝ} (F : PhysicalT3PlaneShellCutoff)
    (V : Finset Pt) (g : JetKernelOneStepPairingData p)
    {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1))
    (hF : uvPlaneSectionInternal V d.pairs ⊆ F.internal d.pairs)
    (U : SourceWord → Raw) (w : SourceWord) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (hx : ∀ i, x i ∈ V) :
    F.fieldDatum g d (vacuumPlanarSpatialRestrict V U) w n a x =
      ((s + 1).factorial : ℂ)⁻¹ *
        allocate w (vacuumPlanarSpatialRestrict V U)
          (fun K => sourceRGRawColorContraction g (s + 1) d K n a x) := by
  by_cases hn : n = d.external
  · subst n
    simp only [PhysicalT3PlaneShellCutoff.fieldDatum, dite_true, physicalT3FiniteNativeContraction]
    congr 1
    unfold allocate
    congr 1
    apply Finset.sum_congr rfl
    intro owner _
    congr 1
    let K i := vacuumPlanarSpatialRestrict V U (subword w owner i)
    let L := sourceRGRawMaskedInput d.family d.mask (fun i => U (subword w owner i))
    have hK : sourceRGRawMaskedInput d.family d.mask K =
        fun i b y => if ∀ j, y j ∈ V then L i b y else 0 := by
      funext i b y
      by_cases hm : d.mask i b <;> by_cases hv : ∀ j, y j ∈ V <;>
        simp [K, L, sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict, hm, hv]
    change jetKernelOneStepAlternating (fun b y =>
        jetKernelOneStepDatumNormalization d.family *
          jetKernelOneStepFiniteContraction d.family g.value (F.internal d.pairs)
            (sourceRGRawMaskedInput d.family d.mask K) b y) a x =
      sourceRGRawColorContraction g (s + 1) d K d.external a x
    have hExt : d.external = firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := rfl
    simp only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_left hExt,
      jetKernelOneStepAlternatingContraction, jetKernelOneStepNormalizedContraction,
      jetKernelOneStepAlternating]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    congr 2
    have h := finiteContraction_eq_restricted (q := d.pairs) (n := d.external)
      d.family V (F.internal d.pairs) hF g.value L (a ∘ σ) (x ∘ σ) (fun i => hx (σ i))
    rw [hK]
    exact h
  · simp only [PhysicalT3PlaneShellCutoff.fieldDatum, dite_eq_right hn]
    have hz (K : Fin (s + 1) → Raw) :
        sourceRGRawColorContraction g (s + 1) d K n a x = 0 := by
      change (if h : n = d.external then _ else 0) = 0
      exact dite_eq_right hn
    simp only [allocate, hz, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3
