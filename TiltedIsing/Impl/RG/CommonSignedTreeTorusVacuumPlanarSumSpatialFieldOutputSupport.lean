-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSectionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOuterSectionLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSuppliedPlanarBaseline
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCutoff
import Mathlib.Tactic

/-! # Position and mode support in the corrected field readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51

private theorem fieldContraction_positionSupport
    {L X : Type*} {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (P : X → Prop)
    (hK : ∀ i α x, (∃ j, ¬ P (x j)) → K i α x = 0)
    (α : Fin n → L) (x : Fin n → X) (r : Fin n) (hr : ¬ P (x r)) :
    jetKernelOneStepContraction a g K α x = 0 := by
  unfold jetKernelOneStepContraction
  trans ∑' _z : Fin (q + q) → L × X, (0 : ℂ)
  swap
  · simp
  apply tsum_congr
  intro z
  let j := Fin.natAdd (q + q) r
  have hzero := hK (a.owner j)
    (fun k => ((jetKernelOneStepOccurrences z α x) ((a.words (a.owner j)).get k)).1)
    (fun k => ((jetKernelOneStepOccurrences z α x) ((a.words (a.owner j)).get k)).2)
    ⟨a.wordSlot j, by
      rw [a.get_wordSlot]
      simpa only [j, jetKernelOneStepOccurrences, Fin.append_right] using hr⟩
  have hprod : jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (a.owner j)) hzero
  rw [hprod, zero_mul]

private theorem fieldColourContraction_positionSupport
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (V : Finset Pt)
    (K : SourceWord → Raw) (w : Fin r → SourceWord)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (h : ¬ ∀ j, x j ∈ V) :
    sourceRGRawColorContraction g r d (fun j => vacuumPlanarSpatialRestrict V K (w j)) n α x = 0 := by
  by_cases hn : n = d.external
  · subst n
    obtain ⟨i,hi⟩ := not_forall.mp h
    simp only [sourceRGRawColorContraction, sourceRGRawSector, JetKernelOneStepColorDatum.external, dite_true,
      jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating]
    rw [Finset.sum_eq_zero, mul_zero]
    intro π _
    let σ : Equiv.Perm (Fin d.external) := π
    let A := sourceRGRawMaskedInput d.family d.mask
      (fun j => vacuumPlanarSpatialRestrict V K (w j))
    have hA (j : Fin r) (u : Fin (d.family.words j).length → JetLeg)
        (y : Fin (d.family.words j).length → Pt) (hy : ∃ k, y k ∉ V) : A j u y = 0 := by
      obtain ⟨k,hk⟩ := hy
      have hAll : ¬ ∀ t, y t ∈ V := fun c => hk (c k)
      simp [A,sourceRGRawMaskedInput,vacuumPlanarSpatialRestrict,hAll]
    have hi' : (x ∘ σ) (σ.symm i) ∉ V := by
      change x (σ (σ.symm i)) ∉ V
      rw [σ.apply_symm_apply]
      exact hi
    have he := fieldContraction_positionSupport d.family g.value A (· ∈ V) hA
      (α ∘ σ) (x ∘ σ) (σ.symm i) hi'
    change (Equiv.Perm.sign σ : ℂ) * (jetKernelOneStepDatumNormalization d.family *
      jetKernelOneStepContraction d.family g.value A (α ∘ σ) (x ∘ σ)) = 0
    rw [he,mul_zero,mul_zero]
  · simp only [sourceRGRawColorContraction, sourceRGRawSector]
    split
    · rename_i hDegree
      exact (hn hDegree).elim
    · rfl

/-- A surviving position is an original input occurrence. The carry,
unary and allocated branching rows all vanish outside the section. -/
theorem vacuumPlanarSpatial_orderedFieldRoot_positionSupport
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : SourceWord → Raw) (w : SourceWord) (i : OrderedFieldRoot)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (h : ¬ ∀ j, x j ∈ V) :
    orderedFieldRoot g (vacuumPlanarSpatialRestrict V K) w i n α x = 0 := by
  rcases i with _ | (d | ⟨k,d⟩)
  · simp [orderedFieldRoot,vacuumPlanarSpatialRestrict,h]
  · exact fieldColourContraction_positionSupport g d.datum V K (fun _ => w) n α x h
  · simp only [orderedFieldRoot,allocate,fieldColourContraction_positionSupport
      g d V K _ n α x h,mul_zero,Finset.sum_const_zero]

/-- The physical remaining cutoff is contained in the geometric cutoff
of the same grid. Composing the two field substitutions keeps exactly
the physical projection. -/
theorem vacuumPlanarSpatial_nativeProjection_comp_geometric
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (j : ℕ) :
    let A := movingNativeChart O
    let F := physicalKernelGrid G A
    let P := G.projection (physicalNativeShellChart A) j
    P.comp (finiteVolumeActiveModeProjection (F.slow j)) = P := by
  intro A F P
  exact finiteVolumeActiveModeProjection_comp _ _
    (coefficientRgRetainedCutoffModes_subset_adaptedActiveModes
      (physicalNativeShellChart A) j
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist (physicalNativeShellChart A)) ∘ G.grid))

end TiltedIsing.Impl.RG.Packet3

