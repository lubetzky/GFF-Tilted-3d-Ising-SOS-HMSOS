-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldZeroOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask

/-! # Support of section-restricted tagged field rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

private theorem uvFieldSection_alternatingContraction_eq_zero_of_outside
    {L X : Type*} [DecidableEq X] {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q+q+n))
    (g : L × X → L × X → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (V : Finset X) (α : Fin n → L) (x : Fin n → X) (j : Fin n) (hj : x j ∉ V) :
    jetKernelOneStepAlternatingContraction a g
      (fun i η y => if ∀ l, y l ∈ V then K i η y else 0) α x = 0 := by
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ _
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  rw [show (∑' z : Fin (q+q) → L × X,
    jetKernelOneStepInputProduct a (fun i η y => if ∀ l, y l ∈ V then K i η y else 0)
      (jetKernelOneStepOccurrences z (α ∘ σ) (x ∘ σ)) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)) = 0 from ?_,
    mul_zero, mul_zero]
  trans ∑' _ : Fin (q+q) → L × X, (0 : ℂ)
  · apply tsum_congr
    intro z
    rw [vacuumPlanarSpatial_inputProduct_restrict, ite_eq_right ?_, zero_mul]
    intro h
    apply hj
    simpa only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply,
      Equiv.apply_symm_apply] using h (Fin.natAdd (q+q) (σ.symm j))
  · exact tsum_zero

private theorem uvFieldSection_sector_eq_zero_of_outside
    {d : ℕ} (W : (Fin d → JetLeg) → (Fin d → Pt) → ℂ) (V : Finset Pt)
    (hW : ∀ a x (j : Fin d), x j ∉ V → W a x = 0)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (j : Fin n) (hj : x j ∉ V) :
    sourceRGRawSector W n a x = 0 := by
  by_cases hn : n = d
  · subst n
    simpa only [sourceRGRawSector, dite_true] using hW a x j hj
  · simp only [sourceRGRawSector, dite_eq_right hn]

private theorem uvFieldSection_taggedColor_eq_zero_of_outside
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (e : JetKernelOneStepColorDatum (r+1)) (K : ℕ → Raw) (k : ℕ)
    (V : Finset Pt) {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt)
    (j : Fin n) (hj : x j ∉ V) :
    physicalT3NativeUVPlanarTaggedColor g e
      (fun q => vacuumPlanarSpatialRestrict V (fun _ => K q) []) k n a x = 0 := by
  unfold physicalT3NativeUVPlanarTaggedColor
  apply Finset.sum_eq_zero
  intro z _
  unfold sourceRGRawColorContraction
  refine uvFieldSection_sector_eq_zero_of_outside _ V ?_ a x j hj
  intro a' x' j' hj'
  let F := sourceRGRawMaskedInput e.family e.mask (fun i => K (z i).val)
  have hInput :
      sourceRGRawMaskedInput e.family e.mask
        (fun i => vacuumPlanarSpatialRestrict V (fun _ => K (z i).val) []) =
      fun i η y => if ∀ l, y l ∈ V then F i η y else 0 := by
    funext i η y
    by_cases hη : e.mask i η <;> by_cases hy : ∀ l, y l ∈ V <;>
      simp only [F, sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict, hη, hy, ite_true, ite_false, ite_self]
  rw [hInput]
  exact uvFieldSection_alternatingContraction_eq_zero_of_outside e.family g.value F V a' x' j' hj'

/-- The carry, self and branching rows of the planar tagged expansion
vanish when any exterior site lies outside the finite child section.
This applies before the receiving Fourier test and at every primitive order. -/
theorem physicalT3_uvPlanarTaggedRoot_zero_of_outsideSection
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K : ℕ → Raw) (k : ℕ) (V : Finset Pt) (u : OrderedFieldRoot)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (j : Fin n) (hj : x j ∉ V) :
    physicalT3NativeUVPlanarTaggedRoot g
      (fun q => vacuumPlanarSpatialRestrict V (fun _ => K q) []) k u n a x = 0 := by
  rcases u with u | (d | ⟨r,d⟩)
  · exact ite_eq_right (fun h => hj (h j))
  · exact uvFieldSection_taggedColor_eq_zero_of_outside g d.datum K k V a x j hj
  · simp only [physicalT3NativeUVPlanarTaggedRoot,
      uvFieldSection_taggedColor_eq_zero_of_outside g d K k V a x j hj, mul_zero]

end TiltedIsing.Impl.RG.Packet3
