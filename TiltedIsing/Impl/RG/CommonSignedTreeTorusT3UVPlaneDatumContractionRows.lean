-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneVertexFactorMatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
import Mathlib.Tactic

/-! # The raw colour contraction of position-restricted children as a finite row sum

For children restricted to a finite set `V` of positions, the raw colour contraction of a datum at
a given output word is the finite sum, over output permutations, internal words with all positions
in `V` and compatible Wick histories, of the signed alternating history rows. No summability
hypothesis is needed: the rows vanish off the finite set of internal words in `V`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Internal words with all positions in `V`. -/
noncomputable def uvPlaneInternalWords (q : ℕ) (V : Finset Pt) : Finset (Fin (q + q) → JetLeg × Pt) :=
  Fintype.piFinset (fun _ => (Finset.univ : Finset JetLeg) ×ˢ V)

theorem mem_uvPlaneInternalWords {q : ℕ} {V : Finset Pt} {u : Fin (q + q) → JetLeg × Pt} :
    u ∈ uvPlaneInternalWords q V ↔ ∀ t, (u t).2 ∈ V := by
  simp [uvPlaneInternalWords, Fintype.mem_piFinset]

/-- Masking and then restricting is restricting and then masking. -/
theorem uvPlane_maskedInput_restrict {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (V : Finset Pt) (K : Fin r → SourceRGRawKernel) :
    sourceRGRawMaskedInput a mask (fun i m α z => if ∀ t, z t ∈ V then K i m α z else 0) =
      fun i α z => if ∀ t, z t ∈ V then sourceRGRawMaskedInput a mask K i α z else 0 := by
  funext i α z
  unfold sourceRGRawMaskedInput
  by_cases h1 : mask i α <;> by_cases h2 : ∀ t, z t ∈ V <;> simp [h1, h2]

theorem uvPlaneDatum_contraction_restrict_eq_sum {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (V : Finset Pt) (K : Fin (r+1) → SourceRGRawKernel)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    sourceRGRawColorContraction g (r+1) d
        (fun i m α z => if ∀ t, z t ∈ V then K i m α z else 0) d.external a x =
      ∑ σ : Equiv.Perm (Fin d.external), ∑ u ∈ uvPlaneInternalWords d.pairs V,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z => if ∀ t, z t ∈ V then K i m α z else 0)) a x (σ, u, h) := by
  set Kc : Fin (r+1) → SourceRGRawKernel := fun i m α z => if ∀ t, z t ∈ V then K i m α z else 0
    with hKc
  have hrow (σ : Equiv.Perm (Fin d.external))
      (i : (Fin (d.pairs + d.pairs) → JetLeg × Pt) ×
        JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (hi : i.1 ∉ uvPlaneInternalWords d.pairs V) :
      correctionRetainedHistoryRow (q := d.pairs) (n := d.external) d.family g.value (sourceRGRawMaskedInput d.family d.mask Kc)
        (a ∘ σ) (x ∘ σ) i = 0 := by
    have key := vacuumPlanarSpatial_correctionHistory_restrict (s := r) (q := d.pairs)
      (n := d.external) d.family g.value (sourceRGRawMaskedInput d.family d.mask K) V
      (a ∘ σ) (x ∘ σ) i
    have e : sourceRGRawMaskedInput d.family d.mask Kc =
        (fun j l z => if ∀ k, z k ∈ V then sourceRGRawMaskedInput d.family d.mask K j l z
          else 0) := uvPlane_maskedInput_restrict d.family d.mask V K
    refine (congrArg (fun F => correctionRetainedHistoryRow (q := d.pairs) (n := d.external)
      d.family g.value F (a ∘ σ) (x ∘ σ) i) e).trans (key.trans ?_)
    rw [mem_uvPlaneInternalWords] at hi
    push Not at hi
    obtain ⟨t, ht⟩ := hi
    refine ite_eq_right (fun hall => ht ?_)
    have := hall (Fin.castAdd d.external t)
    simpa [jetKernelOneStepOccurrences] using this
  have hRet (σ : Equiv.Perm (Fin d.external)) :
      Summable (fun i => ‖correctionRetainedHistoryRow (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask Kc) (a ∘ σ) (x ∘ σ) i‖) := by
    refine summable_of_ne_finset_zero (s := (uvPlaneInternalWords d.pairs V) ×ˢ Finset.univ) ?_
    intro i hi
    have : i.1 ∉ uvPlaneInternalWords d.pairs V := fun h => hi (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    rw [hrow σ i this, norm_zero]
  have hSum := correctionAlternatingHistoryRows_hasSum_of_summable (q := d.pairs) (n := d.external) d.family
    (fun j => (d.length j).symm ▸ d.even j) g.value (sourceRGRawMaskedInput d.family d.mask Kc) a x hRet
  have hSector (F : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
      sourceRGRawSector F d.external a x = F a x := by
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  have hCon : sourceRGRawColorContraction g (r+1) d Kc d.external a x =
      jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask Kc) a x :=
    hSector _
  rw [hCon]
  have hz : ∀ b ∉ (Finset.univ : Finset (Equiv.Perm (Fin d.external))) ×ˢ
      ((uvPlaneInternalWords d.pairs V) ×ˢ (Finset.univ : Finset
        (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex))),
      correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask Kc) a x b = 0 := by
    rintro ⟨σ, u, h⟩ hi
    have hu : u ∉ uvPlaneInternalWords d.pairs V := fun hu => hi (by simp [hu])
    simp only [correctionAlternatingHistoryRow]
    rw [hrow σ (u, h) hu, mul_zero]
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) hz
  rw [hSum.unique hfin]
  exact (Finset.sum_product _ _ _).trans
    (Finset.sum_congr rfl fun σ _ => Finset.sum_product _ _ _)

end TiltedIsing.Impl.RG.Packet3
