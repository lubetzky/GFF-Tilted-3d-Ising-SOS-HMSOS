-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectedLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
import Mathlib.Tactic

/-! # The signed native sum from the expanded absolute activity mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- The pointwise limit of the raw window coefficients stays in each
closed norm ball used to dominate those coefficients. -/
theorem vacuumPlanarInput_norm_le_of_windowLimit
    {ι : Type*} {l : Filter ι} [l.NeBot] (K : ι → SourceWord → Raw) (V B : SourceWord → Raw)
    (hlim : ∀ w n a z, Tendsto (fun W => K W w n a z) l (𝓝 (V w n a z)))
    (hK : ∀ W w n a z, ‖K W w n a z‖ ≤ ‖B w n a z‖) :
    ∀ w n a z, ‖V w n a z‖ ≤ ‖B w n a z‖ :=
  fun w n a z => le_of_tendsto (hlim w n a z).norm (Eventually.of_forall fun W => hK W w n a z)

private theorem selectedNative_child_norm_le
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (V B : SourceWord → Raw)
    (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt)
    (hV : ∀ w n a z, ‖V w n a z‖ ≤ ‖B w n a z‖)
    (hHistory : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin w.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family gc.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => B (subword w owner j))) (a ∘ σ) (z ∘ σ) i‖))
    (hRoot : Summable (vacuumPlanarCorrectionRootEnvelope gc B w n a z)) :
    ‖orderedField gc V w n a z‖ ≤ ‖vacuumPlanarCorrectedCoefficientEnvelope gc B w n a z‖ := by
  have h := (vacuumPlanar_orderedField_limit_of_expandedEnvelope (l := pure ())
    gc (fun _ : Unit => V) V B w n a z (fun _ _ _ _ => tendsto_const_nhds)
    (fun _ => hV) hV hHistory hRoot).1 ()
  refine h.trans_eq ?_
  unfold vacuumPlanarCorrectedCoefficientEnvelope
  rw [Complex.norm_real, Real.norm_of_nonneg]
  exact tsum_nonneg (fun i => by
    rcases i with i | (i | ⟨r,d⟩)
    · exact norm_nonneg _
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity)

private theorem selectedNative_row_norm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw)
    (w : SourceWord) (hw : w.length ≤ 2) (i : BulkVacuumRowIndex w.length)
    (h : ∀ u, u.length ≤ 2 → ∀ n (a : Fin (n+2) → JetLeg) (z : Fin (n+2) → Pt),
      ‖U u (n+2) a z‖ ≤ ‖B u (n+2) a z‖) :
    ‖bulkVacuumBBFRow g U w i‖ ≤ ‖bulkVacuumBBFRow g B w i‖ := by
  classical
  have h' (u : SourceWord) (hu : u.length ≤ 2) (n : ℕ) (hn : 2 ≤ n)
      (a : Fin n → JetLeg) (z : Fin n → Pt) : ‖U u n a z‖ ≤ ‖B u n a z‖ := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    exact h u hu k a z
  rcases i with ⟨r,d,owner,z,k⟩
  unfold bulkVacuumBBFRow
  dsimp only
  simp only [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold jetKernelOneStepInputProduct sourceRGRawMaskedInput
  rw [norm_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  split
  · have hsub : (subword w owner i).length ≤ 2 :=
      (List.length_filterMap_le _ _).trans (by simpa only [List.length_ofFn] using hw)
    exact h' _ hsub _ (by rw [d.length i]; omega) _ _
  · exact le_rfl

private theorem selectedNative_hasSum_prod {I J : Type*} (f : I × J → ℂ) (s : I → ℂ)
    (h : Summable (fun i => ‖f i‖)) (hs : ∀ i, HasSum (fun j => f (i,j)) (s i)) :
    HasSum f (∑' i, s i) := by
  refine h.of_norm.hasSum_iff.mpr ?_
  rw [h.of_norm.tsum_prod]
  exact tsum_congr (fun i => (hs i).tsum_eq)

/-- Specializing the expanded correction bound to a constant family
dominates every signed native row. The per-image row identity and
product summation identify the joint signed sum with the actual bulk scalar. -/
theorem vacuumPlanar_signedNative_hasSum_of_expandedActivityMass
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p) (V B : SourceWord → Raw)
    (T : RGTorusShape) (e : CoefficientRgEdge)
    (hV : ∀ w n a z, ‖V w n a z‖ ≤ ‖B w n a z‖)
    (hA : VacuumPlanarExpandedActivityMass gc g B T e) :
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    HasSum (fun j : Γ × BulkVacuumRowIndex 2 =>
      bulkVacuumBBFRow g (orderedField gc V) (word j.1) j.2)
      (∑' γ, connectedScalar g (orderedField gc V) (word γ)) := by
  intro Γ word
  obtain ⟨hHistory,hRoot,hMass⟩ := hA
  let C := vacuumPlanarCorrectedCoefficientEnvelope gc B
  let f (j : Γ × BulkVacuumRowIndex 2) :=
    bulkVacuumBBFRow g (orderedField gc V) (word j.1) j.2
  have hs : Summable (fun j => ‖f j‖) :=
    hMass.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
      selectedNative_row_norm_le g (orderedField gc V) C (word j.1) (by simp [word]) j.2
        (fun w hw n a z => selectedNative_child_norm_le gc V B w (n+2) a z hV
          (hHistory w) (hRoot w hw n a z)))
  apply selectedNative_hasSum_prod f _ hs
  intro γ
  exact bulkVacuumBBFRows_hasSum_of_summable g (orderedField gc V)
    (e := word γ) (by simp [word])
    (hs.comp_injective (i := fun i : BulkVacuumRowIndex 2 => (γ,i))
      (fun _ _ h => congrArg Prod.snd h))

end TiltedIsing.Impl.RG.Packet3

