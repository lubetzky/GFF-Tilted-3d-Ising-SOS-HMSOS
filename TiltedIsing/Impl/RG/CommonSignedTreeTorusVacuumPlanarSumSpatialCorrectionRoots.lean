-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # The selected signed correction sum on a finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Topology
open scoped FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarCorrectionRootsRing (d : ℕ) :
    IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance vacuumPlanarCorrectionRootsSMul (d : ℕ) :
    ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

/-- Each finite-section corrected coefficient through source degree
two has a genuine sum over the original carry, unary and branching
roots. The pointwise restriction spends the same compensated
absolute budget as the untruncated field. -/
theorem vacuumPlanarSpatial_correctionRoots_hasSum_of_selectedMass
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p)
    (B U : SourceWord → Raw) (T : RGTorusShape) (e : CoefficientRgEdge)
    (hMass : VacuumPlanarExpandedActivityMass gc g B T e)
    (hU : ∀ w n α x, ‖U w n α x‖ ≤ ‖B w n α x‖)
    (V : Finset Pt) (w : SourceWord) (hw : w.length ≤ 2)
    (n : ℕ) (α : Fin (n+2) → JetLeg) (x : Fin (n+2) → Pt) :
    let K := vacuumPlanarSpatialRestrict V U
    let row : OrderedFieldRoot → ℂ := fun i => orderedFieldRoot gc K w i (n+2) α x
    Summable (fun i => ‖row i‖) ∧ HasSum row (orderedField gc K w (n+2) α x) := by
  classical
  intro K row
  obtain ⟨hHistory, hRoots, _⟩ := hMass
  have hK (u : SourceWord) (k : ℕ) (a : Fin k → JetLeg) (z : Fin k → Pt) :
      ‖K u k a z‖ ≤ ‖B u k a z‖ := by
    unfold K vacuumPlanarSpatialRestrict
    split
    · exact hU _ _ _ _
    · rw [norm_zero]
      exact norm_nonneg _
  have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :
      ‖((r+1).factorial : ℂ)⁻¹ * allocate w K
          (fun Z => sourceRGRawColorContraction gc (r+1) d Z (n+2) α x)‖ ≤
        vacuumPlanarAllocatedCorrectionEnvelope gc d B w (n+2) α x :=
    (vacuumPlanarAllocatedCorrection_limit_of_histories (l := pure ())
      gc d (fun _ : Unit => K) K B w (fun _ _ _ _ => tendsto_const_nhds)
      (fun _ => hK) hK (n+2) α x (hHistory w r d)).1 ()
  have hBound (i : OrderedFieldRoot) :
      ‖row i‖ ≤ vacuumPlanarCorrectionRootEnvelope gc B w (n+2) α x i := by
    rcases i with _ | (d | ⟨r,d⟩)
    · exact hK _ _ _ _
    · change ‖orderedFieldRoot gc K w (.inr (.inl d)) (n+2) α x‖ ≤ _
      rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
      exact hDatum d.datum
    · exact hDatum d
  have h := (hRoots w hw n α x).of_nonneg_of_le (fun i => norm_nonneg _) hBound
  exact ⟨h, (orderedField_eq_tsum_roots_of_summable gc K w (n+2) α x h).symm ▸
    h.of_norm.hasSum⟩

/-- On the finite section the signed correction root sum is the
exterior polynomial of the restricted corrected kernel. The finite
ordered word sum is taken with the original field factorials. -/
theorem vacuumPlanarSpatial_correctionRootPolynomials_hasSum_of_selectedMass
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p)
    (B U : SourceWord → Raw) (T : RGTorusShape) (e : CoefficientRgEdge)
    (hMass : VacuumPlanarExpandedActivityMass gc g B T e)
    (hU : ∀ w n α x, ‖U w n α x‖ ≤ ‖B w n α x‖)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (w : SourceWord) (hw : w.length ≤ 2) :
    let K := vacuumPlanarSpatialRestrict V U
    HasSum (fun i : OrderedFieldRoot =>
      vacuumPlanarSpatial_rawPolynomial V cut ix (orderedFieldRoot gc K w i))
      (vacuumPlanarSpatial_rawPolynomial V cut ix
        (vacuumPlanarSpatialRestrict V (orderedField gc K) w)) := by
  classical
  intro K
  have hcoord (n : ℕ) (hn : 2 ≤ n) (a : Fin n → JetLeg) (x : Fin n → V) :
      HasSum (fun i : OrderedFieldRoot => orderedFieldRoot gc K w i n a (Subtype.val ∘ x))
        (vacuumPlanarSpatialRestrict V (orderedField gc K) w n a (Subtype.val ∘ x)) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have h := (vacuumPlanarSpatial_correctionRoots_hasSum_of_selectedMass gc g B U T e hMass hU
      V w hw k a (Subtype.val ∘ x)).2
    have hx : ∀ j, (Subtype.val ∘ x) j ∈ V := fun j => (x j).property
    simp only [vacuumPlanarSpatialRestrict, ite_eq_left hx]
    exact h
  unfold vacuumPlanarSpatial_rawPolynomial
  apply hasSum_sum
  intro a _
  have hdeg := (Finset.mem_filter.mp a.1.property).2.1
  have h := hcoord a.1.val hdeg (fun j => (a.2 j).1) (fun j => (a.2 j).2)
  exact (h.mul_left ((a.1.val.factorial : ℂ)⁻¹)).smul_const _

end TiltedIsing.Impl.RG.Packet3

