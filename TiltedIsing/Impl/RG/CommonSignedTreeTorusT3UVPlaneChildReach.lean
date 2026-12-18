-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOriginalPlaneChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalPatternReach
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalFastAnchor
import Mathlib.Tactic

/-! # Every leg of a nonzero fast child is within twice its length of every primitive vertex

For an original fast raw address `(k, I, P, h)` of nonzero weight at the word `(α, x)`, every leg
position `x t` is the position of one of the outputs of the window (a nonzero weight forces the
output support to be exactly the set of outputs assigned to the legs), and every support vertex of
every primitive is within twice the outgoing length of every output. Hence every leg of the word is
within twice the length of every primitive vertex, and any two legs are within four times the
length.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

theorem uvPlane_input_support_nonempty (P : TorusFirstTreesPlanarInput) : P.support.Nonempty := by
  cases P with
  | inl P =>
    obtain ⟨e, he⟩ := P.nonempty
    refine ⟨e.1, ?_⟩
    change e.1 ∈ rgPlanarPatternSupportFinset P
    rw [← Finset.mem_coe, rgPlanarPatternSupportFinset_coe]
    exact ⟨e, he, Or.inl rfl⟩
  | inr e => exact ⟨e.val.1, by simp [TorusFirstTreesPlanarInput.support]⟩

/-- **A nonzero fast child is concentrated near each of its primitive vertices.** Every leg of
a nonzero fast child lies within twice the length of the child of every support vertex of every
primitive, in Kasteleyn mode coordinates. -/
theorem uvPlaneFastRawAddress_inr_vertex_dist_le
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt)
    (k : O) (I : Finset (Fin (2 * d))) (P : Fin (k.val + 1) → A)
    (hh : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
    (hw : UVPlaneFastRawAddress.weight C loc emit amp (uvPlaneSupportSites sites) J w m α x
      (Sum.inr ⟨k, I, P, hh⟩ : UVPlaneFastRawAddress A O d) ≠ 0)
    (t : Fin m) {v : Fin (k.val + 1)} {a : HexVertex} (ha : a ∈ (P v).val.support) :
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - x t) ≤
      2 * UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
        (Sum.inr ⟨k, I, P, hh⟩ : UVPlaneFastRawAddress A O d) := by
  simp only [UVPlaneFastRawAddress.weight] at hw
  split_ifs at hw with h1 h2
  swap
  · exact absurd rfl hw
  swap
  · exact absurd rfl hw
  have hW := right_ne_zero_of_mul (right_ne_zero_of_mul hw)
  have hI := physicalT3PlaneFastHistoryWeight_ne_zero_imp C loc emit amp _ I hh hW
  have hmem : initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i) t ∈
      I.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) := by
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  obtain ⟨j, hjI, hj⟩ := Finset.mem_image.mp hmem
  rw [hI] at hjI
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hjI
  have hsite : torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (hh.2.2.2 i)).2 =
      x t := by
    have h3 := congrArg Prod.snd hj
    rw [uvPlaneSupportSites_windowOutput] at h3
    simp only [initialEndpoint_originalTuple] at h3
    exact (neg_inj.mp h3.symm).symm
  rw [UVPlaneFastRawAddress.length_eq_assignedChildLength]
  have := UVPlaneFastTupleHistory.vertex_dist_le_outgoingLength
    (UVPlaneFastTupleHistory.ofProduction hh)
    (fun j => torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (hh.2.2.2 j)).2)
    i v ha
  rw [← hsite]
  exact this

/-- Any two legs of a nonzero fast child are within four times its length. -/
theorem uvPlaneFastRawAddress_inr_leg_dist_le
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt)
    (k : O) (I : Finset (Fin (2 * d))) (P : Fin (k.val + 1) → A)
    (hh : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
    (hw : UVPlaneFastRawAddress.weight C loc emit amp (uvPlaneSupportSites sites) J w m α x
      (Sum.inr ⟨k, I, P, hh⟩ : UVPlaneFastRawAddress A O d) ≠ 0) (t t' : Fin m) :
    firstIntegrationLatticeLength (x t - x t') ≤
      4 * UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
        (Sum.inr ⟨k, I, P, hh⟩ : UVPlaneFastRawAddress A O d) := by
  obtain ⟨a, ha⟩ := uvPlane_input_support_nonempty (P 0).val
  have h1 := uvPlaneFastRawAddress_inr_vertex_dist_le C loc emit amp sites J w m α x k I P hh hw t ha
  have h2 := uvPlaneFastRawAddress_inr_vertex_dist_le C loc emit amp sites J w m α x k I P hh hw t' ha
  have h3 := firstIntegrationLatticeLength_add_le (x t - torusFirstStepModeCoordinates a.1)
    (torusFirstStepModeCoordinates a.1 - x t')
  have h4 : x t - torusFirstStepModeCoordinates a.1 + (torusFirstStepModeCoordinates a.1 - x t') =
      x t - x t' := by abel
  rw [h4] at h3
  rw [firstIntegrationLatticeLength_sub_comm] at h1
  linarith

end TiltedIsing.Impl.RG.Packet3
