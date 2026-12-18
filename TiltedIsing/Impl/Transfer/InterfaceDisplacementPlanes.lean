-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceSortingAfterReconstruction
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementTails

/-! # The successive corrected heights have the common plane

See the proof of Theorem 6.3 [`thm:interface-gff-complete`]. The sorting step consumes the planes of the actual
decoded fields in the common lift. Apply the generic reconstructed-plane
lemma to `R₁`, then to `R₂`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

/-- If a common planar pattern contains both projected lower change
intervals, the full displacement is bounded by four times its tile count. -/
theorem interfacePlanarDisplacement_le_pattern_card (P : Finset (HexVertex × HexVertex))
    (z : ℤ × ℤ) (φ H S : ℤ)
    (h₁ : ∀ k : ℤ, min H φ ≤ k → k < max H φ →
      blackVertex (diagProj (z.1, z.2, k)) ∈ triangleSupport P)
    (h₂ : ∀ k : ℤ, min S H ≤ k → k < max S H →
      blackVertex (diagProj (z.1, z.2, k)) ∈ triangleSupport P) :
    (H - φ).natAbs + (S - H).natAbs ≤ 4 * P.card := by
  classical
  let project (k : ℤ) := blackVertex (diagProj (z.1, z.2, k))
  have hinj : Function.Injective project := by
    intro k l he
    have h := congrArg (fun v : HexVertex => v.1.1) he
    change z.1 - k = z.1 - l at h
    omega
  have hsize :=
    interfaceDisplacement_requires_footprint_card project (triangleSupport P)
      ((H - φ).natAbs + (S - H).natAbs) φ H S
      (fun _ => hinj.injOn) h₁ h₂ le_rfl
  have htri := card_triangleSupport_le P
  omega

/-- The two logarithmic corrections preserve the common reference plane,
giving the three plane inputs of the sorting step. -/
theorem interfaceReconstructedPlanes_of_logarithmicDisplacements
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) (a b : ℝ)
    (hφ : HasUniformPhysicalPlane
      (ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
        interfaceJointHorizontalFace)
      (fun z x => (interfacePhysicalHistoryHeight 2 (interfaceDecode x) z : ℝ)) a b)
    (h₁ : HasLogarithmicPhysicalDisplacement
      (ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
        interfaceJointHorizontalFace)
      (fun x z => (interfacePhysicalDisplacementOne (interfaceDecode x) z : ℝ)))
    (h₂ : HasLogarithmicPhysicalDisplacement
      (ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
        interfaceJointHorizontalFace)
      (fun x z => (interfacePhysicalDisplacementTwo (interfaceDecode x) z : ℝ))) :
    InterfaceReconstructedPlanes μJ a b := by
  have hH := physical_reconstruction_plane_transfer_of_logarithmic_displacement
    (fun x z => (interfacePhysicalDisplacementOne (interfaceDecode x) z : ℝ))
    (fun z x => (interfacePhysicalHistoryHeight 2 (interfaceDecode x) z : ℝ))
    (fun z x => (interfacePhysicalHistoryHeight 1 (interfaceDecode x) z : ℝ))
    a b (fun z x => by simp only [interfacePhysicalDisplacementOne, Int.cast_sub]; ring) h₁ hφ
  have hS := physical_reconstruction_plane_transfer_of_logarithmic_displacement
    (fun x z => (interfacePhysicalDisplacementTwo (interfaceDecode x) z : ℝ))
    (fun z x => (interfacePhysicalHistoryHeight 1 (interfaceDecode x) z : ℝ))
    (fun z x => (interfacePhysicalHistoryHeight 0 (interfaceDecode x) z : ℝ))
    a b (fun z x => by simp only [interfacePhysicalDisplacementTwo, Int.cast_sub]; ring) h₂ hH
  intro j
  fin_cases j
  · exact hS
  · exact hH
  · exact hφ

/-! ## Statement

See the proof of Theorem 6.3 [`thm:interface-gff-complete`]. `interfaceReconstructedPlanes_of_logarithmicDisplacements`
takes the reference plane and both logarithmic displacement conclusions
of the generic reconstruction lemma. All inputs are for the actual
decoder under horizontal conditioning. The conclusion gives the same
plane for the reference, intermediate and sorting fields.
-/

end TiltedIsing.Impl.Transfer
end
