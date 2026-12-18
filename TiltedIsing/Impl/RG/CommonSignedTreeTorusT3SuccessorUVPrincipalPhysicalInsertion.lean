-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalCompensatorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionShellMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalInsertionMass
import Mathlib.Tactic

/-! # Weighted physical insertion on the rescaled principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Transfer

/-- The two diagonal jet rescalings give the exact normalized covariance
and transpose the normalized compensator in the orientation of the
physical principal covariance power. -/
theorem uvPrincipalSectionMatrices_eq_rescaled
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let D := Matrix.diagonal d
    let D' := Matrix.diagonal (fun i => (d i)⁻¹)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    D' * C * D' = (fun i j => jetKernelOneStepJetPairing P.s0.val g.value
      ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)) ∧
      D * J.transpose * D = (D * J * D).transpose := by
  intro d D D' C J g
  constructor
  · ext i j
    simp only [D', Matrix.mul_diagonal, Matrix.diagonal_mul, C,
      vacuumPlanarSpatial_sectionCutoffMatrix, d, g, jetKernelOneStepJetPairing]
    ring
  · simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Each insertion in the rescaled physical principal covariance has a
section-independent weighted mass. The single scale from the onsite
compensator cancels the inverse scale in the shell line mass. -/
theorem uvPrincipalSectionInsertion_weightedMass_of_control
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (h : 2*a ≤ κ*Real.sqrt P.s0.val)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let z i := (ix i).2.val
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let D := Matrix.diagonal d
    let J := D * vacuumPlanarSpatial_windowCompensator P V ix * D
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let C : Matrix (Fin m) (Fin m) ℂ :=
      fun i j => jetKernelOneStepJetPairing P.s0.val g.value ((ix i).1, z i) ((ix j).1, z j)
    let N := -(J.transpose * C)
    let q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    (∀ i, ∑ j, firstIntegrationSpatialWeight a (z i-z j) * ‖N i j‖ ≤ q) ∧
    (∀ j, ∑ i, firstIntegrationSpatialWeight a (z i-z j) * ‖N i j‖ ≤ q) := by
  intro z d D J g C N q
  obtain ⟨hJr, hJc, hJs⟩ := uvPrincipalWindowCompensator_rescaled_mass P V ix
  obtain ⟨hCr, hCc⟩ := uvPrincipalSectionShell_mass_le_of_control O H ha h ix
  have hJnonneg : 0 ≤ 6 * P.s0.val * ‖P.y‖ :=
    mul_nonneg (mul_nonneg (by norm_num) P.s0.property.le) (norm_nonneg _)
  have hCnonneg : 0 ≤ (Fintype.card JetLeg : ℝ) * (Ci / P.s0.val) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg H.line_pos.le P.s0.property.le)
  have hsite (i j : Fin m) (hij : J i j ≠ 0) : z i = z j :=
    congrArg Subtype.val (hJs i j hij)
  have hmass := uvPrincipalInsertion_weightedMass_le_of_onsite z J C hJnonneg hCnonneg
    hJr hJc hsite hCr hCc
  have hq : (6 * P.s0.val * ‖P.y‖) * ((Fintype.card JetLeg : ℝ) * (Ci / P.s0.val)) = q := by
    dsimp only [q]
    field_simp [P.s0.property.ne']
  rw [hq] at hmass
  exact hmass

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
