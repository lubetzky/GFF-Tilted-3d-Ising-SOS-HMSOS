-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTunedBoundaryGauge
public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
public import TiltedIsing.Impl.Transfer.WitnessLastModeMomentum
import TiltedIsing.Impl.Transfer.WitnessGoodTwist
import Mathlib.Tactic

/-! # The sampled reciprocal grid in the tuned boundary coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

private theorem momentumGrid_mem_iff_periodPhases
    (B : RGPeriodBasis) (θ : ℝ × ℝ) (k : FourierTorus) :
    k ∈ rgMomentumGrid B θ ↔
      rgPeriodPhase B.a B.c k = (θ.1 : AddCircle (2 * Real.pi)) ∧
      rgPeriodPhase B.b B.d k = (θ.2 : AddCircle (2 * Real.pi)) := by
  constructor
  · intro hk
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
    exact rgMomentumPoint_periodPhases B θ m
  · obtain ⟨u, v⟩ := k
    obtain ⟨x⟩ := u
    obtain ⟨y⟩ := v
    rintro ⟨ha, hb⟩
    let k₀ : FourierTorus := ((x : AddCircle (2 * Real.pi)), (y : AddCircle (2 * Real.pi)))
    change rgPeriodPhase B.a B.c k₀ = _ at ha
    change rgPeriodPhase B.b B.d k₀ = _ at hb
    change k₀ ∈ _
    dsimp only [k₀] at ha hb
    rw [rgPeriodPhase_coe, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at ha hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have hi' : 2 * Real.pi * (i : ℝ) + θ.1 = (B.a : ℝ) * x + B.c * y := by
      rw [zsmul_eq_mul] at hi
      linarith only [hi]
    have hj' : 2 * Real.pi * (j : ℝ) + θ.2 = (B.b : ℝ) * x + B.d * y := by
      rw [zsmul_eq_mul] at hj
      linarith only [hj]
    have hm : rgMomentumPoint B θ (i, j) =
        ((x : AddCircle (2 * Real.pi)), (y : AddCircle (2 * Real.pi))) := by
      apply Prod.ext <;> simp only [rgMomentumPoint] <;>
        apply congrArg (fun t : ℝ => (t : AddCircle (2 * Real.pi))) <;> rw [hi', hj']
      · linear_combination x * B.left₁₁ + y * B.left₂₁
      · linear_combination x * B.left₁₂ + y * B.left₂₂
    simpa only [hm] using rgMomentumPoint_mem_rgMomentumGrid B θ (i, j)

private noncomputable def boundaryMomentumEquiv : FourierTorus ≃ Circle × Circle :=
  let e := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').toEquiv
  e.prodCongr e

private theorem boundaryMomentumEquiv_apply (k : FourierTorus) :
    boundaryMomentumEquiv k = (AddCircle.toCircle k.1, AddCircle.toCircle k.2) := by
  apply Prod.ext <;> exact AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne' _

private theorem boundaryMomentumEquiv_projection (k : ℝ × ℝ) :
    boundaryMomentumEquiv (rgFourierProjection k) = freeSectorMomentumPoint k := by
  rw [boundaryMomentumEquiv_apply]
  simp [rgFourierProjection, freeSectorMomentumPoint, AddCircle.toCircle_apply_mk,
    Real.two_pi_pos.ne']

private theorem boundaryModeShift_character (T : RGTorusShape) (z : Circle × Circle) :
    freeSectorMomentumPoint (rgKasteleynModeShift T (hmsosTunedBoundaryEdgePhases z)) =
      freeSectorPeriodCharacter T z := by
  let y := hmsosTunedBoundaryEdgePhases z
  have hy : y 2 = (z.2 : ℂ)⁻¹ := by
    simp [y, hmsosTunedBoundaryEdgePhases, show honeycombOffset 2 = 0 from rfl]
  have he := Complex.norm_mul_exp_arg_mul_I (y 2)
  rw [norm_hmsosTunedBoundaryEdgePhases z 2, Complex.ofReal_one, one_mul] at he
  have hg : torusFirstStepModeGauge y = (z.2 : ℂ) := by
    rw [torusFirstStepModeGauge, mul_neg, Complex.exp_neg, mul_comm Complex.I, he, hy, inv_inv]
  have h₁ : torusFirstStepModeGauge y * y 1 = (z.1 : ℂ) := by
    rw [hg]
    change (z.2 : ℂ) * ((z.2⁻¹ * freeSectorLatticeCharacter z (honeycombOffset 1) : Circle) : ℂ) = _
    rw [← Circle.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    simp [freeSectorLatticeCharacter,
      show honeycombOffset 1 = (1, 0) from rfl]
  have h₀ : torusFirstStepModeGauge y * y 0 = (z.2 : ℂ) := by
    have hy₀ : y 0 = 1 := hmsosTunedBoundaryEdgePhases_zero z
    rw [hg, hy₀, mul_one]
  rw [show freeSectorPeriodCharacter T z = freeSectorMomentumCharacter T (freeSectorPrincipalAngles z)
    by rw [← freeSectorPeriodCharacter_momentumPoint, freeSectorMomentumPoint_principalAngles]]
  change freeSectorMomentumPoint (rgKasteleynModeShift T y) = _
  simp [rgKasteleynModeShift, torusFirstStepOrientationAngle, rgKasteleynModeBasis,
    freeSectorMomentumCharacter, freeSectorPrincipalAngles, freeSectorMomentumPoint,
    h₁, h₀, sub_eq_add_neg, neg_mul]

/-- §5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`]. The sampled reciprocal grid
in the zero-source calculation is exactly the boundary-character fiber
used in the tuned product, including at singular twists. -/
theorem hmsosTunedBoundaryProduct_eq_rgMomentumGrid
    (T : RGTorusShape) (P : PhysicalDispersionSetup) (z : Circle × Circle) :
    (∏ u ∈ freeSectorCharacterGrid T (freeSectorPeriodCharacter T z),
      physicalDressedDispersion P (freeSectorPrincipalAngles u)) =
    ∏ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T (hmsosTunedBoundaryEdgePhases z)), rgDressedFourierDispersion P k := by
  let θ := rgKasteleynModeShift T (hmsosTunedBoundaryEdgePhases z)
  let B := rgKasteleynModeBasis T.basis
  let e := boundaryMomentumEquiv
  have hgrid : (rgMomentumGrid B θ).map e.toEmbedding =
      freeSectorCharacterGrid T (freeSectorPeriodCharacter T z) := by
    ext u
    obtain ⟨k, rfl⟩ := e.surjective u
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_freeSectorCharacterGrid,
      ← boundaryModeShift_character T z, momentumGrid_mem_iff_periodPhases]
    change _ ↔ freeSectorPeriodCharacter T (boundaryMomentumEquiv k) = _
    rw [boundaryMomentumEquiv_apply]
    simp only [freeSectorPeriodCharacter, freeSectorMomentumPoint, Prod.mk.injEq]
    simp only [← AddCircle.toCircle_zsmul, ← AddCircle.toCircle_add]
    rw [← show AddCircle.toCircle (θ.1 : AddCircle (2 * Real.pi)) = Circle.exp θ.1 by
          simp [AddCircle.toCircle_apply_mk, Real.two_pi_pos.ne'],
        ← show AddCircle.toCircle (θ.2 : AddCircle (2 * Real.pi)) = Circle.exp θ.2 by
          simp [AddCircle.toCircle_apply_mk, Real.two_pi_pos.ne']]
    simp only [(AddCircle.injective_toCircle Real.two_pi_pos.ne').eq_iff, rgPeriodPhase, B,
      rgKasteleynModeBasis]
  rw [← hgrid, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k _
  change physicalDressedDispersion P (freeSectorPrincipalAngles (e k)) =
    rgDressedFourierDispersion P k
  have hk : rgFourierProjection (freeSectorPrincipalAngles (e k)) = k := by
    apply e.injective
    rw [boundaryMomentumEquiv_projection, freeSectorMomentumPoint_principalAngles]
  rw [← rgDressedFourierDispersion_projection, hk]

end TiltedIsing.Impl.Transfer
