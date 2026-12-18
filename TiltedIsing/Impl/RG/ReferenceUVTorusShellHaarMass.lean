-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVShellMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Weighted absolute mass of the actual shell on the quotient torus -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Absolute values of the antiperiodic shell depend only on the torus
displacement. The actual signed kernel continues to live on the lift. -/
theorem referenceUV_finiteShell_norm_cellLift
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (ω : Bool) (x : ℝ × ℝ) :
    ‖referenceDensityFiniteTorusShellKernel L hL M h ω
      (referenceUV_squareCellLift L (referenceUV_toSquareTorus L x))‖ =
      ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ := by
  let y := referenceUV_squareCellLift L (referenceUV_toSquareTorus L x)
  let a := referenceUV_liftImageIndex L x y
  have hy : y = x + referenceUV_imageDisplacement L a :=
    referenceUV_add_image_of_quotient_eq L x y (referenceUV_squareCellLift_quotient L _)
  change ‖referenceDensityFiniteTorusShellKernel L hL M h ω y‖ = _
  rw [hy, referenceUV_imageDisplacement, referenceTorus_finiteShell_add_image, norm_mul]
  have hs : ‖referenceDensityTorusImageSign a‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  rw [hs, one_mul]

/-- A centered torus representative has the quotient norm. -/
theorem referenceUV_squareCellLift_norm (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (z : ReferenceUVSquareTorus L) :
    ‖referenceUV_squareCellLift L z‖ = ‖z‖ := by
  have hnorm (x : AddCircle L) : ‖referenceUV_circleCellLift L x‖ = ‖x‖ := by
    have hc : (referenceUV_circleCellLift L x : AddCircle L) = x :=
      congrArg Prod.fst (referenceUV_squareCellLift_quotient L (x, 0))
    have hx := (AddCircle.measurableEquivIoc L (-L / 2) x).property
    change -L / 2 < referenceUV_circleCellLift L x ∧
      referenceUV_circleCellLift L x ≤ -L / 2 + L at hx
    symm
    calc
      ‖x‖ = ‖(referenceUV_circleCellLift L x : AddCircle L)‖ := congrArg norm hc.symm
      _ = ‖referenceUV_circleCellLift L x‖ := by
        rw [Real.norm_eq_abs, AddCircle.norm_coe_eq_abs_iff L hL.ne', abs_of_pos hL, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Prod.norm_def, Prod.norm_def]
  exact congrArg₂ max (hnorm z.1) (hnorm z.2)

/-- The weighted absolute shell function on torus edge displacements. -/
@[expose] noncomputable def referenceUV_torusShellEdgeMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ : ℝ)
    (z : ReferenceUVSquareTorus L) : ℝ≥0∞ :=
  let x := referenceUV_squareCellLift L z
  ENNReal.ofReal (‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2*κ*Real.sqrt ‖x‖)))

/-- The weighted line in the Haar integral is the actual line times
the edge weight, for any lifts of its endpoints. -/
theorem referenceUV_torusShellEdgeMass_eq
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool)
    (κ : ℝ) (a b : ℝ × ℝ) :
    referenceUV_torusShellEdgeMass L hL M h ω κ
        (referenceUV_toSquareTorus L (a-b)) =
      ENNReal.ofReal (‖referenceDensityFiniteTorusShellKernel L hL M h ω (a-b)‖ *
        referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L a)
          (referenceUV_toSquareTorus L b)) := by
  have he : referenceUV_toSquareTorus L (a-b) =
      referenceUV_toSquareTorus L a - referenceUV_toSquareTorus L b := by
    exact Prod.ext (AddCircle.coe_sub L a.1 b.1) (AddCircle.coe_sub L a.2 b.2)
  simp only [referenceUV_torusShellEdgeMass, referenceUV_steinerEdgeWeight]
  rw [referenceUV_finiteShell_norm_cellLift L hL M h ω (a-b),
    referenceUV_squareCellLift_norm L hL, he, dist_eq_norm]

theorem referenceUV_torusShellEdgeMass_measurable
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ : ℝ) :
    Measurable (referenceUV_torusShellEdgeMass L hL M h ω κ) := by
  let F := fun x : ℝ × ℝ => ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2*κ*Real.sqrt ‖x‖))
  have hF : Continuous F := by
    unfold F referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  exact hF.measurable.ennreal_ofReal.comp (referenceUV_squareCellLift_measurable L)

/-- A weighted shell line pays its uniform mass against Haar
measure, with the same normalization as the independent vertex
translations used in the BBF integral. -/
theorem referenceUV_torusShellEdgeMass_le (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ : ℝ),
        0 ≤ h → h ≤ M → cstar ≤ L * (2 : ℝ)^h → κ ≤ κ₀ →
          (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤
            ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  obtain ⟨κ₀,C,hκ₀,hC,hb⟩ := referenceUV_finiteShell_weighted_mass cstar hcstar
  refine ⟨κ₀,C,hκ₀,hC,?_⟩
  intro L _ hL M h ω κ h₀ hM hstop hκ
  let F := fun x : ℝ × ℝ => ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2*κ*Real.sqrt ‖x‖))
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hF : Continuous F := by
    unfold F referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hi : Integrable F m := hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hn : 0 ≤ᵐ[m] F := Filter.Eventually.of_forall fun x => by unfold F; positivity
  change (∫⁻ z, ENNReal.ofReal (F (referenceUV_squareCellLift L z)) ∂volume) ≤ _
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hF.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_le_ofReal (hb L hL M h ω κ h₀ hM hstop hκ)

end TiltedIsing.Impl.RG
