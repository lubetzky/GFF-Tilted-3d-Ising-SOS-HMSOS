-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortPhysicalCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVProjectedPatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchChange
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
import Mathlib.Tactic

/-! # Charging the unary short UV cofactor to its thin and fat activities -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical

/-- At source word empty, the original endpoint amplitude splits into
the thin and fat prices. A free-source endpoint has zero amplitude. -/
theorem physicalT3_uvAmplitude_zero_norm_le_split
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge}
    (p : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))) :
    ‖physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E 0) p‖ ≤
      ∑ tag, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y tag p := by
  have hzero : torusFirstStepProjectSources T E 0 = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  rw [hzero]
  cases p with
  | inl P =>
    have he : rgTorusLabelledCoefficient D β ξ hT cut.cutoff.weights y P =
        rgTorusLabelledThinCoefficient D β hβ ξ hξ hT Q cut.cutoff.weights y P +
          rgTorusLabelledFatCoefficient D β hβ ξ hξ hT Q cut.cutoff.weights y P := by
      unfold rgTorusLabelledCoefficient rgTorusLabelledThinCoefficient rgTorusLabelledFatCoefficient
      rw [Q.torus_fat_part_definition T hT P, Q.torus_thin_part_definition T hT P]
      simp only [rgSplitFatCoefficient, Complex.ofReal_sub]
      ring
    simp only [physicalTorusOuterAmplitude, torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier,
      Pi.zero_apply, Complex.exp_zero, Finset.prod_const_one, mul_one, norm_mul, torusFirstTreesPatchInputSign,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, torusFirstTreesInputBaseScalar,
      he, Fintype.sum_bool, vacuumTorusEndpointSplitMass, ite_true, Bool.false_eq_true, ite_false]
    exact (norm_add_le _ _).trans_eq (add_comm _ _)
  | inr e =>
    simp [physicalTorusOuterAmplitude, torusFirstTreesInputSourceFactor, vacuumTorusEndpointSplitMass]

/-- One and the same residual may be priced by a different patch for each
endpoint coefficient. A zero part is handled before division by its patch
determinant. The power (p^2) for the residual marks spends the reserve
between `exp (2ηp)` in the cofactor and `exp (3ηp)` in the activity. -/
theorem physicalT3_uvShortPatch_charge_le_of_splitCaps
    {η residual δ lineMass : ℝ} (hη : 0 < η)
    (hδ : 0 ≤ δ) (hline : 0 ≤ lineMass) (n pairs : ℕ) (hn : n ≤ pairs)
    (coeff det border : Bool → ℝ)
    (hcoeff : ∀ tag, 0 ≤ coeff tag) (hdet : ∀ tag, 0 ≤ det tag)
    (hborder : ∀ tag, 0 ≤ border tag) (hregular : ∀ tag, coeff tag ≠ 0 → det tag ≠ 0)
    (hcap : ∀ tag, residual * det tag ≤
      δ * ((n : ℝ)^2 * (Real.exp (2*η*pairs) * border tag) * lineMass)) :
    (∑ tag, coeff tag) * residual ≤ δ * (2 / η^2 * lineMass) *
      (∑ tag, coeff tag / det tag * (Real.exp (3*η*pairs) * border tag)) := by
  have hp : 0 ≤ (pairs : ℝ) := Nat.cast_nonneg _
  have hn' : (n : ℝ) ≤ pairs := by exact_mod_cast hn
  have hη₂ : 0 < η^2 := pow_pos hη _
  have hdegree : (n : ℝ)^2 ≤ 2 / η^2 * Real.exp (η*pairs) := by
    have hh := Real.pow_div_factorial_le_exp (η * pairs) (mul_nonneg hη.le hp) 2
    norm_num at hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hη₂).2
    calc
      (n : ℝ)^2 * η^2 ≤ (pairs : ℝ)^2 * η^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' 2) hη₂.le
      _ = (η * pairs)^2 := by ring
      _ ≤ 2 * Real.exp (η*pairs) := by linarith only [hh]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro tag _
  by_cases hc : coeff tag = 0
  · simp [hc]
  have hd : 0 < det tag := lt_of_le_of_ne (hdet tag) (Ne.symm (hregular tag hc))
  have hq : 0 ≤ coeff tag / det tag := div_nonneg (hcoeff tag) hd.le
  calc
    coeff tag * residual = (coeff tag / det tag) * (residual * det tag) := by
      field_simp [hd.ne']
    _ ≤ (coeff tag / det tag) *
        (δ * ((n : ℝ)^2 * (Real.exp (2*η*pairs) * border tag) * lineMass)) :=
      mul_le_mul_of_nonneg_left (hcap tag) hq
    _ ≤ (coeff tag / det tag) *
        (δ * ((2 / η^2 * Real.exp (η*pairs)) * (Real.exp (2*η*pairs) * border tag) * lineMass)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdegree (mul_nonneg (Real.exp_nonneg _) (hborder tag))) hline) hδ) hq
    _ = _ := by
      rw [show 3*η*pairs = η*pairs + 2*η*pairs by ring, Real.exp_add]
      ring

/-- Four emitted slots fix the balanced choice via its complement.
This is a bound before any Fourier or upper receiving assignments. -/
theorem physicalT3_uvFourSlotChoice_card_le {N : ℕ} (colour : Fin N → Bool) :
    Fintype.card {s : TorusFirstStepBBFChoice colour //
      firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = 4} ≤ N.choose 4 := by
  classical
  let I := {s : TorusFirstStepBBFChoice colour //
    firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = 4}
  let C := (Finset.univ : Finset (Fin N)).powersetCard 4
  let f (s : I) : C := ⟨s.val.valᶜ, by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    let e : {i : Fin N // firstTreeChoiceRole colour s.val.val i = .external} ≃ ↥(s.val.valᶜ) :=
      Equiv.subtypeEquivRight fun i => by
        simp only [Finset.mem_compl, firstTreeChoiceRole]
        by_cases hi : i ∈ s.val.val <;> cases hc : colour i <;> simp [hi, hc]
    exact ((Fintype.card_coe _).symm.trans (Fintype.card_congr e).symm).trans s.property⟩
  have h : Function.Injective f := by
    intro s t hst
    have he : s.val.valᶜ = t.val.valᶜ := congrArg Subtype.val hst
    exact Subtype.ext (Subtype.ext (compl_injective he))
  change Fintype.card I ≤ N.choose 4
  refine (Fintype.card_le_of_injective f h).trans_eq ?_
  rw [Fintype.card_coe]
  change ((Finset.univ : Finset (Fin N)).powersetCard 4).card = N.choose 4
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end TiltedIsing.Impl.RG.Packet3
