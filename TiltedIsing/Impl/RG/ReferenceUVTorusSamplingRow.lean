-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointReconstruction
import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Periodized reconstruction rows on a commensurate torus -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A twisted row on the finite lattice quotient. The real offset
may lie anywhere on the lift of the continuum torus. -/
@[expose] noncomputable def referenceUV_torusTwistedSamplingRow
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Γ → ℂ) (k : ℝ × ℝ → ℂ)
    (x : ℝ × ℝ) (a : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  ∑' b : Γ, τ b*k (x-rgIntegerDisplacement (infraredTorusImageEquiv Γ (a,b)))

/-- The weighted sampled row on the quotient is bounded by the
same translated planar row. A unit-modulus twist and the choice
of lattice representatives do not change this bound. -/
theorem referenceUV_torusTwistedSamplingRow_mass_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (hΓ : ∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0)
    (τ : Γ → ℂ) (hτ : ∀ b, ‖τ b‖ = 1)
    (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (C : ℝ≥0∞)
    (hrow : (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z))*
      ‖k (x-rgIntegerDisplacement z)‖ₑ) ≤ C) :
    let p (a : (ℤ × ℤ) ⧸ Γ) := referenceUV_toSquareTorus L (rgIntegerDisplacement (infraredTorusImageEquiv Γ (a,0)))
    (∑ a, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L x) (p a))*
      ‖referenceUV_torusTwistedSamplingRow Γ τ k x a‖ₑ) ≤ C := by
  classical
  intro p
  let E := infraredTorusImageEquiv Γ
  let Q := referenceUV_toSquareTorus L
  let F (z : ℤ × ℤ) := k (x-rgIntegerDisplacement z)
  let W (z : ℤ × ℤ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z))
  let V (a : (ℤ × ℤ) ⧸ Γ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (Q x) (p a))
  have hq (a : (ℤ × ℤ) ⧸ Γ) (b : Γ) : Q (rgIntegerDisplacement (E (a,b))) = p a := by
    unfold E
    rw [infraredTorusImageEquiv_add]
    have hdisp : rgIntegerDisplacement (infraredTorusImageEquiv Γ (a,0)+b.val) =
        rgIntegerDisplacement (infraredTorusImageEquiv Γ (a,0))+rgIntegerDisplacement b.val := by
      ext <;> simp [rgIntegerDisplacement]
    have hd : Q (rgIntegerDisplacement b.val) = 0 := hΓ b
    rw [hdisp, show ∀ x y, Q (x+y) = Q x+Q y from fun _ _ => rfl, hd, add_zero]
  have hV (a : (ℤ × ℤ) ⧸ Γ) (b : Γ) : V a ≤ W (E (a,b)) := by
    have hd : dist (Q x) (p a) ≤ dist x (rgIntegerDisplacement (E (a,b))) := by
      rw [← hq a b, dist_eq_norm, dist_eq_norm]
      change ‖Q (x-rgIntegerDisplacement (E (a,b)))‖ ≤ ‖x-rgIntegerDisplacement (E (a,b))‖
      exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
    unfold V W referenceUV_steinerEdgeWeight
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hθ (a : (ℤ × ℤ) ⧸ Γ) :
      ‖referenceUV_torusTwistedSamplingRow Γ τ k x a‖ₑ ≤ ∑' b : Γ, ‖F (E (a,b))‖ₑ := by
    have h := enorm_tsum_le_tsum_enorm (f := fun b : Γ => τ b*F (E (a,b)))
    have hτ' (b : Γ) : ‖τ b‖ₑ = 1 := by rw [← ofReal_norm,hτ,ENNReal.ofReal_one]
    simpa only [referenceUV_torusTwistedSamplingRow, E, F, enorm_mul, hτ', one_mul] using h
  calc
    _ ≤ ∑ a, ∑' b : Γ, W (E (a,b))*‖F (E (a,b))‖ₑ := by
      apply Finset.sum_le_sum
      intro a _
      refine (mul_le_mul' le_rfl (hθ a)).trans ?_
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun b => mul_le_mul' (hV a b) le_rfl
    _ = ∑' u : ((ℤ × ℤ) ⧸ Γ) × Γ, W (E u)*‖F (E u)‖ₑ := by
      rw [ENNReal.tsum_prod', tsum_fintype]
    _ = ∑' z : ℤ × ℤ, W z*‖F z‖ₑ := E.tsum_eq (fun z => W z*‖F z‖ₑ)
    _ ≤ C := hrow

/-- A planar reconstruction of a unitary lattice character induces
the exact finite-quotient reconstruction with the character's
restriction as the twist. This preserves the signed plane-wave
pairing on the retained band. -/
theorem referenceUV_torusTwistedSamplingRow_pair
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (χ : AddChar (ℤ × ℤ) ℂ) (hχ : ∀ y, ‖χ y‖ = 1)
    (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (v : ℂ)
    (hk : Summable (fun y : ℤ × ℤ => ‖k (x-rgIntegerDisplacement y)‖))
    (hrec : HasSum (fun y : ℤ × ℤ => k (x-rgIntegerDisplacement y)*χ y) v) :
    (∑ a, referenceUV_torusTwistedSamplingRow Γ (fun b => χ b.val) k x a *
      χ (infraredTorusImageEquiv Γ (a,0))) = v := by
  let E := infraredTorusImageEquiv Γ
  let F (y : ℤ × ℤ) := k (x-rgIntegerDisplacement y)*χ y
  have hF : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_mul, hχ, mul_one] using hk
  have hE : Summable (fun u : ((ℤ × ℤ) ⧸ Γ) × Γ => F (E u)) :=
    hF.comp_injective E.injective
  calc
    _ = ∑ a, ∑' b : Γ, F (E (a,b)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [referenceUV_torusTwistedSamplingRow, ← tsum_mul_right]
      apply tsum_congr
      intro b
      simp only [F, E, infraredTorusImageEquiv_add Γ a b, AddChar.map_add_eq_mul]
      ring
    _ = ∑' u : ((ℤ × ℤ) ⧸ Γ) × Γ, F (E u) := by rw [hE.tsum_prod, tsum_fintype]
    _ = ∑' y, F y := E.tsum_eq F
    _ = v := hrec.tsum_eq

/-- Integrating the translated rows pays the fixed root. On a
commensurate torus with one grid point per unit cell, this has the
same constant as the nonroot row bound. -/
theorem referenceUV_torusSamplingRoot_mass_le
    {P : Type*} [Fintype P] [Nonempty P]
    (L : ℝ) [Fact (0 < L)] (p : P → ReferenceUVSquareTorus L)
    (b : ReferenceUVSquareTorus L → ℝ≥0∞) (hb : Measurable b)
    (C : ℝ≥0∞) (hvol : (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤ Fintype.card P)
    (hrow : ∀ x, ∑ a : P, b (x-p a) ≤ C) :
    (∫⁻ x, b x ∂volume) ≤ C := by
  let ν : Measure (ReferenceUVSquareTorus L) := volume
  letI : ν.IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod (volume : Measure (AddCircle L))).IsAddRightInvariant
    infer_instance
  let c : ℝ≥0∞ := Fintype.card P
  have hc : c ≠ 0 := by simp [c, Fintype.card_ne_zero]
  have hct : c ≠ ⊤ := ENNReal.natCast_ne_top _
  have he (a : P) : (∫⁻ x, b (x-p a) ∂ν) = ∫⁻ x, b x ∂ν := by
    simpa only [Function.comp_apply, sub_eq_add_neg] using
      (measurePreserving_add_right ν (-p a)).lintegral_comp hb
  have h : c*(∫⁻ x, b x ∂ν) ≤ c*C := by
    calc
      _ = ∑ a : P, ∫⁻ x, b (x-p a) ∂ν := by simp [he, c, nsmul_eq_mul]
      _ = ∫⁻ x, ∑ a : P, b (x-p a) ∂ν := by
        exact (lintegral_finsetSum (μ := ν) Finset.univ
          (f := fun a x => b (x-p a)) (fun a _ => hb.comp (measurable_id.sub measurable_const))).symm
      _ ≤ ∫⁻ _x, C ∂ν := lintegral_mono hrow
      _ ≤ _ := by rw [lintegral_const]; exact (mul_comm C _).le.trans (mul_le_mul' hvol le_rfl)
  have h' := mul_le_mul' (le_rfl (a := c⁻¹)) h
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul, one_mul] at h'

end TiltedIsing.Impl.RG
