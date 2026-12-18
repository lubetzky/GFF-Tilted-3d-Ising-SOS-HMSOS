-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionKernelResolvent
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusKernel
public import TiltedIsing.Impl.RG.InfraredTorusDistance
public import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import Mathlib.Tactic

/-! # Weighted mass of twisted receiver coset sums

The torus receiver formulas use `uvKernelCosetSum`, while the spatial estimate is stated for
`infraredTwistedPeriodization`. These lemmas identify their moduli and transfer a weighted plane
kernel bound to the corresponding quotient row.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open TiltedIsing.Impl.RG
open scoped BigOperators Classical

local notation "Pt" => ℤ × ℤ
local notation "Γ" => AddSubgroup (ℤ × ℤ)

/-- Adding a subgroup element to a coset image adds it to the canonical lift. -/
theorem infraredTorusImageEquiv_coset_add (Λ : AddSubgroup Pt) (q : Pt ⧸ Λ) (γ : Λ) :
    infraredTorusImageEquiv Λ (q, γ) = infraredTorusImageEquiv Λ (q, 0) + γ.val :=
  infraredTorusImageEquiv_add Λ q γ

/-- A twisted coset sum is the image periodization times the character at the canonical lift. -/
theorem uvKernelCosetSum_twist_eq_char_mul_periodization
    (Λ : AddSubgroup Pt) (τ : AddChar Pt ℂ) (f : Pt → ℂ) (q : Pt ⧸ Λ) :
    uvKernelCosetSum Λ (uvKernelTwist τ f) q =
      τ (infraredTorusImageEquiv Λ (q, 0)) *
        infraredTwistedPeriodization Λ (τ.compAddMonoidHom Λ.subtype) f q := by
  let x := infraredTorusImageEquiv Λ (q, 0)
  have hq : (x : Pt ⧸ Λ) = q := infraredTorusImageEquiv_quotient Λ q 0
  have hleft :
      (∑' γ : Λ, τ (x + γ.val) * f (x + γ.val)) =
        infraredTwistedPeriodization Λ (fun _ => 1) (fun z => τ z * f z) q := by
    unfold infraredTwistedPeriodization
    apply tsum_congr
    intro γ
    rw [infraredTorusImageEquiv_coset_add Λ q γ]
    simp [x, AddChar.map_add_eq_mul]
  have hGauge := infraredTwistedPeriodization_gauge Λ τ f q
  calc
    uvKernelCosetSum Λ (uvKernelTwist τ f) q =
        uvKernelCosetSum Λ (uvKernelTwist τ f) (x : Pt ⧸ Λ) := by rw [hq]
    _ = ∑' γ : Λ, τ (x + γ.val) * f (x + γ.val) := by
      rw [uvKernelCosetSum_mk]
      rfl
    _ = τ x * infraredTwistedPeriodization Λ
        (τ.compAddMonoidHom Λ.subtype) f q := hleft.trans hGauge.symm

/-- The modulus of a twisted receiver coset sum is the modulus of the corresponding image
periodization. -/
theorem uvKernelCosetSum_twist_norm_eq_periodization
    (Λ : AddSubgroup Pt) (τ : AddChar Pt ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : Pt → ℂ) (q : Pt ⧸ Λ) :
    ‖uvKernelCosetSum Λ (uvKernelTwist τ f) q‖ =
      ‖infraredTwistedPeriodization Λ (τ.compAddMonoidHom Λ.subtype) f q‖ := by
  rw [uvKernelCosetSum_twist_eq_char_mul_periodization, norm_mul]
  have hunit : ‖τ (infraredTorusImageEquiv Λ (q, 0))‖ = 1 := hτ _
  rw [hunit, one_mul]

/-- The weighted quotient mass of a twisted receiver kernel is bounded by its planar weighted
mass, uniformly in the unit twist and the torus quotient. -/
theorem uvKernelCosetSum_twist_weightedMass_le
    (Λ : AddSubgroup Pt) [Fintype (Pt ⧸ Λ)] (τ : AddChar Pt ℂ)
    (hτ : ∀ x, ‖τ x‖ = 1) (f : Pt → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hf : Summable (fun x : Pt => firstIntegrationSpatialWeight a x * ‖f x‖)) :
    (∑ q : Pt ⧸ Λ, Real.exp (a * Real.sqrt (infraredTorusDistance Λ q)) *
      ‖uvKernelCosetSum Λ (uvKernelTwist τ f) q‖) ≤
      ∑' x : Pt, firstIntegrationSpatialWeight a x * ‖f x‖ := by
  have hperiod := infraredTwistedPeriodization_distance_weighted_l1_le Λ
    (τ.compAddMonoidHom Λ.subtype) (fun γ => by
      simpa only [AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply] using hτ γ.val)
    1 (2 * a) (by norm_num) (by positivity) f (by
      simpa only [firstIntegrationSpatialWeight, one_mul,
        show (2 * a) / 2 = a by ring] using hf)
  calc
    _ = ∑ q : Pt ⧸ Λ, Real.exp (a * Real.sqrt (infraredTorusDistance Λ q)) *
        ‖infraredTwistedPeriodization Λ (τ.compAddMonoidHom Λ.subtype) f q‖ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [uvKernelCosetSum_twist_norm_eq_periodization Λ τ hτ]
    _ ≤ _ := by
      simpa only [show (2 * a) / 2 = a by ring, one_mul,
        firstIntegrationSpatialWeight] using hperiod

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
