-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPlanarSummand
import Mathlib.Tactic

/-! # Lifting the signed native UV outgoing lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- Moving an outgoing UV image into its lifted endpoint preserves the
signed coefficient in shell units. The lift follows the outgoing
orientation for each colour, with opposite shifts in the two cases. -/
theorem physicalT3_outerSiteLine_eq_zeroImage_shift
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    (colour : Fin 2) (x z : HexCoord) (γ : torusFirstStepModePeriodLattice T) :
    let u := ((torusFirstStep_periodModeEquiv T).symm γ).val
    let z' := if colour = 0 then z + u else z - u
    physicalT3OuterSiteLine cut y r colour x z γ = physicalT3OuterSiteLine (T := T) cut y r colour x z' 0 := by
  intro u z'
  let R := torusFirstStepModeCoordinates
  let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
  have hγ : R u = γ.val :=
    congrArg Subtype.val ((torusFirstStep_periodModeEquiv T).apply_symm_apply γ)
  unfold physicalT3OuterSiteLine
  congr 1
  by_cases hc : colour = 0
  · simp only [physicalTorusOuterOutgoingImage, hc, ite_true, decide_true, z', AddSubgroup.coe_zero]
    rw [torusFirstStep_pairImage_shift y f z x (z+u) x u 0 γ.val rfl (add_zero x).symm
      (by simpa only [sub_zero] using hγ.symm)]
  · simp only [physicalTorusOuterOutgoingImage, hc, ite_false, decide_false, Bool.false_eq_true,
      z', AddSubgroup.coe_zero]
    rw [torusFirstStep_pairImage_shift y f x z x (z-u) 0 (-u) γ.val
      (add_zero x).symm (sub_eq_add_neg z u)
      (by simpa only [zero_sub, neg_neg] using hγ.symm)]

/-- Expanding the two outgoing flavours in each site field preserves
the ordered wedge. The post-map acts on each labelled slot separately. -/
theorem physicalT3_outerProjectedWord_eq_flavourSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {n d : ℕ}
    (M : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace n)
    (colour : Fin d → Fin 2) (x : Fin d → HexCoord ⧸ rgPeriodLattice T.basis) :
    let W := ExteriorAlgebra.ιMulti ℂ d (M := GeneratorSpace n)
    W (fun i => M (physicalT3OuterProjectedSite G O (colour i) (x i))) =
      ∑ ω : Fin d → Fin 2, W (fun i => M (G.projection O 0 (physicalT3SiteGenerator G
        (movingNativeChart O)
        ((if colour i = 0 then jetWhiteLabel (ω i) else jetBlackLabel (ω i), JetMultiIndex.zero),
          torusFirstStepModeQuotientEquiv T (x i))))) := by
  intro W
  simp only [physicalT3OuterProjectedSite, map_sum]
  exact W.toMultilinearMap.map_sum _

/-- On the resolved flavour carrier the fixed-history envelope pays a
factor of two per emitted slot. There is no additional position sum. -/
theorem physicalT3_outerAllocatedSiteFlavourMass_of_profile (profile : FirstParametersProfile) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (cut : TorusFirstStepCutoff), cut.profile = profile →
      ∀ a : ℝ, a ≤ c * Real.sqrt (2 * cut.cutoff.d.val) / 2 →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (r : ℝ), r ≠ 0 →
      ∀ {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
        (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord),
        (∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q) → ∀ b : ℂ,
      let d := physicalT3OuterEmittedDegree h
      let Y := Fin d → (HexCoord ⧸ rgPeriodLattice T.basis) × torusFirstStepModePeriodLattice T
      let row (u : (Fin d → Fin 2) × Y) :=
        ‖physicalT3OuterAllocatedSiteAmplitude cut y r h o b u.2‖ * physicalT3OuterAllocatedSiteWeight a h o u.2
      Summable row ∧ (∑' u, row u) ≤ ‖b‖ * C ^ d := by
  obtain ⟨C, c, hC, hc, hmass⟩ := physicalT3_outerAllocatedSiteAmplitude_mass_of_profile profile
  refine ⟨2*C, c, by positivity, hc, ?_⟩
  intro cut hprofile a ha T y r hr J k n h o ho b d Y row
  obtain ⟨hs, hb⟩ := hmass cut hprofile a ha T y r hr h o ho b
  have hnon (u : (Fin d → Fin 2) × Y) : 0 ≤ row u := by
    apply mul_nonneg (norm_nonneg _)
    exact Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  have hsum : Summable row :=
    (summable_prod_of_nonneg hnon).mpr ⟨fun _ => hs, Summable.of_finite⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, tsum_fintype]
  calc
    _ ≤ ∑ _ω : Fin d → Fin 2, ‖b‖ * C ^ d := Finset.sum_le_sum (fun _ _ => hb)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring

end TiltedIsing.Impl.RG.Packet3
