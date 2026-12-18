-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchExternal
import TiltedIsing.Impl.RG.InfraredTorusBasisDecay
import Mathlib.Tactic

/-! # Actual external-leg budgets in centred quotient coordinates -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers

/-- The image-sum modulus at a lift agrees with the centred quotient
periodization at that displacement. -/
private theorem imageNorm_eq_periodization
    (Γ : AddSubgroup HexCoord) (τ : AddChar HexCoord ℂ)
    (hτ : ∀ x, ‖τ x‖ = 1) (f : HexCoord → ℂ) (x : HexCoord) :
    ‖firstStepTwistedImageSum Γ (τ.compAddMonoidHom Γ.subtype) f x‖ =
      ‖infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype) f
        (x : HexCoord ⧸ Γ)‖ := by
  let q := (x : HexCoord ⧸ Γ)
  let z := infraredTorusImageEquiv Γ (q, 0)
  have hz : (z : HexCoord ⧸ Γ) = q := infraredTorusImageEquiv_quotient Γ q 0
  have h := infraredTorusImageCovariance_norm_eq_of_same_class Γ τ hτ f x z hz.symm
  have hx : firstStepTwistedImageSum Γ (τ.compAddMonoidHom Γ.subtype) f x =
      infraredTorusImageCovariance Γ τ f x := by
    rw [infraredTorusImageCovariance_eq_image_sum]
    rfl
  rw [hx, h]
  exact congrArg norm (infraredTorusImageCovariance_lift Γ τ f q)

/-- The actual ordinary external profile on the quotient has the same
absolute cost as the ordinary twisted periodization. -/
theorem torusFirstStep_actualExternalQuotient_norm_eq {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (j : Fin 2)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    ‖torusFirstStepActualExternalQuotientValue D y j q‖ =
      ‖infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) j) q‖ := by
  intro Γ τ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j
  have h := torusFirstStep_actualExternal_eq_localImageSum (T := T) D y j x
  change torusFirstStepOrientationCharacter y x * torusFirstStepActualExternalQuotientValue D y j
    (x : HexCoord ⧸ Γ) = firstStepTwistedImageSum Γ (τ.compAddMonoidHom Γ.subtype) f x at h
  have hx := congrArg norm h
  rw [norm_mul, torusFirstStepOrientationCharacter_norm, one_mul] at hx
  exact hx.trans (imageNorm_eq_periodization Γ τ
    (fun z => torusFirstStepOrientationCharacter_norm y (-z)) f x)

/-- The centred weighted row norm of a selected black external column
on the actual quotient equals the periodized chart cost. -/
theorem torusFirstTrees_actualExternalColumn_weightedNorm
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (j : Fin n) (s : ℝ) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ p, S.patch j = some p → ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) :
    let Γ := torusFirstStepModePeriodLattice T
    let R := torusFirstStepModeCoordinates
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let p := (firstBalanceBlackCentre S j : HexCoord ⧸ Γ)
    firstStepTorusWeightedNorm Γ s (fun q =>
      ∑ i, K i j * torusFirstStepActualExternalQuotientValue (T := T) D y 0
        (q - (p + (R (S.black i) : HexCoord ⧸ Γ)))) =
      firstStepTorusWeightedNorm Γ s (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstBalanceBlackKernel S D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j)) := by
  intro Γ R τ ST K p
  unfold firstStepTorusWeightedNorm
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  let π := QuotientAddGroup.mk' Γ
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (q - p)
  let z := R.symm w
  have hz : π (R z) = q - p := by
    rw [R.apply_symm_apply]
    exact hw
  have he (i : Fin n) : π (R (z - S.black i)) = q - (p + π (R (S.black i))) := by
    rw [map_sub, map_sub, hz]
    abel
  have hc : π (firstBalanceBlackCentre S j - R (-z)) = q := by
    rw [map_sub, map_neg, map_neg, hz]
    change p - -(q - p) = q
    abel
  have h := torusFirstTrees_actualExternalColumn_norm_eq T D a b P S hB hW y hy0 hy1 hy2 j z V hchart hmem
  let f := firstBalanceBlackKernel S D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j
  change ‖∑ i, K i j * torusFirstStepActualExternalQuotientValue D y 0 (π (R (z - S.black i)))‖ =
    ‖firstStepTwistedImageSum Γ (τ.compAddMonoidHom Γ.subtype) f (firstBalanceBlackCentre S j - R (-z))‖ at h
  simp_rw [he] at h
  exact h.trans (by
    rw [imageNorm_eq_periodization Γ τ (fun x => torusFirstStepOrientationCharacter_norm y (-x)) f]
    change ‖infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype) f
      (π (firstBalanceBlackCentre S j - R (-z)))‖ = _
    rw [hc])

end TiltedIsing.Impl.RG
