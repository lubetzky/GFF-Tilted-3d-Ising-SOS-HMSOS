-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSelfContractionScale
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatial
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exterior support of the contracted linear term

The top exterior degree is the uncontracted carry. Every other
surviving term loses at least two fields, since the covariance
pairs the contracted occurrences. -/

public section

open scoped Topology InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann Filter

variable {d : ℕ}

private theorem siteLogCoefficient_one_eq_external (C : Matrix (Fin d) (Fin d) ℂ)
    (Y : Algebra d) :
    siteLogCoefficient C Y 1 = externalCovarianceFunctional C (diagSub d Y) := by
  simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]

private theorem siteLogCoefficient_one_zero_covariance (Y : Algebra d) :
    siteLogCoefficient 0 Y 1 = Y := by
  let B : Fin d → Fin d → ℂ := fun i j => if i = j then 1 else 0
  have hB : firstStepGaussianLinearGeneratorMap B B = LinearMap.id := by
    simpa only [B, one_smul] using firstStepGaussianLinearGeneratorMap_diag (d := d) 1
  have h := siteLogCoefficient_one_map_eq_of_zero_covariance (0 : Matrix (Fin d) (Fin d) ℂ)
    B B Y (by ext i j; simp)
  rw [hB, ExteriorAlgebra.map_id, AlgHom.id_apply] at h
  exact h

/-- Integrating a vertex keeps its top-degree coefficients unchanged. -/
theorem siteLogCoefficient_one_coord_eq_of_card_eq (C : Matrix (Fin d) (Fin d) ℂ)
    (S V : Finset (Fin (2*d))) (hcard : V.card = S.card) :
    (monomialBasis d).coord V (siteLogCoefficient C (monomialBasis d S) 1) =
      (monomialBasis d).coord V (monomialBasis d S) := by
  let f (a : ℝ) := (monomialBasis d).coord V
    (siteLogCoefficient ((a : ℂ)^2 • C) (monomialBasis d S) 1)
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  let : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hf : Continuous f := by
    simp only [f, siteLogCoefficient_one_eq_external]
    apply (coordContinuous_externalCovarianceFunctional _ V).comp
    fun_prop
  have hσ : f =ᶠ[l] (fun _ => (monomialBasis d).coord V
      (siteLogCoefficient C (monomialBasis d S) 1)) := by
    filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ l)] with a ha
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
    have h := siteLogCoefficient_one_covarianceScale_coord C (a : ℂ) S V
    rw [hcard] at h
    exact mul_left_cancel₀ (pow_ne_zero _ ha') h
  have hlim := tendsto_nhds_unique (hf.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)))
    (tendsto_const_nhds.congr' hσ.symm)
  simpa [f, siteLogCoefficient_one_zero_covariance] using hlim.symm

private theorem siteLogCoefficient_one_coord_even (C : Matrix (Fin d) (Fin d) ℂ)
    (S V : Finset (Fin (2*d))) (hS : Even S.card)
    (hV : (monomialBasis d).coord V (siteLogCoefficient C (monomialBasis d S) 1) ≠ 0) :
    Even V.card := by
  have h := siteLogCoefficient_one_covarianceScale_coord C (-1) S V
  rw [show (-1 : ℂ)^2 = 1 by norm_num, one_smul, hS.neg_one_pow, one_mul] at h
  have he : (-1 : ℂ)^V.card = 1 := mul_right_cancel₀ hV (h.trans (one_mul _).symm)
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp he

/-- A nonzero coefficient of the one-vertex term after subtracting
the carry is supported on a strict, even-valence subword. -/
theorem siteLogCoefficient_one_sub_coord_support (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ)
    {γ : ℝ} (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (S V : Finset (Fin (2*d))) (hS : Even S.card)
    (hV : (monomialBasis d).coord V
      (siteLogCoefficient C (monomialBasis d S) 1 - monomialBasis d S) ≠ 0) :
    V ⊆ S ∧ V.card + 2 ≤ S.card := by
  classical
  have hcard : V.card ≠ S.card := by
    intro h
    apply hV
    rw [map_sub, siteLogCoefficient_one_coord_eq_of_card_eq C S V h, sub_self]
  have hrepr : (monomialBasis d).coord V (monomialBasis d S) = 0 := by
    have hne : V ≠ S := fun h => hcard (congrArg Finset.card h)
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
  rw [map_sub, hrepr, sub_zero] at hV
  have heven := siteLogCoefficient_one_coord_even C S V hS hV
  have hsub := coord_cumulant_subset_of_ne_zero C u v hgram hu hv
    (fun _ : Fin 1 => S) (fun _ => hS) (V := V) (by
      simpa only [siteLogCoefficient, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] using hV)
  have hsub' : V ⊆ S := hsub.trans (by simp)
  have hle := Finset.card_le_card hsub'
  exact ⟨hsub', by obtain ⟨m, hm⟩ := hS; obtain ⟨n, hn⟩ := heven; omega⟩

end TiltedIsing.Impl.Reference.SiteCluster
