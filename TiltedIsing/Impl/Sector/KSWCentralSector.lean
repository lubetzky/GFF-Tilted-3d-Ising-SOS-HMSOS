-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.KSWReferenceEstimate
public import TiltedIsing.Impl.Sector.FreeCentralSectorTiltAsymptotic

import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceTheta
import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceNet
import TiltedIsing.Impl.Sector.FreeCentralSectorRootTuning
import TiltedIsing.Impl.Sector.FreeCentralSectorTiltLimit
import TiltedIsing.Impl.Sector.FreeCentralSectorAtom
import TiltedIsing.Impl.Sector.FreeCentralSectorPartitionAsymptotic

/-! # Free central-sector theorem from the fixed-model KSW estimate -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter Set TiltedIsing.Impl.RG
open scoped Classical Topology

noncomputable section

private theorem relative_dist (z w : Circle × Circle) : dist (z / w) 1 = dist z w := by
  have hc (x y : Circle) : dist (x / y) 1 = dist x y := by
    change dist ((x / y : Circle) : ℂ) (1 : ℂ) = dist (x : ℂ) (y : ℂ)
    rw [dist_eq_norm, dist_eq_norm, Circle.coe_div, ← div_self y.coe_ne_zero, ← sub_div,
      norm_div, Circle.norm_coe, div_one]
  rw [Prod.dist_eq, Prod.dist_eq]
  exact congrArg₂ max (hc z.1 w.1) (hc z.2 w.2)

private theorem log_normalizedGridProduct (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle)
    (h₁ : θ ≠ freeSectorMomentumCharacter T (freeFermiMomentum ρ))
    (h₂ : θ ≠ freeSectorMomentumCharacter T (-freeFermiMomentum ρ)) :
    0 < freeSectorNormalizedGridProduct T ρ θ ∧
      Real.log (freeSectorNormalizedGridProduct T ρ θ) =
        (∑ z ∈ freeSectorCharacterGrid T θ, freeSectorLogSymbol ρ z) -
          freeSectorVolume T * freeSectorPressure ρ := by
  let G := freeSectorCharacterGrid T θ
  let P := ∏ z ∈ G, freeSectorGridSymbol ρ z
  have hP : P ≠ 0 := fun h => (freeSectorGridProduct_eq_zero_iff T ρ θ).mp h |>.elim h₁ h₂
  have hp : 0 < ‖P‖ := norm_pos_iff.mpr hP
  refine ⟨mul_pos (Real.exp_pos _) hp, ?_⟩
  change Real.log (Real.exp (-(freeSectorVolume T * freeSectorPressure ρ)) * ‖P‖) = _
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp, show P = ∏ z ∈ G, _ from rfl,
    norm_prod, Real.log_prod]
  · simp only [freeSectorLogSymbol, G]
    ring
  · intro z hz
    exact norm_ne_zero_iff.mpr (fun h => hP (Finset.prod_eq_zero hz h))

private theorem abs_product_sub_le {a b c d M γ : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hbM : b ≤ M) (hcM : c ≤ M)
    (h₁ : |a - c| ≤ γ) (h₂ : |b - d| ≤ γ) :
    |a * b - c * d| ≤ 2 * M * γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]
  have hγ := (abs_nonneg _).trans h₁
  have hM := hb.trans hbM
  calc
    _ ≤ γ * M + M * γ :=
      add_le_add (mul_le_mul h₁ hbM hb hγ) (mul_le_mul hcM h₂ (abs_nonneg _) hM)
    _ = _ := by ring

private theorem abs_sub_le_of_log {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : e ≤ 1) (h : |Real.log a - Real.log b| ≤ e) :
    |a - b| ≤ b * (2 * e) := by
  have hprod : b * (Real.exp (Real.log a - Real.log b) - 1) = a - b := by
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    field_simp [hb.ne']
  rw [← hprod, abs_mul, abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le (h.trans he)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) hb.le

private theorem finiteDensityReferences (K : Set OpenDensitySimplex) (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset OpenDensitySimplex, (∀ σ ∈ F, σ ∈ K) ∧
      ∀ ρ ∈ K, ∃ σ ∈ F, ∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ := by
  obtain ⟨A, hA, hcover⟩ := freeSector_exists_referenceNet K hK hδ
  choose σ hσK hσ using hA
  let g := fun M : ↥A => σ M M.2
  let F := A.attach.image g
  refine ⟨F, ?_, ?_⟩
  · intro s hs
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hs
    exact hσK M M.2
  · intro ρ hρ
    obtain ⟨M, hM, hδM⟩ := hcover ρ hρ
    let x : ↥A := ⟨M, hM⟩
    refine ⟨g x, Finset.mem_image_of_mem g (Finset.mem_attach A x), fun i j => ?_⟩
    change |freeSectorNodeHessian ρ i j - freeSectorNodeHessian (σ M hM) i j| ≤ δ
    rw [hσ M hM]
    exact (hδM i j).le

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The sole external hypothesis is
the literal fixed-model KSW Theorem 1. Moving weights are compared
internally against a finite reference family selected before the size
threshold. The estimate is uniform at each positive character separation. -/
theorem freeSectorOffSingularThetaComparisonStatement_of_Theorem1Statement
    (hksw : Theorem1Statement) : FreeSectorOffSingularThetaComparisonStatement := by
  intro K hK H ε r hε hr
  obtain ⟨M, hM, hbound, hshape⟩ := freeSector_referenceTheta_uniform K hK H
  have hMp : 0 < M := zero_lt_one.trans_le hM
  let e := min 1 (ε / (8 * M ^ 2))
  let γ := ε / (4 * M)
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨δ₁, hδ₁, N₁, hlog⟩ := freeSector_referenceLogProducts_compare K hK H (e / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hclose⟩ := hshape γ hγ
  obtain ⟨F, hFK, hF⟩ := finiteDensityReferences K hK (lt_min hδ₁ hδ₂)
  obtain ⟨N₂, href⟩ := projectReferenceLogEstimate_of_Theorem1Statement hksw F H
    (e / 3) (r / 2) (by positivity) (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro T hN hT ρ hρ θ hrPlus hrMinus
  obtain ⟨σ, hσF, hσδ⟩ := hF ρ hρ
  have hσ := hFK σ hσF
  have h₁ i j := (hσδ i j).trans (min_le_left δ₁ δ₂)
  have h₂ i j := (hσδ i j).trans (min_le_right δ₁ δ₂)
  let ζ := freeSectorMomentumCharacter T (freeFermiMomentum ρ)
  let ξ := freeSectorMomentumCharacter T (-freeFermiMomentum ρ)
  let Fρ (φ : Circle × Circle) := freeSectorThetaCorrection φ (freeSectorConformalShape T ρ)
  let Fσ (φ : Circle × Circle) := freeSectorThetaCorrection φ (freeSectorConformalShape T σ)
  have hpositive (φ : Circle × Circle) (hr₁ : r / 2 ≤ dist φ ζ) (hr₂ : r / 2 ≤ dist φ ξ)
      (hp : 0 < Fσ (φ / ζ)) (hq : 0 < Fσ (φ / ξ)) :
      |freeSectorNormalizedGridProduct T ρ φ - freeSectorThetaProduct T ρ φ| ≤ ε := by
    have hφ₁ : φ ≠ ζ := by intro h; rw [h, dist_self] at hr₁; linarith only [hr, hr₁]
    have hφ₂ : φ ≠ ξ := by intro h; rw [h, dist_self] at hr₂; linarith only [hr, hr₂]
    let A := Fσ (φ / ζ) * Fσ (φ / ξ)
    let Z := freeSectorNormalizedGridProduct T ρ φ
    have hA : 0 < A := mul_pos hp hq
    have hAM : A ≤ M ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hbound T hT σ hσ _) (hbound T hT σ hσ _) hq.le hMp.le
    obtain ⟨hZ, hZlog⟩ := log_normalizedGridProduct T ρ φ hφ₁ hφ₂
    have hw := hlog T ((le_max_left ..).trans hN) hT ρ hρ σ hσ h₁ φ hφ₁ hφ₂
    have hv (χ : Circle × Circle) (hχ : r / 2 ≤ dist χ 1) :=
      href T ((le_max_right ..).trans hN) hT σ hσF χ hχ
    let g (χ : Circle × Circle) :=
      (∑ z ∈ freeSectorCharacterGrid T χ, freeSectorReferenceLogFactor (freeSectorNodeHessian σ) z) -
        freeSectorVolume T * freeSectorReferenceBulk σ
    have hw' : |Real.log Z - g (φ / ζ) - g (φ / ξ)| ≤ e / 3 := by
      change Real.log Z = _ at hZlog
      rw [hZlog]
      exact hw
    have hv₁ : |g (φ / ζ) - Real.log (Fσ (φ / ζ))| ≤ e / 3 :=
      hv _ (by rwa [relative_dist])
    have hv₂ : |g (φ / ξ) - Real.log (Fσ (φ / ξ))| ≤ e / 3 :=
      hv _ (by rwa [relative_dist])
    have hlogs : |Real.log Z - Real.log A| ≤ e := by
      rw [show Real.log A = Real.log (Fσ (φ / ζ)) + Real.log (Fσ (φ / ξ)) from
        Real.log_mul hp.ne' hq.ne']
      rw [show Real.log Z - (Real.log (Fσ (φ / ζ)) + Real.log (Fσ (φ / ξ))) =
        (Real.log Z - g (φ / ζ) - g (φ / ξ)) +
          (g (φ / ζ) - Real.log (Fσ (φ / ζ))) + (g (φ / ξ) - Real.log (Fσ (φ / ξ))) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
        ((add_le_add (add_le_add hw' hv₁) hv₂).trans_eq (by ring)))
    have hZA : |Z - A| ≤ ε / 2 := calc
      _ ≤ A * (2 * e) := abs_sub_le_of_log hZ hA (min_le_left ..) hlogs
      _ ≤ M ^ 2 * (2 * (ε / (8 * M ^ 2))) :=
        mul_le_mul hAM (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)) (by positivity)
          (sq_nonneg _)
      _ ≤ ε / 2 := by field_simp [hMp.ne']; linarith only [hε]
    have hAF : |A - freeSectorThetaProduct T ρ φ| ≤ ε / 2 := by
      change |Fσ (φ / ζ) * Fσ (φ / ξ) - Fρ (φ / ζ) * Fρ (φ / ξ)| ≤ _
      have hc (χ : Circle × Circle) : |Fσ χ - Fρ χ| ≤ γ := by
        rw [abs_sub_comm]
        exact hclose T hT ρ hρ σ hσ h₂ χ
      refine (abs_product_sub_le (norm_nonneg _) (norm_nonneg _)
        (hbound T hT σ hσ _) (hbound T hT ρ hρ _) (hc _) (hc _)).trans_eq ?_
      dsimp [γ]
      field_simp [hMp.ne']
      norm_num
    exact (abs_sub_le _ _ _).trans ((add_le_add hZA hAF).trans_eq (by ring))
  have hlimθ := ((freeSectorCharacterPath_continuous θ).continuousAt (x := (0 : ℝ))).tendsto
  have hlim (p : Circle × Circle) :
      Tendsto (fun t => dist (freeSectorCharacterPath θ t) p) (𝓝[≠] (0 : ℝ)) (𝓝 (dist θ p)) := by
    simpa only [freeSectorCharacterPath_zero] using
      (hlimθ.dist tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hrhalf : r / 2 < r := by linarith only [hr]
  have hsep₁ := (hlim ζ).eventually (Ioi_mem_nhds (hrhalf.trans_le hrPlus))
  have hsep₂ := (hlim ξ).eventually (Ioi_mem_nhds (hrhalf.trans_le hrMinus))
  have hpos₁ := freeSectorThetaCorrection_path_eventually_pos T σ (θ / ζ)
  have hpos₂ := freeSectorThetaCorrection_path_eventually_pos T σ (θ / ξ)
  have hle : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |freeSectorNormalizedGridProduct T ρ (freeSectorCharacterPath θ t) -
      freeSectorThetaProduct T ρ (freeSectorCharacterPath θ t)| ≤ ε := by
    filter_upwards [hsep₁, hsep₂, hpos₁, hpos₂] with t ht₁ ht₂ hp hq
    apply hpositive _ (mem_Ioi.mp ht₁).le (mem_Ioi.mp ht₂).le
    · rw [freeSectorCharacterPath_div]
      exact hp
    · rw [freeSectorCharacterPath_div]
      exact hq
  have ht : Continuous (fun t => freeSectorThetaProduct T ρ (freeSectorCharacterPath θ t)) := by
    simp_rw [freeSectorThetaProduct, freeSectorCharacterPath_div]
    exact (freeSectorThetaCorrection_path_continuous (θ / ζ) (freeSectorConformalShape_im_pos T ρ)).mul
      (freeSectorThetaCorrection_path_continuous (θ / ξ) (freeSectorConformalShape_im_pos T ρ))
  have hcont := ((freeSectorNormalizedGridProduct_path_continuous T ρ θ).sub ht).abs
  have hf := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  simpa only [Pi.sub_apply, freeSectorCharacterPath_zero] using le_of_tendsto hf hle

/-- The proof uses KSW Theorem 1 only for the fixed reference log
products in the separated-character comparison. -/
theorem freeSectorTiltedPartitionAsymptoticStatement_of_Theorem1Statement
    (hksw : Theorem1Statement) : FreeSectorTiltedPartitionAsymptoticStatement :=
  freeSectorTiltedPartitionAsymptoticStatement_of_offSingular
    (freeSectorOffSingularThetaComparisonStatement_of_Theorem1Statement hksw)

/-- The same product comparison gives the matched partition asymptotic. -/
theorem freeSectorPartitionAsymptoticStatement_of_Theorem1Statement
    (hksw : Theorem1Statement) : FreeSectorPartitionAsymptoticStatement :=
  freeSectorPartitionAsymptoticStatement_of_offSingular
    (freeSectorOffSingularThetaComparisonStatement_of_Theorem1Statement hksw)

/-- The tilted partition comparison discharges the bundled Laplace field. -/
theorem freeCentralSectorProofInputs_of_Theorem1Statement
    (hksw : Theorem1Statement) : FreeCentralSectorProofInputs :=
  ⟨freeSectorLaplaceStatement_of_tiltedPartition
    (freeSectorTiltedPartitionAsymptoticStatement_of_Theorem1Statement hksw)⟩

/-- Statement — Lemma 5.41 [`lem:free-central-sector`]. The target keeps its compact-set,
shape, size, and attainable-count quantifier order. The proof takes the
exact transcribed KSW Theorem 1 as its sole external input. -/
theorem freeCentralSectorMassStatement_of_Theorem1Statement
    (hksw : Theorem1Statement) : FreeCentralSectorMassStatement :=
  freeCentralSectorMassStatement_of_inputs (freeCentralSectorProofInputs_of_Theorem1Statement hksw)

end

end TiltedIsing.KSWDraft

end
