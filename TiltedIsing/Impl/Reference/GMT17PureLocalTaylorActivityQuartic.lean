-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries

/-! # The prescribed quartic in the physical diameter norm -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem diameterWeight_le_steiner (L : ℝ) (N k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (S : Finset (Fin (2 * taylorJetDim N))) (hS : S.Nonempty) :
    taylorJetDiameterWeight L N k κ S ≤
      ENNReal.ofReal (referenceUV_steinerWeight κ (S.image (taylorJetPosition L N k))) := by
  classical
  let X := S.image (taylorJetPosition L N k)
  let r := referenceUV_steinerLength X
  obtain ⟨x, hx⟩ := hS.image (taylorJetPosition L N k)
  have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans (referenceUV_sqrt_dist_le_steinerLength hx hx)
  have hdiam : Metric.diam (↑X : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))) ≤ r^2 := by
    apply Metric.diam_le_of_forall_dist_le (sq_nonneg r)
    intro a ha b hb
    have h := referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb)
    simpa only [Real.sq_sqrt dist_nonneg] using
      (pow_le_pow_left₀ (Real.sqrt_nonneg (dist a b)) h 2)
  have hroot : Real.sqrt (Metric.diam (↑X : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))) ≤ r := by
    simpa only [Real.sqrt_sq hr] using Real.sqrt_le_sqrt hdiam
  unfold taylorJetDiameterWeight referenceUV_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (κ * Real.sqrt (Metric.diam (↑X : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) ≤
    (1 + Metric.diam (↑X : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))^2 * Real.exp (2*κ*r)
  calc
    _ ≤ Real.exp (2 * κ * r) := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left hroot hκ).trans (by nlinarith [mul_nonneg hκ hr]))
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg))

private theorem rootedTreeExpWeight_zero' {α : Type*} (S : Finset α) :
    rootedTreeExpWeight 0 S = 1 := by simp [rootedTreeExpWeight]

/-- The prescribed quartic contributes at most its on-site valence
weight per physical grid cell at every scale. -/
theorem taylorJetDiameterPhysicalActivity_quartic_le (L : ℝ) (N k : ℕ)
    (t : ℝ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (g : Fin (2 * taylorJetDim N)) :
    let Y := ((t : ℂ) * ((L : ℂ) / N)^2) • taylorJetQuartic N
    taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤
      ENNReal.ofReal (|t| * ρ^4 * (L/N)^2) := by
  let Y := ((t : ℂ) * ((L : ℂ) / N)^2) • taylorJetQuartic N
  let W := siteScaleBy (taylorJetGeneratorScale N k) Y
  have hbound : TaylorJetWeightedRootedBound L N k ρ (taylorJetDiameterWeight L N k κ)
      W (|t| * ρ^4) := by
    intro g'
    let I := {S : Finset (Fin (2 * taylorJetDim N)) // g' ∈ S}
    let a (S : I) := ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * ρ^S.1.card)
    change (∑' S : I, a S * taylorJetDiameterWeight L N k κ S.1) ≤ _
    calc
      _ ≤ ∑' S : I, a S *
          ENNReal.ofReal (referenceUV_steinerWeight κ (S.1.image (taylorJetPosition L N k))) :=
        ENNReal.tsum_le_tsum fun S => mul_le_mul' le_rfl
          (diameterWeight_le_steiner L N k hκ S.1 ⟨g', S.2⟩)
      _ ≤ _ := by
        have hh := taylorJetQuartic_normalized_rooted_le L N k t (κ := κ) hρ 0 g'
        simp only [rootedTreeExpWeight_zero', mul_one] at hh
        unfold taylorJetPosition
        simpa only [a, I, W, Y, mul_right_comm |t| (((L / N) / 2^k)^2) (ρ^4)] using hh
  exact (taylorJetWeightedRootedBound_iff_diameterActivity L N k κ ρ Y _).mp hbound g

/-- Every nonzero coordinate of the prescribed endpoint has degree four. -/
theorem taylorJetQuartic_card_of_repr_ne_zero (N : ℕ)
    (S : Finset (Fin (2 * taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) S ≠ 0) :
    S.card = 4 := by
  classical
  rw [taylorJetQuartic, map_sum, Finsupp.finsetSum_apply] at hS
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  let w := List.ofFn (fun i : Fin 4 => (⟨legPlus i, ((j, legChir i), 0)⟩ : TaylorTrimLeg N))
  have hj' : (monomialBasis (taylorJetDim N)).repr (w.map TaylorTrimLeg.field).prod S ≠ 0 := by
    simpa only [w, List.map_ofFn, Function.comp_def, TaylorTrimLeg.field] using hj
  obtain ⟨hinj, hin⟩ := coord_taylorWord_ne_zero_support w S hj'
  rw [← hin, Finset.card_image_of_injective _ hinj]
  simp [w]

end TiltedIsing.Impl.Reference.GMT20Parameters
