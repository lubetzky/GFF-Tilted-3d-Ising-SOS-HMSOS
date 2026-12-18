-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantNearZero
public import TiltedIsing.Impl.Transfer.DeletedDeterminantNearestModes
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # The measurable partition into centered reciprocal cells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Set
open scoped Classical Function

local notation "Grid" => rgMomentumGrid

/-- The half-open centered cell at a grid point, on the Fourier torus. -/
@[expose] noncomputable def rgCenteredFourierCell
    (B : RGPeriodBasis) (k : FourierTorus) : Set FourierTorus :=
  (fun e => k + rgCenteredCellDisplacement B e) '' rgCenteredCellCoordinates

private theorem rgCenteredFourierCell_measurable (B : RGPeriodBasis) (θ : ℝ × ℝ)
    (k : FourierTorus) (hk : k ∈ Grid B θ) :
    MeasurableSet (rgCenteredFourierCell B k) := by
  let C := rgCenteredReciprocalLinear B
  have hcont : Continuous fun e => k + rgCenteredCellDisplacement B e := by
    have hproj (e : ℝ × ℝ) :
        ((↑(C e).1 : AddCircle (2*Real.pi)), (↑(C e).2 : AddCircle (2*Real.pi))) =
          rgCenteredCellDisplacement B e := rgCenteredReciprocalLinear_coe B e
    simp_rw [← hproj]
    have hC : Continuous C := LinearMap.continuous_of_finiteDimensional C
    exact continuous_const.add (((AddCircle.continuous_mk' _).comp hC.fst).prodMk
      ((AddCircle.continuous_mk' _).comp hC.snd))
  have hinj : InjOn (fun e => k + rgCenteredCellDisplacement B e) rgCenteredCellCoordinates := by
    intro e he f hf heq
    obtain ⟨z, _, hz⟩ := existsUnique_rgMomentumGrid_centeredCell B θ
      (k + rgCenteredCellDisplacement B e)
    have h₁ := hz (k,e) ⟨hk,he,rfl⟩
    have h₂ := hz (k,f) ⟨hk,hf,heq⟩
    exact congrArg Prod.snd (h₁.trans h₂.symm)
  exact (measurableSet_Ico.prod measurableSet_Ico).image_of_continuousOn_injOn hcont.continuousOn hinj

/-- Statement for the cell decomposition in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The Fourier-torus integral of an integrable function is the sum
of its integrals on the centered reciprocal cells, with each grid point
used once. The cells are the same half-open cells as in the unique
center-and-displacement decomposition. -/
theorem rgIntegral_eq_sum_centeredFourierCells
    (B : RGPeriodBasis) (θ : ℝ × ℝ) (f : FourierTorus → ℝ) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    Integrable f →
      (∫ k : FourierTorus, f k) =
        ∑ k ∈ Grid B θ, ∫ q in rgCenteredFourierCell B k, f q := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro hf
  have hcover : (⋃ k ∈ Grid B θ, rgCenteredFourierCell B k) = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨⟨k,e⟩,⟨hk,he,hp⟩,_⟩ := existsUnique_rgMomentumGrid_centeredCell B θ p
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, e, he, hp.symm⟩⟩
  have hdisj : Set.Pairwise (↑(Grid B θ)) (Disjoint on rgCenteredFourierCell B) := by
    intro k hk l hl hne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨e,he,hpe⟩ := hp
    obtain ⟨g,hg,hpg⟩ := hq
    obtain ⟨z,_,hz⟩ := existsUnique_rgMomentumGrid_centeredCell B θ p
    have h₁ := hz (k,e) ⟨hk,he,hpe.symm⟩
    have h₂ := hz (l,g) ⟨hl,hg,hpg.symm⟩
    exact hne (congrArg Prod.fst (h₁.trans h₂.symm))
  rw [← setIntegral_univ, ← hcover]
  exact integral_biUnion_finset _ (rgCenteredFourierCell_measurable B θ) hdisj
    (fun _ _ => hf.integrableOn)

/-- The near-center part of the centered-cell quadrature
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). At each unselected near center the log singularity
contributes `-log N` with bounded error. Deleting the two distinct
selected centers gives exactly the coefficient `U.card - 2`. The
local logarithmic comparison is the first sentence of the proof. -/
theorem rgNearCenters_logSum_of_localComparison
    (T : RGTorusShape) (H R A : ℝ) (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hR : 2 * Real.pi * H ≤ R) (θ : ℝ × ℝ)
    (D : FourierTorus → ℂ) (p₁ p₂ k₁ k₂ : FourierTorus)
    (hk₁ : IsNearestRgMomentum T.basis θ p₁ k₁)
    (hk₂ : IsNearestRgMomentum T.basis θ p₂ k₂) (hne : k₁ ≠ k₂)
    (hlocal : ∀ k ∈ Grid T.basis θ, ∀ p, p = p₁ ∨ p = p₂ →
      k ≠ k₁ → k ≠ k₂ → dist k p ≤ R / (T.scale : ℝ) →
      |Real.log ‖D k‖ - Real.log (dist k p)| ≤ A) :
    let U := (Grid T.basis θ).filter
      (fun k => dist k p₁ ≤ R / (T.scale : ℝ) ∨ dist k p₂ ≤ R / (T.scale : ℝ))
    |(∑ k ∈ U \ {k₁,k₂}, Real.log ‖D k‖) +
        ((U.card : ℝ) - 2) * Real.log (T.scale : ℝ)| ≤
      ((U.card : ℝ) - 2) * (A + max |Real.log (Real.pi / (2*H))| |Real.log R|) := by
  dsimp only
  let N : ℝ := T.scale
  let U := (Grid T.basis θ).filter (fun k => dist k p₁ ≤ R/N ∨ dist k p₂ ≤ R/N)
  let U' := U \ {k₁,k₂}
  let c := Real.pi/(2*H)
  let M := max |Real.log c| |Real.log R|
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hRpos : 0 < R := (by positivity : 0 < 2 * Real.pi * H).trans_le hR
  have hclose (p k : FourierTorus) (hk : IsNearestRgMomentum T.basis θ p k) :
      dist k p ≤ R/N := by
    obtain ⟨j,hj,hjp⟩ := exists_rgMomentumGrid_dist_le T hshape θ p
    refine (hk.2 j hj).trans (hjp.trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hR hN.le
  have hsub : {k₁,k₂} ⊆ U := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hk₁.1,Or.inl (hclose _ _ hk₁)⟩
    · exact Finset.mem_filter.mpr ⟨hk₂.1,Or.inr (hclose _ _ hk₂)⟩
  have hcards := Finset.card_sdiff_add_card_eq_card hsub
  have hpair : ({k₁,k₂} : Finset FourierTorus).card = 2 := by simp [hne]
  rw [hpair] at hcards
  have hcard : (U'.card : ℝ) = (U.card : ℝ) - 2 := by
    have h : (U'.card : ℝ) + 2 = (U.card : ℝ) := by exact_mod_cast hcards
    linarith
  have hpoint (k : FourierTorus) (hk : k ∈ U') :
      |Real.log ‖D k‖ + Real.log N| ≤ A + M := by
    obtain ⟨hU,hdel⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hgrid,hclosek⟩ := Finset.mem_filter.mp hU
    have h₁ : k ≠ k₁ := fun h => hdel (by simp [h])
    have h₂ : k ≠ k₂ := fun h => hdel (by simp [h])
    have hcompare (p : FourierTorus) (hp : p = p₁ ∨ p = p₂)
        (hlower : c/N ≤ dist k p) (hupper : dist k p ≤ R/N) :
        |Real.log ‖D k‖ + Real.log N| ≤ A+M := by
      have hdist : 0 < dist k p := (div_pos hc hN).trans_le hlower
      have hlogLo := Real.log_le_log hc ((div_le_iff₀ hN).mp hlower)
      have hlogHi := Real.log_le_log (mul_pos hdist hN) ((le_div_iff₀ hN).mp hupper)
      have habs : |Real.log (dist k p * N)| ≤ M :=
        abs_le.mpr ⟨by linarith [(le_max_left |Real.log c| |Real.log R|), neg_abs_le (Real.log c)],
          hlogHi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      calc
        _ = |(Real.log ‖D k‖ - Real.log (dist k p)) + Real.log (dist k p * N)| := by
          rw [Real.log_mul hdist.ne' hN.ne']
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hlocal k hgrid p hp h₁ h₂ hupper) habs)
    rcases hclosek with h | h
    · refine hcompare p₁ (Or.inl rfl) ?_ h
      rw [div_div]
      simpa only [mul_assoc] using dist_ge_of_ne_nearestRgMomentum T hH hshape θ hk₁ hgrid h₁.symm
    · refine hcompare p₂ (Or.inr rfl) ?_ h
      rw [div_div]
      simpa only [mul_assoc] using dist_ge_of_ne_nearestRgMomentum T hH hshape θ hk₂ hgrid h₂.symm
  change |(∑ k ∈ U', Real.log ‖D k‖) + ((U.card : ℝ)-2)*Real.log N| ≤
    ((U.card : ℝ)-2)*(A+M)
  have hsumEq : (∑ k ∈ U', (Real.log ‖D k‖ + Real.log N)) =
      (∑ k ∈ U', Real.log ‖D k‖) + (U'.card : ℝ) * Real.log N := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← hcard, ← hsumEq]
  have hsum := (norm_sum_le U' (fun k => Real.log ‖D k‖ + Real.log N)).trans
    (Finset.sum_le_sum fun k hk => by simpa only [Real.norm_eq_abs] using hpoint k hk)
  simpa only [Real.norm_eq_abs, Finset.sum_const, nsmul_eq_mul] using hsum

end TiltedIsing.Impl.Transfer
