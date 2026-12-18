-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSignedTuple
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.TorusFirstTreesActualKernelTails
import TiltedIsing.Impl.RG.TorusFirstTreesMarkedSummation
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Marked mass for the actual mixed ultraviolet increment -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal FirstSourceGaussianBanach

/-- The signed physical moving cumulant of one ordered sourced tuple
(Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastModeSampledSourceTuple
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) : Algebra d :=
  gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
    (fun v => torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) out
      (torusFirstTreesInputPattern (p v)) (base (p v) * torusFirstTreesInputSourceFactor A (p v)))

/-- The difference from zero source requires a connected input hit on the
source footprint. Its coefficient mass is paid by the absolute saturated
tuple and the indicated source visits (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeSampled_sourceTuple_increment_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c radius : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ radius) (hρ : 0 ≤ radius)
    (hsupp : ∀ e ∉ F, A e = 0) :
    let X := lastModeSampledSourceTuple S cut c out p base
    let leg (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
      if x ∈ rgTorusEdgeFamilySupport F then 1 else 0
    (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
      ‖(monomialBasis d).coord U (X A - X 0)‖) ≤
      (2 * ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U (X (fun _ => (radius : ℂ)))‖) *
        ∑ j, ∑ x ∈ torusFirstTreesInputSupport (p j), leg x := by
  intro X leg
  by_cases h : ∀ j, Disjoint (torusFirstTreesInputSourceEdges (p j)) F
  · have hz (U : Finset (Fin (2 * d))) : (monomialBasis d).coord U (X A - X 0) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (lastModeSampled_sourceCumulant_eq_zeroSource_of_disjoint
        S cut c out p base A U hsupp h)
    simp only [hz, norm_zero, ENNReal.ofReal_zero, Finset.sum_const_zero]
    exact bot_le
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨edge, hp, hF⟩ : ∃ edge, edge ∈ torusFirstTreesInputSourceEdges (p j) ∧ edge ∈ F := by
      by_contra! h
      exact hj (Finset.disjoint_left.mpr h)
    let x := edge.1.val
    have he : x ∈ rgTorusEdgeOrbitSupport edge := by simp [x, rgTorusEdgeOrbitSupport]
    have hx : x ∈ torusFirstTreesInputSupport (p j) := by
      cases hP : p j with
      | inl P =>
        rw [torusFirstTreesInputSupport]
        exact Finset.mem_biUnion.mpr ⟨edge, by simpa only [hP, torusFirstTreesInputSourceEdges] using hp, he⟩
      | inr e =>
        have hEdge : edge = e.val := by simpa only [hP, torusFirstTreesInputSourceEdges,
          Finset.mem_singleton] using hp
        simpa only [hP, torusFirstTreesInputSupport, ← hEdge] using he
    have hleg : leg x = 1 := ite_eq_left (Finset.mem_biUnion.mpr ⟨edge, hF, he⟩)
    have hone : 1 ≤ ∑ j, ∑ x ∈ torusFirstTreesInputSupport (p j), leg x := by
      rw [← hleg]
      exact (Finset.single_le_sum (fun _ _ => bot_le) hx).trans
        (Finset.single_le_sum (f := fun i => ∑ z ∈ torusFirstTreesInputSupport (p i), leg z)
          (fun _ _ => bot_le) (Finset.mem_univ j))
    have hweight : (2 * ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U (X (fun _ => (radius : ℂ)))‖) ≤
          (2 * ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
            ‖(monomialBasis d).coord U (X (fun _ => (radius : ℂ)))‖) *
            ∑ j, ∑ x ∈ torusFirstTreesInputSupport (p j), leg x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (by positivity :
        0 ≤ 2 * ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
          ‖(monomialBasis d).coord U (X (fun _ => (radius : ℂ)))‖)
    refine le_trans ?_ hweight
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro U _
    let z := ‖(monomialBasis d).coord U (X (fun _ => (radius : ℂ)))‖
    have hsat (a : RGTorusEdgeOrbit T → ℂ) (ha : ∀ e, ‖a e‖ ≤ radius) :
        ‖(monomialBasis d).coord U (X a)‖ ≤ z := by
      dsimp only [z, X, lastModeSampledSourceTuple]
      rw [lastModeSampled_sourceCumulant_factor S cut c out p base a U,
        lastModeSampled_sourceCumulant_factor S cut c out p base (fun _ => (radius : ℂ)) U]
      simp only [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ =>
          sourceFactor_norm_le_saturated a radius hρ ha (p v))) (norm_nonneg _)
    have hb : ‖(monomialBasis d).coord U (X A - X 0)‖ ≤ 2 * z := by
      rw [map_sub]
      exact ((norm_sub_le _ _).trans
        (add_le_add (hsat A hA) (hsat 0 (by simpa using hρ)))).trans_eq (two_mul z).symm
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    simpa only [z, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), htwo] using
      ENNReal.ofReal_le_ofReal hb

set_option backward.isDefEq.respectTransparency false in
/-- A uniform saturated connected-tuple estimate supplies a source-local
mixed series bound. The zero-source volume term cancels tuplewise, even
for scalar coordinates, before summing. The remaining constant uses
the size of the fixed source footprint (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeSampled_sourceLog_increment_mass_le_of_saturatedBound
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c radius : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e, ‖A e‖ ≤ radius) (hρ : 0 ≤ radius) (hsupp : ∀ e ∉ F, A e = 0)
    (activity : TorusFirstTreesInput T F → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x) (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    let X a := lastModeSampledSourceSpatialInput D β ξ hT cut y c out F a
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log a := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (X a))
    let base (p : TorusFirstTreesInput T F) := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    (∀ x, firstTreePatternSeries support activity k x ≤ B) →
    (∀ r (p : Fin (r + 1) → TorusFirstTreesInput T F),
      (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U (lastModeSampledSourceTuple S cut c out p base
          (fun _ => (radius : ℂ)))‖) ≤ firstTreePatternTupleWeight support activity k p) →
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log A j)‖)) →
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log 0 j)‖)) →
    ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal ‖(monomialBasis d).coord U
      ((∑' j, log A j) - (∑' j, log 0 j))‖ ≤ 2 * B * (rgTorusEdgeFamilySupport F).card := by
  intro X C log base support hroot htuple hlogA hlog0
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T F)
  let P (i : I) := lastModeSampledSourceTuple S cut c out i.2 base A -
    lastModeSampledSourceTuple S cut c out i.2 base 0
  let leg₀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
    if x ∈ rgTorusEdgeFamilySupport F then 1 else 0
  let leg x := 2 * leg₀ x
  let mass (i : I) := ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal ‖(monomialBasis d).coord U (P i)‖
  have htuple' (r : ℕ) (p : Fin (r + 1) → TorusFirstTreesInput T F) :
      mass ⟨r, p⟩ ≤ firstTreePatternTupleWeight support activity k p *
        ∑ i, ∑ x ∈ support (p i), leg x := by
    have h := lastModeSampled_sourceTuple_increment_le S cut c radius out p base A hA hρ hsupp
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htuple r p) (show (0 : ℝ≥0∞) ≤ 2 from bot_le))
      (show (0 : ℝ≥0∞) ≤ ∑ j, ∑ x ∈ support (p j), leg₀ x from bot_le)
    refine h.trans (h'.trans_eq ?_)
    dsimp only [leg]
    simp only [← Finset.mul_sum]
    ac_rfl
  have hleg : (∑' x, leg x) ≤ 2 * (rgTorusEdgeFamilySupport F).card := by
    rw [tsum_eq_sum (s := rgTorusEdgeFamilySupport F) (by intro x hx; simp [leg, leg₀, hx])]
    simp [leg, leg₀, nsmul_eq_mul, mul_comm]
  obtain ⟨hmass, _⟩ := torusFirstTrees_absoluteMarkedMassSeries_le_of_tupleBound
    activity k hk leg B _ hB (ENNReal.mul_ne_top (by norm_num) (by simp)) hleg hroot mass htuple'
  let term (U : Finset (Fin (2 * d))) (i : I) :=
    (monomialBasis d).coord U (P i) / ((i.1 + 1).factorial : ℂ)
  have hterm (i : I) :
      ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal ‖term U i‖ =
        mass i / ((i.1 + 1).factorial : ℝ≥0∞) := by
    dsimp only [term, mass]
    simp_rw [norm_div, Complex.norm_natCast,
      ENNReal.ofReal_div_of_pos (show (0 : ℝ) < (i.1 + 1).factorial by positivity),
      ENNReal.ofReal_natCast]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have htotal : (∑' i, ∑ U, ENNReal.ofReal ‖term U i‖) ≤ 2 * B * (rgTorusEdgeFamilySupport F).card := by
    simp_rw [hterm]
    convert hmass using 1
    ac_rfl
  have hsum (U : Finset (Fin (2 * d))) : Summable (fun i => ‖term U i‖) :=
    (torusFirstStep_summable_of_ofReal_le (fun _ => norm_nonneg _) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) hB) (by simp))
      ((ENNReal.tsum_le_tsum fun _ => Finset.single_le_sum (fun _ _ => bot_le)
        (Finset.mem_univ U)).trans htotal)).1
  have horder (U : Finset (Fin (2 * d))) (r : ℕ) :
      (monomialBasis d).coord U (log A (r + 1) - log 0 (r + 1)) =
        ∑ p : Fin (r + 1) → TorusFirstTreesInput T F, term U ⟨r, p⟩ := by
    let L a (p : TorusFirstTreesInput T F) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.val)
        (c * Real.sqrt cut.cutoff.d.val) out (torusFirstTreesInputPattern p)
        (base p * torusFirstTreesInputSourceFactor a p)
    have hL (a : RGTorusEdgeOrbit T → ℂ) : (∑ p, L a p) = X a := by
      simp only [X, lastModeSampledSourceSpatialInput, L, base, mul_assoc]
    have h (a : RGTorusEdgeOrbit T → ℂ) :
        log a (r + 1) = ∑ p : Fin (r + 1) → TorusFirstTreesInput T F,
          (((r + 1).factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun v => L a (p v)) := by
      have he := firstSourceGaussianTupleCumulant_log_coefficient (m := r + 1) C (L a)
      rw [hL a] at he
      exact he.symm
    rw [map_sub, h A, h 0, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [term, P, lastModeSampledSourceTuple, map_sub, map_smul, smul_eq_mul, div_eq_mul_inv,
      C, L]
    ring
  have hvalue (U : Finset (Fin (2 * d))) : (monomialBasis d).coord U
      ((∑' j, log A j) - (∑' j, log 0 j)) = ∑' i, term U i := by
    let π := ((monomialBasis d).coord U).toContinuousLinearMap
    have ha := (firstSourceExternal_norm_summable_of_coordinates _ hlogA).of_norm
    have hz := (firstSourceExternal_norm_summable_of_coordinates _ hlog0).of_norm
    change π ((∑' j, log A j) - (∑' j, log 0 j)) = _
    rw [← ha.tsum_sub hz, π.map_tsum (ha.sub hz)]
    have hzero (a : RGTorusEdgeOrbit T → ℂ) : log a 0 = 0 := by simp [log, firstSourceOrdinaryLogCoefficient]
    have hshift := ((ha.sub hz).hasSum.map π π.continuous).summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Function.comp_apply, hzero, sub_zero, map_zero, zero_add] at hshift
    rw [← hshift]
    change (∑' r, (monomialBasis d).coord U (log A (r + 1) - log 0 (r + 1))) = _
    simp_rw [horder]
    rw [(hsum U).of_norm.tsum_sigma]
    simp only [tsum_fintype]
  calc
    _ ≤ ∑ U : Finset (Fin (2 * d)), ∑' i, ENNReal.ofReal ‖term U i‖ := by
      apply Finset.sum_le_sum
      intro U _
      rw [hvalue, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsum U)]
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hsum U))
    _ = ∑' i, ∑ U : Finset (Fin (2 * d)), ENNReal.ofReal ‖term U i‖ :=
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ ≤ _ := htotal

end TiltedIsing.Impl.Transfer
