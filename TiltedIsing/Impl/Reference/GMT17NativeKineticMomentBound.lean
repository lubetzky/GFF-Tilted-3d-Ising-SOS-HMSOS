-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeSpatialWeight
public import TiltedIsing.Impl.Reference.GMT17NativeConnectedReadout
public import TiltedIsing.Impl.Reference.GMT17NativeLiftMultiplicity
import all TiltedIsing.Impl.Reference.GMT17NativeChargedWick
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import TiltedIsing.Impl.Reference.GMT17NativeKernelCoordinates
import TiltedIsing.Impl.Reference.GMT17NativeFourierJet
import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # The native kinetic readout as a bounded pinned moment

This estimate reads the actual finite sine jet after projecting the
charged determinant output. Only the black generator at the origin
in the selected Majorana flavor can anchor the result. The finite
boundary lift multiplicity is at most four, including the corners.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters SiteCluster
open scoped ENNReal

/-- The retained copy of a native external generator. -/
@[expose] noncomputable def chargedExternalLeg (n : ℕ) (a : Leg) : Fin (2 * (2 * pairCount n)) :=
  (nativeFastSiteEquiv n (reduceSite n a.1, a.2)).castLE (by omega)

private theorem genSite_chargedExternalLeg (n : ℕ) (a : Leg) :
    genSite (chargedExternalLeg n a) = nativeFastSiteEquiv n (reduceSite n a.1, a.2) := by
  simp [chargedExternalLeg, genSite, (nativeFastSiteEquiv n _).isLt]

private theorem projected_liftedLegEval (n : ℕ) (a : Leg) (g : Fin (2 * (2 * pairCount n))) :
    liftedLegEval n a (nativeChargedExternalReturn (pairCount n) (Pi.single g 1)) =
      if g = chargedExternalLeg n a then seamSign n a.1 else 0 := by
  classical
  rw [← fastVector_eq g]
  by_cases hg : genBlack g
  · rw [ite_eq_left hg, nativeChargedExternalReturn, LinearMap.comp_apply, blackCoordinates_black,
      ← Pi.basisFun_apply, Module.Basis.constr_basis]
    have he : g = chargedExternalLeg n a ↔
        slowIndex (pairCount n) (genSite g) = fieldIndex (reduceSite n a.1) a.2 := by
      have hlt : g.val < 2 * pairCount n := of_decide_eq_true hg
      simp only [chargedExternalLeg, slowIndex, genSite, dite_eq_left hlt, Fin.ext_iff,
        Fin.val_castLE, nativeFastSiteEquiv_val]
    simp only [liftedLegEval, Pi.single_apply, he, eq_comm]
    split_ifs <;> simp
  · rw [ite_eq_right hg, nativeChargedExternalReturn, LinearMap.comp_apply, blackCoordinates_white, map_zero]
    have hne : g ≠ chargedExternalLeg n a := by
      intro h
      apply hg
      rw [h]
      simp [chargedExternalLeg, genBlack, (nativeFastSiteEquiv n _).isLt]
    simp [liftedLegEval, hne]

private theorem norm_seamSign (n : ℕ) (x : Position) :
    ‖seamSign n x‖ = 1 := by
  unfold seamSign
  split_ifs <;> simp

private theorem norm_liftWeight_le (n : ℕ) (r : Position) : ‖liftWeight n r‖ ≤ 1 := by
  unfold liftWeight
  split_ifs <;> norm_num [norm_mul, norm_div]

private theorem projected_kernel_bound (n : ℕ) (a b : Leg) (u v : Fin (2 * (2 * pairCount n))) :
    ‖liftedKernel n (![a, b] : Fin 2 → Leg)
        (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
          (ExteriorAlgebra.ιMulti ℂ 2 (fun i => Pi.single (![u, v] i) 1)))‖ ≤
      (if u = chargedExternalLeg n a ∧ v = chargedExternalLeg n b then (1 : ℝ) else 0) +
      (if v = chargedExternalLeg n a ∧ u = chargedExternalLeg n b then 1 else 0) := by
  classical
  rw [ExteriorAlgebra.map_apply_ιMulti, liftedKernel_ιMulti_same, Matrix.det_fin_two, norm_mul]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    projected_liftedLegEval]
  have hfac : ‖(((2 : ℕ).factorial : ℂ)⁻¹)‖ ≤ 1 := by norm_num [norm_inv]
  refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ((norm_sub_le _ _).trans ?_)
  apply add_le_add
  · by_cases hu : u = chargedExternalLeg n a <;> by_cases hv : v = chargedExternalLeg n b <;>
      simp [hu, hv, norm_mul, norm_seamSign, projected_liftedLegEval]
  · by_cases hu : u = chargedExternalLeg n b <;> by_cases hv : v = chargedExternalLeg n a <;>
      simp [hu, hv, norm_mul, norm_seamSign, projected_liftedLegEval]

private theorem first_component_le_dist (n : ℕ) (r : Position) (hr : r ∈ relativePositions n) :
    |(r.1 : ℝ)| ≤ dist (nativeGeneratorPosition n (chargedExternalLeg n (0, 0)))
      (nativeGeneratorPosition n (chargedExternalLeg n (-r, 0))) := by
  have hL : (0 : ℝ) < side n := by exact_mod_cast NeZero.pos (side n)
  have hg (a : Leg) : nativeGeneratorPosition n (chargedExternalLeg n a) =
      taylorTorusPoint (side n : ℝ) (realPosition a.1) := by
    rw [nativeGeneratorPosition, genSite_chargedExternalLeg, Equiv.symm_apply_apply]
    exact taylorTorusPoint_native_reduce n a.1
  rw [hg, hg, dist_comm, dist_taylorTorusPoint hL]
  have he : realPosition (0 : Position) - realPosition (-r) = realPosition r := by
    apply Prod.ext <;> simp [realPosition]
  rw [he, quotientRadius]
  have h := Finset.mem_Icc.mp (Finset.mem_product.mp hr).1
  have hb : |(r.1 : ℝ)| ≤ ((n : ℝ) + 2) := by exact_mod_cast (abs_le.mpr h)
  have hside : (side n : ℝ) / 2 = (n : ℝ) + 2 := by simp [side]
  simp only [realPosition, circDist_eq_abs hL.le (hside.symm ▸ hb)]
  exact le_max_left _ _

private theorem chargedExternalLeg_fiber_card (n : ℕ) (v : Fin (2 * (2 * pairCount n))) :
    ((relativePositions n).filter (fun r => v = chargedExternalLeg n (-r, 0))).card ≤ 4 := by
  classical
  let S := (relativePositions n).filter (fun r => v = chargedExternalLeg n (-r, 0))
  by_cases hs : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hs
    have hsub : S ⊆ (relativePositions n).filter (fun r => reduceSite n r = reduceSite n r₀) := by
      intro r hr
      have he := (Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hr₀).2
      have h := congrArg genSite he
      rw [genSite_chargedExternalLeg, genSite_chargedExternalLeg] at h
      have h' := congrArg Prod.fst ((nativeFastSiteEquiv n).injective h)
      have hneg (t : Position) : reduceSite n (-t) = -reduceSite n t := by
        apply Prod.ext <;> simp [reduceSite]
      rw [hneg, hneg, neg_inj] at h'
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, h'⟩
    exact (Finset.card_le_card hsub).trans (relativePositions_fiber_card_le n _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, S]

private theorem ratioLinear_eq_liftedKernel (n : ℕ) (V : Alg (pairCount n)) :
    ratioLinear n V = ∑ r ∈ relativePositions n, liftWeight n r * (r.1 : ℂ) *
      liftedKernel n (![(0, (0 : Fin 4)), (-r, (0 : Fin 4))] : Fin 2 → Leg) V := by
  rw [ratioLinear_apply, ratio, kineticA_eq_moment]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [rootedQuadratic, phaseStrippedKernel_eq_liftedKernel_div]
  have hz : fermiPoint 0 = 0 := by rfl
  have hc (x : Position) : positionCharacter (fermiPoint 0) x = 1 := by
    rw [hz]
    simp [positionCharacter]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fermiPhase, hc,
    mul_one, div_one]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem ratio_basis_bound (n : ℕ) (S : Finset (Fin (2 * (2 * pairCount n)))) :
    let g := chargedExternalLeg n (0, 0)
    let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
    ENNReal.ofReal ‖ratioLinear n (P (monomialBasis (2 * pairCount n) S))‖ ≤
      8 * (if g ∈ S then nativeSupportMoment n S else 0) := by
  classical
  intro g P
  let D := Metric.diam (↑(S.image (nativeGeneratorPosition n)) :
    Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))
  have hD : 0 ≤ D := Metric.diam_nonneg
  rw [ratioLinear_eq_liftedKernel]
  by_cases hS : S.card = 2
  · let e (i : Fin 2) := (S.orderEmbOfFin hS i)
    have hm (i : Fin 2) : e i ∈ S := S.orderEmbOfFin_mem hS i
    have hword : monomialBasis (2 * pairCount n) S =
        ExteriorAlgebra.ιMulti ℂ 2 (fun i => Pi.single (e i) 1) := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ hS, ExteriorAlgebra.ιMulti_family]
      congr 1
      funext i
      simp only [Function.comp_apply, Pi.basisFun_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
        Set.powersetCard.ofCard, e]
    rw [hword]
    let F (u v : Fin (2 * (2 * pairCount n))) (r : Position) : ℝ :=
      if u = g ∧ v = chargedExternalLeg n (-r, 0) then D else 0
    have hsum (u v : Fin (2 * (2 * pairCount n))) (hu : u ∈ S) :
        (∑ r ∈ relativePositions n, F u v r) ≤ if g ∈ S then 4 * D else 0 := by
      by_cases h : u = g
      · have hgs : g ∈ S := h ▸ hu
        simp only [F, h, true_and, ite_eq_left hgs]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast chargedExternalLeg_fiber_card n v) hD
      · simp only [F, h, false_and, ite_false, Finset.sum_const_zero]
        split_ifs <;> positivity
    have hterm (r : Position) (hr : r ∈ relativePositions n) :
        ‖liftWeight n r * (r.1 : ℂ) *
          liftedKernel n (![(0, (0 : Fin 4)), (-r, (0 : Fin 4))] : Fin 2 → Leg)
            (P (ExteriorAlgebra.ιMulti ℂ 2 (fun i => Pi.single (e i) 1)))‖ ≤
          F (e 0) (e 1) r + F (e 1) (e 0) r := by
      have he : e = ![e 0, e 1] := by funext i; fin_cases i <;> rfl
      have hK := projected_kernel_bound n (0, 0) (-r, 0) (e 0) (e 1)
      simp only [← he] at hK
      rw [norm_mul, norm_mul, Complex.norm_intCast]
      have hdist (u v : Fin (2 * (2 * pairCount n))) (hu : u ∈ S) (hv : v ∈ S) :
          |(r.1 : ℝ)| * (if u = g ∧ v = chargedExternalLeg n (-r, 0) then (1 : ℝ) else 0)
            ≤ F u v r := by
        unfold F
        split_ifs with h
        · rw [mul_one]
          refine (first_component_le_dist n r hr).trans ?_
          change dist (nativeGeneratorPosition n g)
            (nativeGeneratorPosition n (chargedExternalLeg n (-r, 0))) ≤ D
          rw [← h.1, ← h.2]
          exact Metric.dist_le_diam_of_mem
            (S.image (nativeGeneratorPosition n)).finite_toSet.isBounded
            (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
        · rw [mul_zero]
      calc
        _ ≤ |(r.1 : ℝ)| * _ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (norm_liftWeight_le n r))
            (norm_nonneg _)
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left hK (abs_nonneg _)).trans ?_
          rw [mul_add]
          exact add_le_add (hdist _ _ (hm 0) (hm 1)) (hdist _ _ (hm 1) (hm 0))
    have hs := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib] at hs
    apply (ENNReal.ofReal_le_ofReal (hs.trans (add_le_add (hsum _ _ (hm 0)) (hsum _ _ (hm 1))))).trans
    by_cases hg : g ∈ S
    · simp only [hg, ite_true, nativeSupportMoment]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by change 4 * D + 4 * D ≤ 8 * (1 + D); linarith)
    · simp [hg]
  · have hzero (r : Position) :
        liftedKernel n (![(0, (0 : Fin 4)), (-r, (0 : Fin 4))] : Fin 2 → Leg)
          (P (monomialBasis (2 * pairCount n) S)) = 0 := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family]
      dsimp only [P]
      rw [ExteriorAlgebra.map_apply_ιMulti, liftedKernel_ιMulti_ne _ _ _ hS]
    simp [hzero]

/-- The actual kinetic ratio on the returned native potential is
bounded by the charged output's first spatial moment at one root. -/
theorem ratio_charged_le_pinned_moment (n : ℕ) (V : Algebra (2 * pairCount n)) :
    let g := chargedExternalLeg n (0, 0)
    ENNReal.ofReal ‖ratio n (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n)) V)‖ ≤
      8 * (∑ S : Finset (Fin (2 * (2 * pairCount n))),
        ENNReal.ofReal (if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S V‖ else 0) *
          nativeSupportMoment n S) := by
  classical
  intro g
  rw [← ratioLinear_apply]
  let b := monomialBasis (2 * pairCount n)
  let P := (ratioLinear n).comp (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))).toLinearMap
  change ENNReal.ofReal ‖P V‖ ≤ _
  have he : P V = ∑ S, b.coord S V • P (b S) := by
    conv_lhs => rw [← b.sum_repr V, map_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [map_smul, Module.Basis.coord_apply]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _)]
  have h := ratio_basis_bound n S
  change ENNReal.ofReal ‖P (b S)‖ ≤ 8 * (if g ∈ S then nativeSupportMoment n S else 0) at h
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  split_ifs <;> simp [b, mul_left_comm]

end TiltedIsing.Impl.Reference.GMT17Native
