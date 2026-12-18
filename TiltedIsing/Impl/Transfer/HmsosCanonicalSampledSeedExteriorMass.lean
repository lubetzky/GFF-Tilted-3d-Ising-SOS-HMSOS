-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Berezin
public import Mathlib.Analysis.Complex.Basic
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Total coefficient mass under an exterior map -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- A linear exterior convolution of bounded column mass controls the
whole coefficient sum at the rescaled degree weight. The exterior
map preserves degree and repeated generators contribute zero. -/
theorem hmsosSampledUVExteriorMap_weightedMass_le
    {n d : ℕ} (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    {B q : ℝ} (hq : 0 ≤ q)
    (hcol : ∀ i, (∑ j, ‖L (Pi.single i 1) j‖) ≤ B) (X : Algebra n) :
    (∑ U : Finset (Fin (2 * d)), q ^ U.card * ‖(monomialBasis d).coord U (ExteriorAlgebra.map L X)‖) ≤
      ∑ S : Finset (Fin (2 * n)), (q * B) ^ S.card * ‖(monomialBasis n).coord S X‖ := by
  let P := ExteriorAlgebra.map L
  let m := monomialBasis n
  let c (U : Finset (Fin (2 * d))) := (monomialBasis d).coord U
  have hmono (S : Finset (Fin (2 * n))) :
      (∑ U, q ^ U.card * ‖c U (P (m S))‖) ≤ (q * B) ^ S.card := by
    let e (i : Fin S.card) := L (Pi.single (S.orderEmbOfFin rfl i) 1)
    have he : P (m S) = ExteriorAlgebra.ιMulti ℂ S.card e := by
      dsimp only [P, m]
      rw [Reference.TwoBlock.monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
      rfl
    have hdegree (U : Finset (Fin (2 * d))) :
        q ^ U.card * ‖c U (P (m S))‖ = q ^ S.card * ‖c U (P (m S))‖ := by
      by_cases hu : U.card = S.card
      · rw [hu]
      · rw [he, show c U (ExteriorAlgebra.ιMulti ℂ S.card e) = 0 from
          Reference.coord_ιMulti_eq_zero_of_card_ne e hu, norm_zero, mul_zero, mul_zero]
    have hw := firstTreeExternalWord_product_bound e (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ => 1) 1 (fun _ => by simp)
    simp only [mul_one, one_mul] at hw
    calc
      _ = q ^ S.card * ∑ U, ‖c U (P (m S))‖ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => hdegree U
      _ ≤ q ^ S.card * ∏ i, ∑ j, ‖e i j‖ :=
        mul_le_mul_of_nonneg_left (by simpa only [he] using hw) (pow_nonneg hq _)
      _ ≤ q ^ S.card * B ^ S.card := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (Finset.prod_le_prod₀ (f := fun i : Fin S.card => ∑ j, ‖e i j‖) (g := fun _ => B)
            (s := Finset.univ) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i _ => hcol _)
      _ = _ := (mul_pow q B S.card).symm
  have hre : (∑ S, (m.coord S X) • m S) = X := m.sum_repr X
  calc
    _ ≤ ∑ U, q ^ U.card * ∑ S, ‖m.coord S X‖ * ‖c U (P (m S))‖ := by
      apply Finset.sum_le_sum
      intro U _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
      nth_rw 1 [← hre]
      rw [map_sum, map_sum]
      simpa only [map_smul, norm_smul] using
        (norm_sum_le Finset.univ (fun S => c U (P ((m.coord S X) • m S))))
    _ = ∑ S, ‖m.coord S X‖ * ∑ U, q ^ U.card * ‖c U (P (m S))‖ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      exact Finset.sum_congr rfl fun U _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun S _ =>
      (mul_le_mul_of_nonneg_left (hmono S) (norm_nonneg _)).trans_eq (mul_comm _ _)

end TiltedIsing.Impl.Transfer

end
