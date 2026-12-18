-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorUniformCylinder
public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements
import TiltedIsing.Impl.RG.CoefficientRgCanonicalAffinity
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Continuity of canonical orientation cylinders on the liquid chart -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology
open scoped ENNReal Classical

noncomputable local instance sectorWeightMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The finite canonical cylinder is a sum of probabilities, each a
ratio of continuous positive weights on the liquid log chart
(§5.5.2 [`sec:finite-volume-sources`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCanonicalCylinder_continuous_logChart
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (S : Finset HexVertex) (η : S → Fin 3) :
    Continuous (fun u : U => coefficientRgCanonicalCylinderMass
      (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u.val u.property) hne) S η) := by
  let W (M : RGTorusPerfectEdgeMatching T) (u : ℝ × ℝ) :=
    coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT) u M
  let Z (u : ℝ × ℝ) := ∑ M, W M u
  have hW (M : RGTorusPerfectEdgeMatching T) : Continuous (W M) := by
    unfold W coefficientRgGaugedMatchingWeight
    apply continuous_const.mul
    apply Real.continuous_exp.comp
    apply continuous_finsetSum
    intro e _
    split_ifs
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hZ : Continuous Z := continuous_finsetSum _ (fun M _ => hW M)
  have hz (u : ℝ × ℝ) : Z u ≠ 0 :=
    (Finset.sum_pos (fun M _ => mul_pos (F.torusWeight_positive β hβ ξ hξ T hT M)
      (Real.exp_pos _)) ⟨hne.some, Finset.mem_univ _⟩).ne'
  have hq (M : RGTorusPerfectEdgeMatching T) :
      Continuous (fun u : U =>
        (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u.val u.property) hne M).toReal) := by
    apply (((hW M).div hZ hz).comp continuous_subtype_val).congr
    intro u
    have he := coefficientRgGaugedMatchingWeight_ratio_eq_canonicalLaw F hβ hξ T hT
      (data.weights u.val u.property) hne M
    rw [data.weights_coordinates] at he
    exact he
  have hexpand (u : U) :
      coefficientRgCanonicalCylinderMass
        (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u.val u.property) hne) S η =
      ∑ M : RGTorusPerfectEdgeMatching T,
        if coefficientRgTorusOrientationCylinder M S η then
          (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u.val u.property) hne M).toReal
        else 0 := by
    unfold coefficientRgCanonicalCylinderMass coefficientRgPMFEventMass
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr (by ext M; simp)
      intro M _
      by_cases h : coefficientRgTorusOrientationCylinder M S η <;> simp [h]
    · intro M _
      split_ifs <;> simp [PMF.apply_ne_top]
  simp only [hexpand]
  apply continuous_finsetSum
  intro M _
  split_ifs
  · exact hq M
  · exact continuous_const

/-- The common canonical finite-size estimate makes every limiting
cylinder continuous in the tuned weights on the same pressure chart
(§5.5.2 [`sec:finite-volume-sources`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCanonicalCylinder_continuous_of_uniformComparisons
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    {rE CE : Finset CoefficientRgEdge → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {Ncan : Finset CoefficientRgEdge → ℕ}
    (hcomp : ∀ u : U, CoefficientRgCanonicalCylinderComparisonAt hβ hξ
      (data.weights u.val u.property) (data.law u.val u.property) rE CE Ncan κ)
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori)
    (ht : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    (hi : ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) v))
    (hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)))
    (S : Finset HexVertex) (η : S → Fin 3) :
    Continuous (fun u : U =>
      (data.law u.val u.property).measure.real {M | ∀ v : S, M.val v.val = η v}) := by
  let f (k : ℕ+) (u : U) := coefficientRgCanonicalCylinderMass
    (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) (data.weights u.val u.property) (hne k)) S η
  let g (u : U) := (data.law u.val u.property).measure.real {M | ∀ v : S, M.val v.val = η v}
  have hf (k : ℕ+) : Continuous (f k) :=
    coefficientRgCanonicalCylinder_continuous_logChart data (T k) (hT k) (hne k) S η
  have htr : Tendsto (fun k => ((T k).scale : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  let E := coefficientRgCylinderSourceEdges S η
  let C (k : ℕ+) := (2 : ℝ) ^ E.card * (CE E * Real.rpow ((T k).scale : ℝ) (-κ)) /
    (Real.exp (rE E / 2) - 1) ^ E.card
  have hC : Tendsto C atTop (𝓝 0) := by
    simpa only [C, Real.rpow_eq_pow, Function.comp_apply, mul_zero, zero_div] using
      ((((tendsto_rpow_neg_atTop hκ).comp htr).const_mul (CE E)).const_mul
        ((2 : ℝ) ^ E.card)).div_const ((Real.exp (rE E / 2) - 1) ^ E.card)
  have hfg : TendstoUniformly f g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hC.eventually_lt_const hε, ht.eventually_ge_atTop (Ncan E)] with k hk hsize u
    rw [dist_comm, Real.dist_eq]
    exact ((hcomp u).canonical T hT ht hi hne S η k hsize).trans_lt hk
  exact hfg.continuous (Eventually.of_forall hf).frequently

end TiltedIsing.Impl.RG
