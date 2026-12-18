-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
public import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
public import TiltedIsing.Impl.RG.FirstTreesVertexWeights
public import TiltedIsing.Impl.RG.FirstTreesWindowCumulants
public import TiltedIsing.Impl.Grassmann.ExpAdd
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # The connected expansion with exactly one marked node (generic)

The proof of `prop:witness-first-integration` (the proof of Proposition 5.46 [`prop:witness-first-integration`]): "The coefficient of `t` in the connected expansion has one marked node `U`." This file proves the exact identity behind that sentence, for a general finite family
of Gaussian inputs `w i` with ordinary coefficients `a i` and marked coefficients `b i`:

`E_C((∑ b•w) e^{∑ a•w}) = E_C(e^{∑ a•w}) · W₁`,

`W₁ = ∑_U (∑_{r, p : Fin (r+1) → I} m_p κ_U(w∘p) / (r+1)!) e_U`, `m_p = ∑_{|S| = 1} ∏_{v∈S} b_{p_v}
∏_{v∉S} a_{p_v}` (the tuple weight with exactly one marked slot), `κ_U` the `U`-coordinate of the joint
Gaussian cumulant (`gaussianCovarianceJointCumulant`).

The proof differentiates at `t = 0` the exact exp–log identity of the first step
(`firstSourceGaussian_exp_log_of_coordinates`, `firstSourceGaussianTupleCumulant_log_coefficient`)
along the family `∑ (a + t b)•w`, which is valid for `|t| ≤ r₀` under the absolute majorant
`∑ ∏ (|a| + r₀|b|) |κ_U| / (r+1)! < ∞`. Premises of the main theorem: the inputs commute pairwise
(they are even), every cumulant has vanishing odd coordinates, and the majorant is finite.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology Asymptotics
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-! ### Product expansion with one marked factor -/

/-- The term of the subset expansion of `∏ (α + tβ)`: `∏_{v∈S} β_v ∏_{v∉S} α_v`. -/
def markedSubsetTerm {m : ℕ} (α β : Fin m → ℂ) (S : Finset (Fin m)) : ℂ :=
  (∏ v ∈ S, β v) * ∏ v ∈ Finset.univ \ S, α v

/-- The tuple weight with exactly one marked slot, `∑_{|S|=1} ∏_{v∈S} β_v ∏_{v∉S} α_v`. -/
def markedTupleWeight {m : ℕ} (α β : Fin m → ℂ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, if S.card = 1 then markedSubsetTerm α β S else 0

theorem prod_add_smul_eq_sum_subsets {m : ℕ} (α β : Fin m → ℂ) (t : ℂ) :
    ∏ v, (α v + t * β v) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, t ^ S.card * markedSubsetTerm α β S := by
  simp_rw [add_comm (α _) (t * β _)]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  unfold markedSubsetTerm
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

theorem prod_eq_sum_subsets_card_zero {m : ℕ} (α β : Fin m → ℂ) :
    ∏ v, α v = ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      if S.card = 0 then markedSubsetTerm α β S else 0 := by
  simp_rw [Finset.card_eq_zero]
  rw [Finset.sum_ite_eq' _ (∅ : Finset (Fin m)), if_pos (Finset.empty_mem_powerset _)]
  simp [markedSubsetTerm]

theorem norm_markedSubsetTerm {m : ℕ} (α β : Fin m → ℂ) (S : Finset (Fin m)) :
    ‖markedSubsetTerm α β S‖ = (∏ v ∈ S, ‖β v‖) * ∏ v ∈ Finset.univ \ S, ‖α v‖ := by
  simp [markedSubsetTerm, norm_prod]

theorem sum_subsets_majorant {m : ℕ} (α β : Fin m → ℂ) (r₀ : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, r₀ ^ S.card * ‖markedSubsetTerm α β S‖ =
      ∏ v, (‖α v‖ + r₀ * ‖β v‖) := by
  simp_rw [add_comm (‖α _‖) (r₀ * ‖β _‖)]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [norm_markedSubsetTerm, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

/-- The remainder of the first-order expansion of `∏ (α + tβ)` is bounded by `(|t|/r₀)²` times the
majorant at radius `r₀`. -/
theorem norm_prod_sub_marked_le {m : ℕ} (α β : Fin m → ℂ) (t : ℂ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (ht : ‖t‖ ≤ r₀) :
    ‖∏ v, (α v + t * β v) - ∏ v, α v - t * markedTupleWeight α β‖ ≤
      (‖t‖ / r₀) ^ 2 * ∏ v, (‖α v‖ + r₀ * ‖β v‖) := by
  rw [prod_add_smul_eq_sum_subsets, prod_eq_sum_subsets_card_zero α β, markedTupleWeight,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← sum_subsets_majorant,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  have hq : 0 ≤ ‖t‖ / r₀ := div_nonneg (norm_nonneg _) hr₀.le
  have hq1 : ‖t‖ / r₀ ≤ 1 := (div_le_one hr₀).mpr ht
  rcases Nat.lt_or_ge S.card 2 with h | h
  · interval_cases hc : S.card
    · simp <;> positivity
    · simp <;> positivity
  · have h0 : S.card ≠ 0 := by omega
    have h1 : S.card ≠ 1 := by omega
    simp only [h0, h1, ite_false, sub_zero, mul_zero, norm_mul, norm_pow]
    have hpow : ‖t‖ ^ S.card ≤ (‖t‖ / r₀) ^ 2 * r₀ ^ S.card := by
      have hsplit : ‖t‖ ^ S.card = (‖t‖ / r₀) ^ S.card * r₀ ^ S.card := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 h) (by positivity)
    calc ‖t‖ ^ S.card * ‖markedSubsetTerm α β S‖ ≤
        ((‖t‖ / r₀) ^ 2 * r₀ ^ S.card) * ‖markedSubsetTerm α β S‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = _ := by ring

theorem norm_markedTupleWeight_le {m : ℕ} (α β : Fin m → ℂ) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ‖markedTupleWeight α β‖ ≤ r₀⁻¹ * ∏ v, (‖α v‖ + r₀ * ‖β v‖) := by
  rw [markedTupleWeight, ← sum_subsets_majorant, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split_ifs with h
  · rw [h, pow_one, ← mul_assoc, inv_mul_cancel₀ hr₀.ne', one_mul]
  · simp only [norm_zero]
    positivity

theorem norm_prod_add_smul_le {m : ℕ} (α β : Fin m → ℂ) (t : ℂ) (r₀ : ℝ) (ht : ‖t‖ ≤ r₀) :
    ‖∏ v, (α v + t * β v)‖ ≤ ∏ v, (‖α v‖ + r₀ * ‖β v‖) := by
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro v _
  calc ‖α v + t * β v‖ ≤ ‖α v‖ + ‖t‖ * ‖β v‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ _ := by gcongr

/-! ### Coordinates of the external algebra -/

set_option backward.isDefEq.respectTransparency false in
/-- The norm of an element of the external algebra is controlled by its coordinates. -/
theorem norm_le_sum_coord {d : ℕ} (z : Algebra d) :
    ‖z‖ ≤ ∑ U, ‖(monomialBasis d).coord U z‖ * ‖monomialBasis d U‖ := by
  have he : (∑ U, (monomialBasis d).coord U z • monomialBasis d U) = z :=
    (monomialBasis d).sum_repr z
  calc ‖z‖ = ‖∑ U, (monomialBasis d).coord U z • monomialBasis d U‖ := congrArg norm he.symm
    _ ≤ ∑ U, ‖(monomialBasis d).coord U z • monomialBasis d U‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul]

/-- The coordinates of a coordinate sum. -/
theorem coord_sum_smul_monomial {d : ℕ} (c : Finset (Fin (2 * d)) → ℂ) (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (∑ V, c V • monomialBasis d V) = c U := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_sum_self]

/-- An element whose odd coordinates vanish commutes with every element. -/
theorem commute_of_odd_coord_eq_zero {d : ℕ} (z y : Algebra d)
    (hz : ∀ U, Odd U.card → (monomialBasis d).coord U z = 0) : Commute z y := by
  rw [← (monomialBasis d).sum_repr z, ← (monomialBasis d).sum_repr y]
  refine Commute.sum_left _ _ _ (fun U _ => Commute.sum_right _ _ _ (fun V _ => ?_))
  rcases Nat.even_or_odd U.card with h | h
  · exact ((monomialBasis_commute_of_even_card U V h).smul_left _).smul_right _
  · rw [show (monomialBasis d).repr z U = (monomialBasis d).coord U z from rfl, hz U h, zero_smul]
    exact Commute.zero_left _

/-! ### The generic exp–log identity of the first step -/

set_option backward.isDefEq.respectTransparency false in
/-- The exp–log identity for a general finite family of inputs: under absolute summability of
the connected coordinates, `E_C(e^{∑X}) = e^W` with `W_U = ∑_{r,p} κ_U(X∘p)/(r+1)!` (the argument of
`torusFirstStep_spatialExpLog_of_absoluteTaylor`, for arbitrary inputs). -/
theorem gaussianExpLog_of_summable {n d : ℕ} {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : I → GaussianExternalAlgebra n d)
    (hs : ∀ U : Finset (Fin (2 * d)), Summable (fun i : FirstTreeInputTupleIndex I =>
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => X (i.2 v))) /
        ((i.1 + 1).factorial : ℂ)‖)) :
    externalCovarianceFunctional C (NormedSpace.exp (∑ i, X i)) =
        NormedSpace.exp (∑' m, firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ i, X i)) m) ∧
      ∀ U, (monomialBasis d).coord U (∑' m, firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ i, X i)) m) =
        ∑' i : FirstTreeInputTupleIndex I,
          (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => X (i.2 v))) /
            ((i.1 + 1).factorial : ℂ) := by
  let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ i, X i)
  have horder (U : Finset (Fin (2 * d))) (r : ℕ) :
      (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f (r + 1)) =
        ∑ p : Fin (r + 1) → I,
          (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => X (p v))) /
            ((r + 1).factorial : ℂ) := by
    have he := congrArg ((monomialBasis d).coord U)
      (firstSourceGaussianTupleCumulant_log_coefficient (m := r + 1) C X)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro p _
    rw [div_eq_mul_inv, mul_comm]
  have hlog (U : Finset (Fin (2 * d))) :
      Summable (fun m => ‖(monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f m)‖) := by
    have h := firstSource_finite_order_norm_summable _ (hs U)
    apply (summable_nat_add_iff 1).mp
    simpa only [horder] using h
  constructor
  · exact (firstSourceGaussian_exp_log_of_coordinates C (∑ i, X i) hlog).symm
  · intro U
    have hsum := (firstSourceExternal_norm_summable_of_coordinates _ hlog).of_norm
    let π : Algebra d →L[ℂ] ℂ := ((monomialBasis d).coord U).toContinuousLinearMap
    have hπ := hsum.hasSum.map π π.continuous
    change HasSum (fun m => (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f m))
      ((monomialBasis d).coord U (∑' m, firstSourceOrdinaryLogCoefficient f m)) at hπ
    rw [← hπ.tsum_eq]
    have hshift := hπ.summable.sum_add_tsum_nat_add 1
    have hzero : firstSourceOrdinaryLogCoefficient f 0 = 0 := by
      simp [firstSourceOrdinaryLogCoefficient]
    simp only [Finset.sum_range_one, hzero, map_zero, zero_add] at hshift
    rw [← hshift]
    simp_rw [horder]
    have hgroup := (hs U).of_norm.tsum_sigma
    simp only [tsum_fintype] at hgroup
    exact hgroup.symm

/-! ### The marked kernel and the connected expansion with one marked node -/

/-- The marked connected kernel `W₁ = ∑_U (∑_{r,p} m_p κ_U(w∘p)/(r+1)!) e_U`, with `m_p` the tuple
weight with exactly one marked slot (`markedTupleWeight`). -/
def markedConnectedKernel {n d : ℕ} {I : Type*} [Fintype I] (C : Matrix (Fin n) (Fin n) ℂ)
    (w : I → GaussianExternalAlgebra n d) (a b : I → ℂ) : Algebra d :=
  ∑ U, (∑' i : FirstTreeInputTupleIndex I,
      markedTupleWeight (fun v => a (i.2 v)) (fun v => b (i.2 v)) *
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => w (i.2 v))) /
          ((i.1 + 1).factorial : ℂ)) • monomialBasis d U

set_option backward.isDefEq.respectTransparency false in
/-- The connected expansion with exactly one marked node (the proof of Proposition 5.46 [`prop:witness-first-integration`], "The coefficient of `t` in the connected expansion has one marked node `U`"): for pairwise commuting inputs with even cumulants and a
finite absolute majorant at some radius `r₀ > 0`,
`E_C((∑ b•w) e^{∑ a•w}) = E_C(e^{∑ a•w}) W₁`. -/
theorem gaussian_markedExpansion {n d : ℕ} {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (w : I → GaussianExternalAlgebra n d) (a b : I → ℂ)
    (hcomm : ∀ i j, Commute (w i) (w j))
    (heven : ∀ (i : FirstTreeInputTupleIndex I) (U : Finset (Fin (2 * d))), Odd U.card →
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => w (i.2 v))) = 0)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hmaj : ∀ U : Finset (Fin (2 * d)), Summable (fun i : FirstTreeInputTupleIndex I =>
      (∏ v, (‖a (i.2 v)‖ + r₀ * ‖b (i.2 v)‖)) *
        ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => w (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ))) :
    externalCovarianceFunctional C ((∑ i, b i • w i) * NormedSpace.exp (∑ i, a i • w i)) =
      externalCovarianceFunctional C (NormedSpace.exp (∑ i, a i • w i)) *
        markedConnectedKernel C w a b := by
  let +nondep : NormedAlgebra ℚ (Algebra d) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (GaussianExternalAlgebra n d) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  set Za := ∑ i, a i • w i with hZa
  set Zb := ∑ i, b i • w i with hZb
  set W₁ := markedConnectedKernel C w a b with hW₁
  let κU (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex I) : ℂ :=
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => w (i.2 v)))
  let Fc (i : FirstTreeInputTupleIndex I) : ℂ := ((i.1 + 1).factorial : ℂ)
  let Pt (t : ℂ) (i : FirstTreeInputTupleIndex I) : ℂ := ∏ v, (a (i.2 v) + t * b (i.2 v))
  let mw (i : FirstTreeInputTupleIndex I) : ℂ :=
    markedTupleWeight (fun v => a (i.2 v)) (fun v => b (i.2 v))
  let M (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex I) : ℝ :=
    (∏ v, (‖a (i.2 v)‖ + r₀ * ‖b (i.2 v)‖)) * ‖κU U i‖ / ((i.1 + 1).factorial : ℝ)
  let X (t : ℂ) (i : I) : GaussianExternalAlgebra n d := (a i + t * b i) • w i
  have hFc (i : FirstTreeInputTupleIndex I) : ‖Fc i‖ = ((i.1 + 1).factorial : ℝ) := by
    simp [Fc]
  have hFcpos (i : FirstTreeInputTupleIndex I) : (0 : ℝ) < ((i.1 + 1).factorial : ℝ) := by
    positivity
  have hsumX (t : ℂ) : ∑ i, X t i = Za + t • Zb := by
    simp only [X, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum, hZa, hZb]
  have hcoordX (t : ℂ) (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex I) :
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => X t (i.2 v))) =
        Pt t i * κU U i := by
    have h := firstTreeCovarianceCumulant_smul_inputs C (fun v => a (i.2 v) + t * b (i.2 v))
      (fun v => w (i.2 v))
    simp only [X]
    rw [h, map_smul, smul_eq_mul]
  have hMnn (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex I) : 0 ≤ M U i := by
    have : 0 ≤ ∏ v, (‖a (i.2 v)‖ + r₀ * ‖b (i.2 v)‖) :=
      Finset.prod_nonneg fun v _ => by positivity
    exact div_nonneg (mul_nonneg this (norm_nonneg _)) (hFcpos i).le
  have hPtle (t : ℂ) (ht : ‖t‖ ≤ r₀) (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex I) :
      ‖Pt t i * κU U i / Fc i‖ ≤ M U i := by
    rw [norm_div, norm_mul, hFc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_prod_add_smul_le _ _ t r₀ ht) (norm_nonneg _)) (hFcpos i).le
  have hs (t : ℂ) (ht : ‖t‖ ≤ r₀) (U : Finset (Fin (2 * d))) :
      Summable (fun i : FirstTreeInputTupleIndex I =>
        ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => X t (i.2 v))) /
          ((i.1 + 1).factorial : ℂ)‖) := by
    simp_rw [hcoordX]
    exact (hmaj U).of_nonneg_of_le (fun _ => norm_nonneg _) (hPtle t ht U)
  have hsP (t : ℂ) (ht : ‖t‖ ≤ r₀) (U : Finset (Fin (2 * d))) :
      Summable (fun i => Pt t i * κU U i / Fc i) :=
    ((hmaj U).of_nonneg_of_le (fun _ => norm_nonneg _) (hPtle t ht U)).of_norm
  have hmwle (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex I) :
      ‖mw i * κU U i / Fc i‖ ≤ r₀⁻¹ * M U i := by
    rw [norm_div, norm_mul, hFc]
    have h := norm_markedTupleWeight_le (fun v => a (i.2 v)) (fun v => b (i.2 v)) r₀ hr₀
    calc ‖mw i‖ * ‖κU U i‖ / ((i.1 + 1).factorial : ℝ) ≤
        (r₀⁻¹ * ∏ v, (‖a (i.2 v)‖ + r₀ * ‖b (i.2 v)‖)) * ‖κU U i‖ /
          ((i.1 + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (hFcpos i).le
      _ = r₀⁻¹ * M U i := by simp only [M]; ring
  have hsm (U : Finset (Fin (2 * d))) : Summable (fun i => mw i * κU U i / Fc i) :=
    (((hmaj U).mul_left r₀⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) (hmwle U)).of_norm
  -- the exp–log identity along the family
  let W (t : ℂ) : Algebra d := ∑' m, firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ i, X t i)) m
  have hEL (t : ℂ) (ht : ‖t‖ ≤ r₀) := gaussianExpLog_of_summable C (X t) (hs t ht)
  have hcoordW (t : ℂ) (ht : ‖t‖ ≤ r₀) (U : Finset (Fin (2 * d))) :
      (monomialBasis d).coord U (W t) = ∑' i, Pt t i * κU U i / Fc i := by
    rw [(hEL t ht).2 U]
    simp_rw [hcoordX]
    rfl
  have hexpW (t : ℂ) (ht : ‖t‖ ≤ r₀) :
      externalCovarianceFunctional C (NormedSpace.exp (Za + t • Zb)) = NormedSpace.exp (W t) := by
    rw [← hsumX]
    exact (hEL t ht).1
  have hodd (t : ℂ) (ht : ‖t‖ ≤ r₀) (U : Finset (Fin (2 * d))) (hU : Odd U.card) :
      (monomialBasis d).coord U (W t) = 0 := by
    rw [hcoordW t ht U]
    have hz : ∀ i, Pt t i * κU U i / Fc i = 0 := fun i => by
      simp only [κU, heven i U hU, mul_zero, zero_div]
    simp only [hz, tsum_zero]
  have h0 : ‖(0 : ℂ)‖ ≤ r₀ := by simpa using hr₀.le
  have hP0 (i : FirstTreeInputTupleIndex I) : Pt 0 i = ∏ v, a (i.2 v) := by simp [Pt]
  have hcoordW₁ (U : Finset (Fin (2 * d))) :
      (monomialBasis d).coord U W₁ = ∑' i, mw i * κU U i / Fc i := by
    rw [hW₁, markedConnectedKernel, coord_sum_smul_monomial]
  -- the second-order remainder
  let K : ℝ := (r₀ ^ 2)⁻¹ * ∑ U, (∑' i, M U i) * ‖monomialBasis d U‖
  have hrem (t : ℂ) (ht : ‖t‖ ≤ r₀) : ‖W t - W 0 - t • W₁‖ ≤ K * ‖t‖ ^ 2 := by
    have hU (U : Finset (Fin (2 * d))) :
        ‖(monomialBasis d).coord U (W t - W 0 - t • W₁)‖ ≤ (‖t‖ / r₀) ^ 2 * ∑' i, M U i := by
      rw [map_sub, map_sub, map_smul, smul_eq_mul, hcoordW t ht, hcoordW 0 h0, hcoordW₁,
        ← (hsP t ht U).tsum_sub (hsP 0 h0 U), ← tsum_mul_left,
        ← ((hsP t ht U).sub (hsP 0 h0 U)).tsum_sub ((hsm U).mul_left t)]
      have hpt (i : FirstTreeInputTupleIndex I) :
          ‖Pt t i * κU U i / Fc i - Pt 0 i * κU U i / Fc i - t * (mw i * κU U i / Fc i)‖ ≤
            (‖t‖ / r₀) ^ 2 * M U i := by
        have hb := norm_prod_sub_marked_le (fun v => a (i.2 v)) (fun v => b (i.2 v)) t r₀ hr₀ ht
        have he : Pt t i * κU U i / Fc i - Pt 0 i * κU U i / Fc i - t * (mw i * κU U i / Fc i) =
            (Pt t i - ∏ v, a (i.2 v) - t * mw i) * κU U i / Fc i := by
          rw [hP0]; ring
        rw [he, norm_div, norm_mul, hFc]
        calc ‖Pt t i - ∏ v, a (i.2 v) - t * mw i‖ * ‖κU U i‖ / ((i.1 + 1).factorial : ℝ) ≤
            ((‖t‖ / r₀) ^ 2 * ∏ v, (‖a (i.2 v)‖ + r₀ * ‖b (i.2 v)‖)) * ‖κU U i‖ /
              ((i.1 + 1).factorial : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
                (hFcpos i).le
          _ = (‖t‖ / r₀) ^ 2 * M U i := by simp only [M]; ring
      have hsum := ((hmaj U).mul_left ((‖t‖ / r₀) ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hpt
      refine (norm_tsum_le_tsum_norm hsum).trans ?_
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum hpt hsum ((hmaj U).mul_left _)
    calc ‖W t - W 0 - t • W₁‖ ≤ ∑ U, ‖(monomialBasis d).coord U (W t - W 0 - t • W₁)‖ *
          ‖monomialBasis d U‖ := norm_le_sum_coord _
      _ ≤ ∑ U, ((‖t‖ / r₀) ^ 2 * ∑' i, M U i) * ‖monomialBasis d U‖ :=
          Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right (hU U) (norm_nonneg _)
      _ = K * ‖t‖ ^ 2 := by
          simp only [K, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ => ?_
          ring
  -- derivative of the right-hand side
  have hDW : HasDerivAt (fun t => W t - W 0) W₁ 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h : ℂ => W (0 + h) - W 0 - (W 0 - W 0) - h • W₁) =O[𝓝 0]
        (fun h : ℂ => h ^ 2) := by
      refine IsBigO.of_bound K ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with h hh
      have hh' : ‖h‖ ≤ r₀ := by
        rw [Metric.mem_ball, dist_zero_right] at hh
        exact hh.le
      simpa [norm_pow] using hrem h hh'
    exact hbig.trans_isLittleO (isLittleO_pow_id (by norm_num))
  have hG : HasDerivAt (fun t => NormedSpace.exp (W 0) * NormedSpace.exp (W t - W 0))
      (NormedSpace.exp (W 0) * W₁) 0 := by
    have h := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Algebra d)).comp_hasDerivAt_of_eq
      (x := (0 : ℂ)) hDW (by simp)
    simp only [ContinuousLinearMap.one_apply] at h
    exact h.const_mul _
  -- derivative of the left-hand side
  have hF : HasDerivAt (fun t : ℂ => externalCovarianceFunctional C (NormedSpace.exp (Za + t • Zb)))
      (externalCovarianceFunctional C (NormedSpace.exp Za * Zb)) 0 := by
    have hcab : Commute Za Zb :=
      Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
        ((hcomm i j).smul_left _).smul_right _
    have he (t : ℂ) : NormedSpace.exp (Za + t • Zb) = NormedSpace.exp Za * NormedSpace.exp (t • Zb) :=
      NormedSpace.exp_add_of_commute (hcab.smul_right t)
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) Zb (0 : ℂ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    have h2 := (h1.const_mul (NormedSpace.exp Za))
    have h3 := (firstSourceGaussianContinuous (d := d) C).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h2
    simp only [Function.comp_def, firstSourceGaussianContinuous_apply] at h3
    simpa only [he] using h3
  have hev : (fun t : ℂ => externalCovarianceFunctional C (NormedSpace.exp (Za + t • Zb))) =ᶠ[𝓝 0]
      (fun t => NormedSpace.exp (W 0) * NormedSpace.exp (W t - W 0)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with t ht
    have ht' : ‖t‖ ≤ r₀ := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      exact ht.le
    rw [hexpW t ht', ← NormedSpace.exp_add_of_commute, add_sub_cancel]
    exact commute_of_odd_coord_eq_zero _ _ (hodd 0 h0)
  have huniq := hF.unique (hG.congr_of_eventuallyEq hev)
  have hZ0 : externalCovarianceFunctional C (NormedSpace.exp Za) = NormedSpace.exp (W 0) := by
    simpa using hexpW 0 h0
  have hcomm' : Commute Zb (NormedSpace.exp Za) :=
    (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
        ((hcomm i j).smul_left _).smul_right _).exp_right
  rw [hcomm'.eq, huniq, hZ0]

end

end TiltedIsing.Impl.Transfer
