-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.GMT17PrintedDressedLine
public import TiltedIsing.External.Defs.GMT17PrintedContractFastWords
public import TiltedIsing.External.Defs.GMT17PrintedBareFieldAt
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedConnectedPfaffian
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldQuadraticRemainder
public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedFields
public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalReflection
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import TiltedIsing.Impl.Reference.GMT17NativePlaneSampling
import TiltedIsing.Impl.Reference.GMT17NativeHorizontalTrajectory
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic

/-! # Conjugate reflection of the printed line on prescribed histories -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter GMT17Native
open scoped Topology

/-- The horizontal conjugate reflection of GMT17 (B.1) preserves
the printed dressed line with real prescribed ratio. The identity
holds on the top and every inner shell. -/
theorem dressedLine_reflectY_star (j : ℕ) {z : ℝ} (hz : |z| < 1) (a b : Leg) :
    dressedLine j z (reflectY a.1, a.2) (reflectY b.1, b.2) =
      star (dressedLine j z a b) := by
  have hz' : ‖(z : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := continuous_star.continuousAt.tendsto.comp
    (finiteCovariance_tendsto_plane j hz' a b)
  refine tendsto_nhds_unique (finiteCovariance_tendsto_plane j hz' _ _) (h.congr fun n => ?_)
  simpa only [Complex.star_def, Complex.conj_ofReal, Function.comp_apply] using
    (finiteCovariance_reflectY_star n j (z : ℂ) a b).symm

/-- Horizontal reflection and conjugation on a grouped printed field.
The signs are those of GMT17 (B.1). -/
@[expose] noncomputable def printedHorizontalField : PlaneField →ₛₗ[starRingEnd ℂ] PlaneField :=
  Finsupp.lsum ℂ fun a =>
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (horizontalFieldSign a.2 • planeFieldAt (reflectY a.1, a.2))).comp
      (starRingEnd ℂ).toSemilinearMap

private theorem printedHorizontalField_single (a : Leg) (v : ℂ) :
    printedHorizontalField (Finsupp.single a v) =
      (star v * horizontalFieldSign a.2) • planeFieldAt (reflectY a.1, a.2) := by
  rw [printedHorizontalField, Finsupp.lsum_single]
  change star v • (horizontalFieldSign a.2 • planeFieldAt (reflectY a.1, a.2)) = _
  rw [smul_smul]

/-- The horizontal reflection of a single Majorana field. -/
theorem printedHorizontalField_at (x : Position) (γ : Fin 4) :
    printedHorizontalField (planeFieldAt (x, γ)) =
      horizontalFieldSign γ • planeFieldAt (reflectY x, γ) := by
  simp only [planeFieldAt, printedHorizontalField_single, star_one, one_mul]

/-- The phased bare field reflects as an original lattice field. -/
theorem printedHorizontalField_bareFieldAt (x : Position) :
    printedHorizontalField (bareFieldAt x) = bareFieldAt (reflectY x) := by
  unfold bareFieldAt
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smulₛₗ, planeFieldAt, printedHorizontalField_single]
  have h : star (fermiPrefactor c) * horizontalFieldSign c = fermiPrefactor c := by
    fin_cases c <;> norm_num [fermiPrefactor, horizontalFieldSign, Complex.star_def]
  change star (fermiPrefactor c * fermiPhase c x) •
    ((star (1 : ℂ) * horizontalFieldSign c) • planeFieldAt (reflectY x, c)) = _
  rw [star_one, one_mul, smul_smul, star_mul, fermiPhase_star, fermiPhase_reflectY]
  have h' : fermiPhase c x * star (fermiPrefactor c) * horizontalFieldSign c =
      fermiPrefactor c * fermiPhase c x := by
    rw [show fermiPhase c x * star (fermiPrefactor c) * horizontalFieldSign c =
      (star (fermiPrefactor c) * horizontalFieldSign c) * fermiPhase c x by ring, h]
  rw [h']

/-- Reflection commutes with one oriented pairing of two actual grouped
field occurrences. The two field signs cancel on every diagonal line. -/
theorem printedHorizontalField_covariance (j : ℕ) {z : ℝ} (hz : |z| < 1)
    (F G : PlaneField) :
    planeFieldCovariance (dressedLine j z) (printedHorizontalField F) (printedHorizontalField G) =
      star (planeFieldCovariance (dressedLine j z) F G) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F F' hF hF' => simp only [map_add, LinearMap.add_apply, star_add, hF, hF']
  | single a u =>
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add G G' hG hG' => simp only [map_add, star_add, hG, hG']
    | single b v =>
      have pair (a b : Leg) (u v : ℂ) :
          planeFieldCovariance (dressedLine j z) (Finsupp.single a u) (Finsupp.single b v) =
            u * v * dressedLine j z a b := by
        simp only [planeFieldCovariance, Finsupp.linearCombination_single, LinearMap.smul_apply,
          smul_eq_mul, mul_assoc]
      simp only [printedHorizontalField_single, map_smul, LinearMap.smul_apply, smul_eq_mul,
        planeFieldCovariance_at, dressedLine_reflectY_star j hz, pair, star_mul]
      by_cases h : a.2 = b.2
      · rw [← h]
        linear_combination (star u * star v * star (dressedLine j z a b)) *
          horizontalFieldSign_sq a.2
      · simp [dressedLine, planeCovariance, h]

private theorem printed_planePfaffian_star {α : Type*} (g : α → α → ℂ)
    (fuel : ℕ) (fast : List α) :
    planePfaffian (fun a b => star (g a b)) fuel fast = star (planePfaffian g fuel fast) := by
  induction fuel generalizing fast with
  | zero => cases fast <;> simp [planePfaffian]
  | succ fuel ih =>
    cases fast with
    | nil => simp [planePfaffian]
    | cons a tail =>
      simp only [planePfaffian, star_sum, star_mul, star_pow, star_neg, star_one, ih]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The connected signed Pfaffian transforms under the horizontal
reflection with the same partition mask and slot order. -/
theorem printedHorizontalField_connectedPfaffian (j : ℕ) {z : ℝ} (hz : |z| < 1)
    {s : ℕ} {α : Type*} (vertex : α → Fin s) (fast : List α) (F : α → PlaneField) :
    planeGroupedConnectedPfaffian (dressedLine j z) vertex fast (printedHorizontalField ∘ F) =
      star (planeGroupedConnectedPfaffian (dressedLine j z) vertex fast F) := by
  classical
  simp only [planeGroupedConnectedPfaffian, star_sum, star_mul, star_pow, star_neg,
    star_one, star_natCast, Function.comp_apply, printedHorizontalField_covariance j hz]
  apply Finset.sum_congr rfl
  intro P _
  rw [← printed_planePfaffian_star]
  have h (a b : α) :
      (if P.part (vertex a) = P.part (vertex b)
        then star (planeFieldCovariance (dressedLine j z) (F a) (F b)) else 0) =
      star (if P.part (vertex a) = P.part (vertex b)
        then planeFieldCovariance (dressedLine j z) (F a) (F b) else 0) := by
    split_ifs <;> simp
  simp_rw [h]
  ring

private theorem printedHorizontalField_gradient (x e : Position) (γ : Fin 4) :
    printedHorizontalField (planeFieldGradient x e γ) =
      horizontalFieldSign γ • planeFieldGradient (reflectY x) (reflectY e) γ := by
  simp only [planeFieldGradient, planeFieldDifference, map_smulₛₗ, map_sub,
    printedHorizontalField_at, reflectY_add, reflectY_sub_position, starRingEnd_apply,
    star_div₀, star_one, star_ofNat, ← smul_sub]
  exact smul_comm _ _ _

/-- The signed quadratic remainder reflects before contraction.
The vertical displacement and the reflected vertical gradient both
reverse sign. -/
theorem printedHorizontalField_quadraticRemainder (x y : Position) (γ : Fin 4) :
    printedHorizontalField (planeFieldQuadraticRemainder x y γ) =
      horizontalFieldSign γ • planeFieldQuadraticRemainder (reflectY x) (reflectY y) γ := by
  have he₁ : reflectY e₁ = e₁ := rfl
  have he₂ : reflectY e₂ = -e₂ := rfl
  have hgrad : planeFieldGradient (reflectY x) (-e₂) γ =
      -planeFieldGradient (reflectY x) e₂ γ := by
    simp only [planeFieldGradient, planeFieldDifference, sub_eq_add_neg, neg_neg]
    module
  have hx : ((reflectY y - reflectY x).1 : ℂ) = ((y - x).1 : ℂ) := rfl
  have hy : ((reflectY y - reflectY x).2 : ℂ) = -((y - x).2 : ℂ) := by
    simp [reflectY]
    ring
  simp only [planeFieldQuadraticRemainder, planeFieldJet, map_sub, map_add, map_smulₛₗ,
    printedHorizontalField_at, printedHorizontalField_gradient, he₁, he₂, hgrad,
    starRingEnd_apply, star_intCast, smul_sub, smul_add, hx, hy, smul_neg]
  module

/-- Conjugate the coefficient and reflect each grouped field of an
ordered monomial, preserving its external slot order. -/
@[expose] noncomputable def printedHorizontalWord (M : Σ d : ℕ, PlaneGroupedMonomial d) :
    Σ d : ℕ, PlaneGroupedMonomial d :=
  ⟨M.1, ⟨star M.2.weight, printedHorizontalField ∘ M.2.field⟩⟩

/-- A signed fast contraction commutes with reflection on the
original selected child words. The external shuffle sign and branch
factorial are real. -/
theorem printedHorizontalWord_contractFastWords (j : ℕ) {z : ℝ} (hz : |z| < 1)
    {s : ℕ} (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) :
    contractFastWords j z (fun i => printedHorizontalWord (M i)) =
      (contractFastWords j z M).map printedHorizontalWord := by
  classical
  simp only [contractFastWords, List.map_flatMap, List.map_filterMap]
  congr 1
  funext d
  congr 1
  funext e
  let D : PlaneWickDatum (s + 1) d.val := ⟨fun i => (M i).1, e, fun _ => (0, 0)⟩
  let F : PlaneSlot D.degree → PlaneField := fun b => (M b.1).2.field b.2
  let fast := planeInternalSlots D
  let N := ((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D
  let C (G : PlaneSlot D.degree → PlaneField) :=
    planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst fast G
  change (if fast.isEmpty then none else some
      (⟨d.val, ⟨N * C (printedHorizontalField ∘ F) * (∏ i, star (M i).2.weight),
        printedHorizontalField ∘ F ∘ e⟩⟩ : Σ k : ℕ, PlaneGroupedMonomial k)) =
    (if fast.isEmpty then none else some
      (⟨d.val, ⟨N * C F * (∏ i, (M i).2.weight), F ∘ e⟩⟩ :
        Σ k : ℕ, PlaneGroupedMonomial k)).map printedHorizontalWord
  have hN : star N = N := by
    simp only [N, planeExternalSign, star_mul, star_inv₀, star_natCast,
      star_pow, star_neg, star_one, mul_comm]
  have hC : C (printedHorizontalField ∘ F) = star (C F) :=
    printedHorizontalField_connectedPfaffian j hz Sigma.fst fast F
  split_ifs
  · rfl
  · simp only [Option.map_some, printedHorizontalWord, star_mul, star_prod, hN, hC]
    congr 2
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
