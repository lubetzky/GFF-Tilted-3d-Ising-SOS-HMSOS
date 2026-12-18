-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedWick
import Mathlib.Tactic

/-! # Signed symbol of the untrimmed carry and Wick coefficients -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem planeOutputTerm_real_smul (D : AdaptedInfraredCutoffData) {n : ℕ}
    (col : Fin n → Bool × Bool) (dirs : Fin n → List (Fin 2))
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (t : ℝ)
    (U : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    planeOutputTerm D col (t • U) dirs α u = (t : ℂ) * planeOutputTerm D col U dirs α u := by
  unfold planeOutputTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  unfold planeColourLeaf
  split_ifs
  · unfold planeLatticeLeaf planeLeafSymbolTerm planeLeafReadout
    rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
    ring
  · simp

/-- With the physical degree weights, a single summand of the grouped Wick series is the
symbol of the corresponding untrimmed position coefficient. -/
theorem planeTerm_factorial_eq_ordinaryCoefficient_symbol
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m : ℕ}
    {f : Fin (r + 1) → ℕ} {col : ∀ v, Fin (f v) → Bool × Bool}
    (K : NativePositionRetainedSubset f col) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ) :
    ((Nat.factorial (r + 1) : ℂ)⁻¹) *
      planeTerm D g j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) col U dirs α u 0 1 K =
    if h : K.degree = m + 2 then
      (packet7C3SeedPhysicalFactor D (m + 2) : ℂ) *
        planeOutputTerm D K.colors
          (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) U
            (fun _ => 1) ((r + 1 : ℕ) : ℂ)⁻¹)
          (K.directions dirs) (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
    else 0 := by
  by_cases h : K.degree = m + 2
  · rw [dite_eq_left h, planeTerm_seed D g j U dirs α u 0 1 one_ne_zero K h,
      div_one, nativePositionOrdinaryCoefficient_eq_historyRowSum]
    have hreal : (((Nat.factorial (r + 1) : ℝ)⁻¹ : ℝ) : ℂ) =
        (Nat.factorial (r + 1) : ℂ)⁻¹ := by push_cast; rfl
    rw [← hreal]
    change _ = (packet7C3SeedPhysicalFactor D (m + 2) : ℂ) *
      planeOutputTerm D K.colors (((Nat.factorial (r + 1) : ℝ)⁻¹) • _)
        (K.directions dirs) (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
    rw [planeOutputTerm_real_smul, hreal, mul_left_comm]
    congr 2
    rw [h]
  · simp [planeTerm, h]

section Flatten

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
  (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
  (g : ℂ) (j : ℕ) {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
  (dirs : ∀ l, Fin (f l) → List (Fin 2))
  (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
  {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)

local notation "D" => packet7C3SelectedChart P i
local notation "Tuples" => (Σ r : ℕ, Fin (r + 1) → I)
local notation "Subsets" => fun x : Tuples =>
  {K : NativePositionRetainedSubset (fun v => f (Sigma.snd x v)) (fun v => col (Sigma.snd x v)) //
    0 < NativePositionRetainedSubset.pairs K}
local notation "weight" => fun n => (packet7C3SeedPhysicalFactor D n : ℂ)

/-- Flattening the grouped canonical symbol retains the actual carry rows and the
ordinary untrimmed subset coefficients, with no extra outgoing field division. -/
theorem hasSum_untrimmedOrdinarySymbol_of_groupedIntegration {value : ℂ}
    (hgroup : HasSum (Sum.elim
      (fun l : I => weight (m + 2) * planeLabelTerm D f col dirs U (m + 2) l α u)
      (fun x : Tuples => ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
        planeWickTerm P i j f col dirs U g weight α u (0 : Fin (x.1 + 1)) 1 x.2)) value)
    (habs : Summable (fun x : Tuples =>
      ((Nat.factorial (x.1 + 1) : ℝ)⁻¹) *
        planeWickNorm P i j f col dirs U g weight α u (0 : Fin (x.1 + 1)) 1 x.2)) :
    HasSum (Sum.elim
      (fun l : I => weight (m + 2) * planeLabelTerm D f col dirs U (m + 2) l α u)
      (fun a : Σ x : Tuples, Subsets x =>
        if h : a.2.val.degree = m + 2 then
          weight (m + 2) * planeOutputTerm D a.2.val.colors
            (a.2.val.coefficient (nativePositionShellGeometryP D g j) 0
              (fun v => dirs (a.1.2 v)) (noSource a.1.1) (fun v => U (a.1.2 v))
              (fun _ => 1) ((a.1.1 + 1 : ℕ) : ℂ)⁻¹)
            (a.2.val.directions (fun v => dirs (a.1.2 v)))
            (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
        else 0)) value := by
  classical
  let C (l : I) := weight (m + 2) * planeLabelTerm D f col dirs U (m + 2) l α u
  let grouped (x : Tuples) := ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
    planeWickTerm P i j f col dirs U g weight α u (0 : Fin (x.1 + 1)) 1 x.2
  let row (a : Σ x : Tuples, Subsets x) := ((Nat.factorial (a.1.1 + 1) : ℂ)⁻¹) *
    planeTerm D g j weight (fun v => col (a.1.2 v)) (fun v => U (a.1.2 v))
      (fun v => dirs (a.1.2 v)) α u 0 1 a.2.val
  have hfib (x : Tuples) : HasSum (fun k : Subsets x => row ⟨x, k⟩) (grouped x) := by
    unfold grouped planeWickTerm
    rw [Finset.mul_sum]
    exact hasSum_fintype _
  have hnorm : Summable (fun a => ‖row a‖) := by
    apply (summable_sigma_of_nonneg (fun a => norm_nonneg (row a))).2
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    have hnormFactor (r : ℕ) : ‖(Nat.factorial (r + 1) : ℂ)⁻¹‖ =
        (Nat.factorial (r + 1) : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    simpa only [row, tsum_fintype, norm_mul, hnormFactor, ← Finset.mul_sum, planeWickNorm] using habs
  have hWick := hnorm.of_norm.hasSum
  have hGrouped := hWick.sigma hfib
  have hCarry : Summable C := hgroup.summable.comp_injective Sum.inl_injective
  have hval : (∑' l, C l) + (∑' a, row a) = value :=
    (HasSum.sum (f := Sum.elim C grouped) hCarry.hasSum hGrouped).unique hgroup
  have hflat : HasSum (Sum.elim C row) value :=
    hval ▸ HasSum.sum (f := Sum.elim C row) hCarry.hasSum hWick
  refine hflat.congr_fun ?_
  rintro (l | ⟨x, K⟩)
  · rfl
  · exact (planeTerm_factorial_eq_ordinaryCoefficient_symbol D g j K.val
      (fun v => dirs (x.2 v)) (fun v => U (x.2 v)) α u).symm

end Flatten

end TiltedIsing.Impl.Reference.Packet7R1
