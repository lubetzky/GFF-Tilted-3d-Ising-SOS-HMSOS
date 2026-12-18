-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedMass
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import TiltedIsing.Impl.Reference.PlaneTrimMassSummability
import Mathlib.Tactic

/-! # Absolute summability of the untrimmed ordinary plane symbols -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem planeOutputTerm_cast (D : AdaptedInfraredCutoffData) {n N : ℕ}
    (col : Fin n → Bool × Bool) (dirs : Fin n → List (Fin 2))
    (ν : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (α : Fin N → Fin 4) (u : Fin N → ℝ × ℝ) (h : n = N) :
    planeOutputTerm D col ν dirs (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k)) =
      ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
        planeColourLeaf (r := 0) (f := fun _ => n) (v := 0) D col ν dirs
          (fun k => α (π (Fin.cast h k))) (fun k => u (π (Fin.cast h k))) := by
  subst N
  rfl

/-- The physical symbol of an untrimmed Wick coefficient agrees with the corresponding
factorial-weighted term of the grouped expansion. -/
theorem planeTerm_factorial_eq_wickLabelSymbol
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (x : NativePositionOrdinaryWickIndex f col) :
    ((Nat.factorial (x.1.1+1) : ℂ)⁻¹) *
      planeTerm D g j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
        (fun v => col (x.1.2 v)) (fun v => U (x.1.2 v))
        (fun v => dirs (x.1.2 v)) α u 0 1 x.2.val =
    (packet7C3SeedPhysicalFactor D (m+2) : ℂ) *
      planeLabelTerm D (fun a : NativePositionOrdinaryWickIndex f col => a.2.val.degree)
        (fun a => a.2.val.colors) (fun a => a.2.val.directions (fun v => dirs (a.1.2 v)))
        (nativePositionOrdinaryWickCoefficient D g j dirs U) (m+2) x α u := by
  rw [planeTerm_factorial_eq_ordinaryCoefficient_symbol]
  by_cases h : x.2.val.degree = m+2
  · simpa only [planeLabelTerm, dite_eq_left h, nativePositionOrdinaryWickCoefficient] using
      congrArg (fun a : ℂ => (packet7C3SeedPhysicalFactor D (m+2) : ℂ) * a)
        (planeOutputTerm_cast D x.2.val.colors (x.2.val.directions (fun v => dirs (x.1.2 v)))
          (nativePositionOrdinaryWickCoefficient D g j dirs U x) α u h)
  · simp only [planeLabelTerm, dite_eq_right h, mul_zero]

/-- The degree-restricted size data of the untrimmed Wick coefficients supplies both
absolute summability premises of the canonical symbol theorem. -/
theorem planeWickNorm_summable_of_coefficientSize
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ) {R : ℝ} :
    let D := packet7C3SelectedChart P i
    let c := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
    let deg := fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree
    let dir := fun x : NativePositionOrdinaryWickIndex f col =>
      x.2.val.directions (fun v => dirs (x.1.2 v))
    let ν := nativePositionOrdinaryWickCoefficient D g j dirs U (col := col)
    0 ≤ R →
    (∀ k, momentumNorm (D.A (u k)) ≤ R) →
    PlaneLabelSizeData D deg dir ν R →
    (∀ r : ℕ, Summable (planeWickNorm P i j f col dirs U g c α u (r := r) 0 1)) ∧
    Summable (fun x : (Σ r : ℕ, Fin (r+1) → I) =>
      ((Nat.factorial (x.1+1) : ℝ)⁻¹) * planeWickNorm P i j f col dirs U g c α u 0 1 x.2) := by
  classical
  intro D c deg dir ν hR hu hsize
  let rows (x : NativePositionOrdinaryWickIndex f col) := c (m+2) *
    planeLabelTerm D deg (fun x => x.2.val.colors) dir ν (m+2) x α u
  have hRow (x : NativePositionOrdinaryWickIndex f col) :
      ((Nat.factorial (x.1.1+1) : ℂ)⁻¹) *
        planeTerm D g j c (fun v => col (x.1.2 v)) (fun v => U (x.1.2 v))
          (fun v => dirs (x.1.2 v)) α u 0 1 x.2.val = rows x :=
    planeTerm_factorial_eq_wickLabelSymbol D g j f col dirs U α u x
  letI : ∀ x, IsFiniteMeasure (ν x).variation := hsize.1
  have hAbs : Summable (fun x => ‖rows x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
      ((hsize.2 (m+2)).mul_left (‖c (m+2)‖ * ((m+2).factorial : ℝ)))
    dsimp only [rows]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_planeLabelTerm_le D deg _ dir ν (m+2) x α u hR hu)
      (norm_nonneg _)
  have hR' := ((summable_sigma_of_nonneg (fun x => norm_nonneg (rows x))).mp hAbs).2
  have hRsum : Summable (fun x : (Σ r : ℕ, Fin (r+1) → I) =>
      ((Nat.factorial (x.1+1) : ℝ)⁻¹) * planeWickNorm P i j f col dirs U g c α u 0 1 x.2) := by
    convert hR' using 1
    funext x
    simp only [tsum_fintype, ← hRow, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum,
      planeWickNorm]
    rfl
  refine ⟨fun r => ?_, hRsum⟩
  have hFiber := (hRsum.sigma_factor r).mul_left (Nat.factorial (r+1) : ℝ)
  have hf : (Nat.factorial (r+1) : ℝ) ≠ 0 := by positivity
  simpa only [← mul_assoc, mul_inv_cancel₀ hf, one_mul] using hFiber

end TiltedIsing.Impl.Reference.Packet7R1
