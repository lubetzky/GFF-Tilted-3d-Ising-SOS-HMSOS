-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryMass
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedWickSum
public import TiltedIsing.Impl.Reference.PlaneUntrimmedMass
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import TiltedIsing.Impl.Reference.PlaneTrimMassSummability
import Mathlib.Tactic

/-! # Absolute summability of the untrimmed ordinary plane symbols at a prescribed ratio -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

section Seed

variable {r : ℕ} {fb : Fin (r + 1) → ℕ} {colb : ∀ v, Fin (fb v) → Bool × Bool}

/-- With the degree factors the physical seed factors, the plane term is the physical seed factor
of the retained degree times the output term of the plane rows, divided by `factor`. -/
theorem planeTermAtRatio_seed (D : AdaptedInfraredCutoffData) (ratio : ℂ) (j : ℕ)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (K : NativePositionRetainedSubset fb colb) (hdeg : K.degree = m + 2) :
    planeTermAtRatio D ratio j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) colb Ub dirb α u root factor
        K =
      (packet7C3SeedPhysicalFactor D K.degree : ℂ) * planeOutputTerm D K.colors
        (planeHistoryRowSumAtRatio D ratio j K.occurrences K.pick root
          (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb
          (noSource r) (.inl ⟨0, K.degree_pos⟩) Ub factor)
        (K.directions dirb) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
        factor := by
  have hs : (0 : ℝ) < packet7InitialRadius D / 2 := packet7C3PositionScale_pos D
  have hsq : (packet7C3Parameters D).sqrtDisc ≠ 0 := packet7C3_sqrtDisc_ne_zero D
  have hC : ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
      ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
        K.pairs) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (div_ne_zero ?_ ?_))
    · exact_mod_cast (pow_pos hs 2).ne'
    · exact_mod_cast hsq
    · exact_mod_cast hs.ne'
  unfold planeTermAtRatio
  rw [dite_eq_left hdeg, prod_packet7C3SeedPhysicalFactor_complex D fb K.degree K.pairs (sum_fb_eq K)]
  generalize ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
    ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
      K.pairs))) = C at hC ⊢
  rw [mul_assoc, mul_comm C, ← mul_assoc, mul_div_mul_right _ _ hC]

end Seed

private theorem prescribedOutputTerm_real_smul (D : AdaptedInfraredCutoffData) {n : ℕ}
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
theorem planeTermAtRatio_factorial_eq_ordinaryCoefficient_symbol
    (D : AdaptedInfraredCutoffData) (ratio : ℂ) (j : ℕ) {r m : ℕ}
    {f : Fin (r + 1) → ℕ} {col : ∀ v, Fin (f v) → Bool × Bool}
    (K : NativePositionRetainedSubset f col) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ) :
    ((Nat.factorial (r + 1) : ℂ)⁻¹) *
      planeTermAtRatio D ratio j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) col U dirs α u 0 1 K =
    if h : K.degree = m + 2 then
      (packet7C3SeedPhysicalFactor D (m + 2) : ℂ) *
        planeOutputTerm D K.colors
          (K.coefficient (nativePositionShellGeometryPAtRatio D j ratio) 0 dirs (noSource r) U
            (fun _ => 1) ((r + 1 : ℕ) : ℂ)⁻¹)
          (K.directions dirs) (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
    else 0 := by
  by_cases h : K.degree = m + 2
  · rw [dite_eq_left h, planeTermAtRatio_seed D ratio j U dirs α u 0 1 one_ne_zero K h,
      div_one, nativePositionOrdinaryCoefficient_eq_historyRowSum_atRatio]
    have hreal : (((Nat.factorial (r + 1) : ℝ)⁻¹ : ℝ) : ℂ) =
        (Nat.factorial (r + 1) : ℂ)⁻¹ := by push_cast; rfl
    rw [← hreal]
    change _ = (packet7C3SeedPhysicalFactor D (m + 2) : ℂ) *
      planeOutputTerm D K.colors (((Nat.factorial (r + 1) : ℝ)⁻¹) • _)
        (K.directions dirs) (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
    rw [prescribedOutputTerm_real_smul, hreal, mul_left_comm]
    congr 2
    rw [h]
  · simp [planeTermAtRatio, h]

/-- The proper Wick coefficient before the Taylor trim at the supplied ratio. -/
@[expose] noncomputable def nativePositionOrdinaryWickCoefficientAtRatio
    (D : AdaptedInfraredCutoffData) (ratio : ℂ) (j : ℕ)
    {I : Type*} {f : I → ℕ} {col : ∀ l, Fin (f l) → Bool × Bool}
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (a : NativePositionOrdinaryWickIndex f col) :
    VectorMeasure ((Fin a.2.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  a.2.val.coefficient (nativePositionShellGeometryPAtRatio D j ratio) 0
    (fun v => dirs (a.1.2 v)) (noSource a.1.1) (fun v => U (a.1.2 v))
    (fun _ => 1) ((a.1.1 + 1 : ℕ) : ℂ)⁻¹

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
theorem planeTermAtRatio_factorial_eq_wickLabelSymbol
    (D : AdaptedInfraredCutoffData) (ratio : ℂ) (j : ℕ)
    {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (x : NativePositionOrdinaryWickIndex f col) :
    ((Nat.factorial (x.1.1+1) : ℂ)⁻¹) *
      planeTermAtRatio D ratio j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
        (fun v => col (x.1.2 v)) (fun v => U (x.1.2 v))
        (fun v => dirs (x.1.2 v)) α u 0 1 x.2.val =
    (packet7C3SeedPhysicalFactor D (m+2) : ℂ) *
      planeLabelTerm D (fun a : NativePositionOrdinaryWickIndex f col => a.2.val.degree)
        (fun a => a.2.val.colors) (fun a => a.2.val.directions (fun v => dirs (a.1.2 v)))
        (nativePositionOrdinaryWickCoefficientAtRatio D ratio j dirs U) (m+2) x α u := by
  rw [planeTermAtRatio_factorial_eq_ordinaryCoefficient_symbol]
  by_cases h : x.2.val.degree = m+2
  · simpa only [planeLabelTerm, dite_eq_left h, nativePositionOrdinaryWickCoefficientAtRatio] using
      congrArg (fun a : ℂ => (packet7C3SeedPhysicalFactor D (m+2) : ℂ) * a)
        (planeOutputTerm_cast D x.2.val.colors (x.2.val.directions (fun v => dirs (x.1.2 v)))
          (nativePositionOrdinaryWickCoefficientAtRatio D ratio j dirs U x) α u h)
  · simp only [planeLabelTerm, dite_eq_right h, mul_zero]

/-- The degree-restricted size data of the untrimmed Wick coefficients supplies both
absolute summability premises of the canonical symbol theorem. -/
theorem planeWickNormAtRatio_summable_of_coefficientSize
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (ratio : ℂ) (j : ℕ) {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ) {R : ℝ} :
    let D := packet7C3SelectedChart P i
    let c := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
    let deg := fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree
    let dir := fun x : NativePositionOrdinaryWickIndex f col =>
      x.2.val.directions (fun v => dirs (x.1.2 v))
    let ν := nativePositionOrdinaryWickCoefficientAtRatio D ratio j dirs U (col := col)
    0 ≤ R →
    (∀ k, momentumNorm (D.A (u k)) ≤ R) →
    PlaneLabelSizeData D deg dir ν R →
    (∀ r : ℕ, Summable (planeWickNormAtRatio P i (fun _ => ratio) j f col dirs U c α u (r := r) 0 1)) ∧
    Summable (fun x : (Σ r : ℕ, Fin (r+1) → I) =>
      ((Nat.factorial (x.1+1) : ℝ)⁻¹) * planeWickNormAtRatio P i (fun _ => ratio) j f col dirs U c α u 0 1 x.2) := by
  classical
  intro D c deg dir ν hR hu hsize
  let rows (x : NativePositionOrdinaryWickIndex f col) := c (m+2) *
    planeLabelTerm D deg (fun x => x.2.val.colors) dir ν (m+2) x α u
  have hRow (x : NativePositionOrdinaryWickIndex f col) :
      ((Nat.factorial (x.1.1+1) : ℂ)⁻¹) *
        planeTermAtRatio D ratio j c (fun v => col (x.1.2 v)) (fun v => U (x.1.2 v))
          (fun v => dirs (x.1.2 v)) α u 0 1 x.2.val = rows x :=
    planeTermAtRatio_factorial_eq_wickLabelSymbol D ratio j f col dirs U α u x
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
      ((Nat.factorial (x.1+1) : ℝ)⁻¹) * planeWickNormAtRatio P i (fun _ => ratio) j f col dirs U c α u 0 1 x.2) := by
    convert hR' using 1
    funext x
    simp only [tsum_fintype, ← hRow, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum,
      planeWickNormAtRatio]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  refine ⟨fun r => ?_, hRsum⟩
  have hFiber := (hRsum.sigma_factor r).mul_left (Nat.factorial (r+1) : ℝ)
  have hf : (Nat.factorial (r+1) : ℝ) ≠ 0 := by positivity
  simpa only [← mul_assoc, mul_inv_cancel₀ hf, one_mul] using hFiber

end TiltedIsing.Impl.Reference.Packet7R1
