-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
import TiltedIsing.Impl.RG.ForestFormulaPositivity
import all TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Signed unary Wick determinants at fixed square-chart weights -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The single-vertex Gram determinant has no spanning-tree edges.
The derivative order is charged at the incoming radius. At most two labels
per contracted endpoint absorb the endpoint factor of two into the fixed
Gram constant, independently of the number of outgoing legs. -/
theorem norm_nativeSquareUnaryDet_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
    (d e : Fin q → List (Fin 2)) (hd : ∀ i, (d i).length ≤ 2) (he : ∀ i, (e i).length ≤ 2) :
    let C := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
    let r := ((2 : ℝ)^j)⁻¹
    let t := (∑ i, (d i).length) + ∑ i, (e i).length
    ‖C.det‖ ≤ (16*(384/Real.pi^2))^q * r^(q+t) := by
  intro C r t
  classical
  let S : Finset (ForestPair (Fin 1)) := ∅
  let param : S → ℝ := fun _ => 0
  have hLen : S.toList.length = 0 := by simp [S]
  let H : ContractionHistory q S.toList.length := hLen.symm ▸
    (show ContractionHistory q 0 from Unit.unit)
  let F := finCongr (show q - S.toList.length = q by rw [hLen, Nat.sub_zero])
  have hSlots {k : ℕ} (hk : k = 0) (J : ContractionHistory q k) (i : Fin (q-k)) :
      (contractionResidualBlack J i).val = i.val ∧
        (contractionResidualWhite J i).val = i.val := by
    subst k
    exact ⟨rfl,rfl⟩
  have hB (i : Fin (q-S.toList.length)) : contractionResidualBlack H i = F i :=
    Fin.ext (hSlots hLen H i).1
  have hW (i : Fin (q-S.toList.length)) : contractionResidualWhite H i = F i :=
    Fin.ext (hSlots hLen H i).2
  have hMat : wickResidualMatrix S (fun _ => 0) (fun _ => 0) C param H = C.submatrix F F := by
    ext i k
    have hOne (G : SimpleGraph (Fin 1)) (p : Sym2 (Fin 1) → ℝ) :
        forestInterpolation G p 0 0 = 1 := by
      simp [forestInterpolation, forestThresholdMatrix]
    simp only [wickResidualMatrix, hOne, Complex.ofReal_one, one_mul, Matrix.submatrix_apply, hB, hW]
  have hGram := norm_nativeOrdinaryLabelled_residualDet_le D g j hL hz χ ψ u v d e
    S (fun _ => 0) (fun _ => 0) param H
  have h : ‖C.det‖ ≤ ((384/Real.pi^2)*r)^q * (2*r)^t := by
    dsimp only at hGram
    change ‖(wickResidualMatrix S (fun _ => 0) (fun _ => 0) C param H).det‖ ≤ _ at hGram
    rw [hMat, Matrix.det_submatrix_equiv_self] at hGram
    simp only [hB, hW] at hGram
    rw [Fintype.sum_equiv F _ (fun i => (d i).length) (fun _ => rfl),
      Fintype.sum_equiv F _ (fun i => (e i).length) (fun _ => rfl), hLen, Nat.sub_zero] at hGram
    exact hGram
  have hd' : (∑ i, (d i).length) ≤ q*2 := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun i _ => hd i)
  have he' : (∑ i, (e i).length) ≤ q*2 := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun i _ => he i)
  have ht : t ≤ 4*q := by dsimp [t]; omega
  have h2 : (2 : ℝ)^t ≤ 16^q := by
    calc
      _ ≤ (2 : ℝ)^(4*q) := pow_le_pow_right₀ (by norm_num) ht
      _ = _ := by rw [pow_mul]; norm_num
  refine h.trans ?_
  rw [mul_pow ((384 / Real.pi^2) : ℝ) r, mul_pow (2 : ℝ) r,
    mul_pow (16 : ℝ), pow_add r q t]
  have hpos : 0 ≤ (((384/Real.pi^2)^q : ℝ) * r^q * r^t) := by dsimp [r]; positivity
  calc
    _ = 2^t * (((384/Real.pi^2)^q : ℝ) * r^q * r^t) := by ac_rfl
    _ ≤ 16^q * (((384/Real.pi^2)^q : ℝ) * r^q * r^t) :=
      mul_le_mul_of_nonneg_right h2 hpos
    _ = _ := by ac_rfl

/-- The signed covariance determinant for any prescribed pair of contracted
enumerations defines an integrable native Wick density on each finite input
measure. Both incoming families can use this same function, acting on their
difference before variation. -/
theorem nativeSquareUnaryDensity_integrable_and_le
    {f m q : ℕ} (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {L : ℝ} (hL : 0 < L) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (black white : Fin q → Fin f) (χ ψ : Fin q → Bool)
    (d e : Fin q → List (Fin 2)) (hd : ∀ i, (d i).length ≤ 2) (he : ∀ i, (e i).length ≤ 2)
    (sign : ℂ) :
    let X := (Fin f ⊕ Fin m) → ℝ × ℝ
    let density (x : X) := sign * (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (fun i => x (.inl (black i))) (fun i => x (.inl (white i))) d e).det
    let r := ((2 : ℝ)^j)⁻¹
    let t := (∑ i, (d i).length) + ∑ i, (e i).length
    (∀ x, ‖density x‖ ≤ ‖sign‖ * ((16*(384/Real.pi^2))^q * r^(q+t))) ∧
    ∀ (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation], U.Integrable density := by
  intro X density r t
  have hBound (x : X) : ‖density x‖ ≤ ‖sign‖ * ((16*(384/Real.pi^2))^q * r^(q+t)) := by
    dsimp only [density]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_nativeSquareUnaryDet_le D g j hL hz χ ψ _ _ d e hd he)
      (norm_nonneg _)
  refine ⟨hBound, ?_⟩
  intro U _
  have hMatrix : Continuous (fun x : X => nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (fun i => x (.inl (black i))) (fun i => x (.inl (white i))) d e) := by
    apply continuous_matrix
    intro i k
    unfold nativeOrdinaryLabelledPlacementCovariance
    dsimp only [Matrix.of_apply]
    apply continuous_finsetSum
    intro l _
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    have hB := (nativeOrdinaryOccurrenceJet_continuous c L T a (χ i,true) ((d i).map E)).comp
      (show Continuous (fun x : X => x (.inl (black i))) from continuous_apply _)
    have hW := (nativeOrdinaryOccurrenceJet_continuous c L T a (ψ k,false) ((e k).map E)).comp
      (show Continuous (fun x : X => x (.inl (white k))) from continuous_apply _)
    exact (((continuous_apply (phiIdx l false)).comp hB).mul continuous_const).mul
      ((continuous_apply (phiIdx l true)).comp hW)
  have hDensity : Continuous density := hMatrix.matrix_det.const_mul sign
  exact Integrable.of_bound hDensity.measurable.aestronglyMeasurable _
    (Filter.Eventually.of_forall hBound)

end TiltedIsing.Impl.Reference.Packet7R1
