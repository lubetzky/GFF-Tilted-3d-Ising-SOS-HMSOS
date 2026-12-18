-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSubsets
public import TiltedIsing.Impl.Reference.LatticeMixedCoefficients
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Weighted torus variation on the shared Wick subsets -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann TwoBlock

/-- Each shared torus subset has finite variation and the assigned
Wick-tree budget. For a signed difference the same budget charges a
single changed input at a time. -/
theorem selectedPositionTorusRetainedSubset_weightedMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ),
        let T := (packet7InitialRadius D / 2) * L
        let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
        let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
        let kCon := (∑ h, (d h).length) + ∑ h, (e h).length
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let C := (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
          (‖factor‖ₑ * ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r)) *
            ENNReal.ofReal ((2*R)^kCon))
        let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
        let M (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
        let Wout (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
          referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)
        let row := fun U : Inputs =>
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          IsFiniteMeasure (row U).variation ∧
          (∫⁻ z, Wout z ∂(row U).variation) ≤ (∏ k, M k (U k)) * C) ∧
        (∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
          (∫⁻ z, Wout z ∂(row U - row V).variation) ≤
            (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * C) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap r m f src β K root dirs hDirs hEven
    keepSource inputScale orderFactor T d e kCon factor C Inputs M Wout row
  let n := K.degree
  let u : Finset (Fin (2*n)) := Finset.univ.map ⟨Fin.castLE (by omega : n ≤ 2*n), Fin.castLE_injective _⟩
  have hu : u.card = n := by simp [u]
  let exterior := fun i : Fin n => Pi.basisFun ℂ (Fin (2*n)) (u.orderEmbOfFin hu i)
  have hUnit : (monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ K.degree exterior) = 1 := by
    have hWord : monomialBasis n u = ExteriorAlgebra.ιMulti ℂ n exterior := by
      change (Pi.basisFun ℂ (Fin (2*n))).ExteriorAlgebra u = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*n))) hu,
        ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    rw [← hWord, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let stepRow (H : Hist) (U : Inputs) := nativePositionPlacedHistoryRow
    (nativePositionShellGeometryT D g j L) A K.pick H root χ ψ dirs keepSource anchor U factor
  let cost := ‖factor‖ₑ * ENNReal.ofReal (B/R)^r *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r)) * ENNReal.ofReal ((2*R)^kCon)
  have hRow (H : Hist) :
      (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
        IsFiniteMeasure (stepRow H U).variation ∧
        (∫⁻ z, Wout z ∂(stepRow H U).variation) ≤ (∏ k, M k (U k)) * cost) ∧
      (∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
        (∫⁻ z, Wout z ∂(stepRow H U - stepRow H V).variation) ≤
          (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * cost) := by
    obtain ⟨coeff, hCoeff, hMass, hDiff⟩ := hBound i g j hz hL κ hκ hcap
      A exterior u K.pick χ ψ keepSource anchor dirs hDirs rfl rfl H hEven K.degree_even root
    have hFactor (U : Inputs) : stepRow H U = factor • coeff U := by
      rw [hCoeff U, hUnit]
      exact nativePositionPlacedHistoryRow_factor _ _ _ _ _ _ _ _ _ _ _ _
    have hCost (a : ℝ≥0∞) :
        ‖factor‖ₑ * (a * (‖(1 : ℂ)‖ₑ * (ENNReal.ofReal (B/R)^r *
          ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r)) * ENNReal.ofReal ((2*R)^kCon)))) =
          a * cost := by
      rw [enorm_one, one_mul]
      unfold cost
      ac_rfl
    constructor
    · intro U _
      have h := hMass U
      have : IsFiniteMeasure (coeff U).variation := h.1
      rw [hFactor U, VectorMeasure.variation_smul]
      refine ⟨?_, ?_⟩
      · constructor
        rw [Measure.smul_apply, ENNReal.smul_def]
        exact ENNReal.mul_lt_top (enorm_lt_top (x := factor)) (measure_lt_top _ _)
      · rw [lintegral_smul_measure, ENNReal.smul_def]
        refine (mul_le_mul' le_rfl ?_).trans_eq (hCost _)
        simpa only [hUnit, Wout, M, T, D, R, kCon, d, e] using h.2.1
    · intro U V _ _
      rw [hFactor U, hFactor V, ← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure,
        ENNReal.smul_def]
      refine (mul_le_mul' le_rfl ?_).trans_eq (hCost _)
      simpa only [hUnit, Wout, M, T, D, R, kCon, d, e] using hDiff U V
  have hCapacity (l : Fin (r+1)) :
      Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
        Sum.elim A.blackVertex A.whiteVertex v = l} = f l-(K.slots l).card := by
    let p := Classical.choice (centeredProjected_placement_exists K.slots)
    rw [← p.property.2]
    exact referenceUV_torusPlaced_capacity β p.val K.balanced l
  have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
  rw [funext hCapacity] at hCard
  have hSum (ν : Hist → VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ)
      (a : ℝ≥0∞) (hν : ∀ H, (∫⁻ z, Wout z ∂(ν H).variation) ≤ a * cost) :
      (∫⁻ z, Wout z ∂(∑ H, ν H).variation) ≤ a * C := by
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ ν Wout).trans ?_
    calc
      _ ≤ ∑ H : Hist, a * cost := Finset.sum_le_sum fun H _ => hν H
      _ = a * ((Fintype.card Hist : ℝ≥0∞) * cost) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ac_rfl
      _ ≤ _ := by
        unfold C Hist
        rw [← Nat.card_eq_fintype_card]
        exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)
  constructor
  · intro U _
    change IsFiniteMeasure (∑ H : Hist, stepRow H U).variation ∧
      (∫⁻ z, Wout z ∂(∑ H : Hist, stepRow H U).variation) ≤ _
    have (H : Hist) : IsFiniteMeasure (stepRow H U).variation := ((hRow H).1 U).1
    exact ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _),
      hSum _ _ (fun H => ((hRow H).1 U).2)⟩
  · intro U V _ _
    change (∫⁻ z, Wout z ∂((∑ H : Hist, stepRow H U) - ∑ H : Hist, stepRow H V).variation) ≤ _
    rw [← Finset.sum_sub_distrib]
    exact hSum _ _ (fun H => (hRow H).2 U V)

end TiltedIsing.Impl.Reference.Packet7R1
