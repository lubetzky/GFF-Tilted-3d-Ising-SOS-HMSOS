-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSubsetEngineering
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import Mathlib.Tactic
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutPrice
import TiltedIsing.Impl.Reference.PositionUndividedRowBudget

/-! # Degree reserve of the properly contracted grouped unary cut -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Proper unary cuts gain the reserved inverse-square price with the
actual dependent allocation of source slots at the sole vertex. -/
theorem selectedFiniteWindowProperUnary_pretrimMass_of_allocatedInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      0 ≤ a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      ∀ {f m : ℕ} {src : Fin 1 → ℕ} (hf : 0 < f) (he : Even f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)) (U : ∀ k, VM f (src k))
        (keep : Fin m → Σ k : Fin 1, Fin (src k)), src 0 = m →
      (∀ l, (dirs l).length ≤ 2) →
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U 0).variation) < ⊤ →
      let B := NativePositionProperUnarySubset β
      let ν (K : B) := K.val.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
        0 (fun _ => dirs) keep U (fun _ => 1) 1
      nativeJetFamilyMass (fun K : B => K.val.degree) T κ a R R
        (fun K => K.val.directions (fun _ => dirs)) ν ≤ ENNReal.ofReal (16*Γ/A^2) * nativeJetMass T κ A R R dirs (U 0) := by
  obtain ⟨C,Γ,κ₀,hC,hΓ,hκ₀,hEach⟩ := selectedFiniteWindowSubset_engineeringMass_of_inputMass P
  refine ⟨Γ,κ₀,hΓ,hκ₀,?_⟩
  intro i g κ a A j L hL N D w R T hκ hc hz hside ha hA haA hGram f m src hf he β dirs U keep hSrc hd hU B ν
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂(U 0).variation
  let F := ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let S := ENNReal.ofReal (R^m / R^2)
  have hRow (K : B) : nativeJetMass T κ a R R (K.val.directions (fun _ => dirs)) (ν K) ≤
      S * (M * F) * ((Nat.card (JetKernelOneStepAssignedWickTrees
        (fun l : Fin 1 => f - (K.val.slots l).card)) : ℝ≥0∞) *
        ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)) := by
    have h := (hEach i g κ j L hL N hκ hc hz hside K.val 0 (fun _ => dirs)
      (fun _ => hd) keep U 1 a ha (fun _ => hf) (fun k => by fin_cases k; exact hU)).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.zero_add, one_nsmul, pow_one, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      enorm_one, one_mul, Nat.mul_zero, pow_zero, div_one, Nat.sub_zero] at h
    change _ ≤ (∏ k : Fin 1, ∫⁻ x,
      referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation) * _ at h
    rw [Fin.prod_univ_one] at h
    have hW : S * (ENNReal.ofReal ((a * Real.sqrt R)^K.val.degree *
        R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) * (∫⁻ x,
          referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂(ν K).variation)) =
        nativeJetMass T κ a R R (K.val.directions (fun _ => dirs)) (ν K) := by
      unfold nativeJetMass
      have hS : 0 ≤ R^m / R^2 := by positivity
      rw [← mul_assoc, ← ENNReal.ofReal_mul hS]
      congr 2
      rw [mul_pow, pow_add]
      ring
    rw [← hW]
    change _ ≤ M * (F * ((Nat.card (JetKernelOneStepAssignedWickTrees
      (fun l : Fin 1 => f - (K.val.slots l).card)) : ℝ≥0∞) *
      ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs))) at h
    exact (mul_le_mul' le_rfl h).trans_eq (by ac_rfl)
  unfold nativeJetFamilyMass
  refine (ENNReal.tsum_le_tsum hRow).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (planeUnary_reserve he a A Γ hA ha
    (zero_le_one.trans hΓ) haA hGram)).trans_eq ?_
  calc
    S * (M * F) * ENNReal.ofReal ((16*Γ/A^2)*A^f) =
        ENNReal.ofReal (16*Γ/A^2) * ((S * F * ENNReal.ofReal (A^f)) * M) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    _ = _ := by
      unfold nativeJetMass
      congr 2
      dsimp [S,F]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hSrc, pow_add]
      ring

/-- The properly contracted terms of the exact grouped arity-one cut
pay the same reserve after summing the incoming labels. -/
theorem finiteWindowGroupedProperUnaryCutMass_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      0 ≤ a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      ∀ {m : ℕ} (U : SelectedPlaneWords) (col : Fin m → Fin 3) (alloc : Fin m → Fin 1),
      let src := finiteWindowAllocationDegree alloc
      let keep := finiteWindowAllocationSlots alloc
      let V (p : SelectedScalarInputWord) (k : Fin 1) :=
        U p.1.val (src k) p.2 (fun l => col (keep.symm ⟨k,l⟩))
      (∀ p, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(V p 0).variation) < ⊤) →
      (∑' p : FiniteWindowGroupedCutIndex 0,
        let K := finiteWindowGroupedCut p.1 p.2
        if 0 < K.pairs then
          nativeJetMass T κ a R R (K.directions (fun k => selectedPlaneDirections ∘ (p.1 k).2))
            (finiteWindowGroupedCutMeasure w g j U col alloc p.1 p.2)
        else 0) ≤ ENNReal.ofReal (16*Γ/A^2) *
          ∑' p, nativeJetMass T κ A R R (selectedPlaneDirections ∘ p.2) (V p 0) := by
  obtain ⟨Γ,κ₀,hΓ,hκ₀,H⟩ := selectedFiniteWindowProperUnary_pretrimMass_of_allocatedInput P
  refine ⟨Γ,κ₀,hΓ,hκ₀,?_⟩
  intro i g κ a A j L hL N D w R T hκ hκ₀' hz hside ha hA hRes hGram
    m U col alloc src keep V hV
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) Fact.out⟩
  have hc : src 0 = m := by
    let e : {l : Fin m // alloc l = 0} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun l => ⟨l, Subsingleton.elim _ _⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  let raw (p : Fin 1 → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p) :=
    let K := finiteWindowGroupedCut p S
    if 0 < K.pairs then nativeJetMass T κ a R R (K.directions (fun k => selectedPlaneDirections ∘ (p k).2))
      (finiteWindowGroupedCutMeasure w g j U col alloc p S) else 0
  have hCut (p : Fin 1 → SelectedScalarInputWord) :
      (∑' S, raw p S) ≤ ENNReal.ofReal (16*Γ/A^2) *
        nativeJetMass T κ A R R (selectedPlaneDirections ∘ (p 0).2) (V (p 0) 0) := by
    have hp : p = fun _ => p 0 := funext fun k => congrArg p (Subsingleton.elim k 0)
    generalize hv : p 0 = v at hp ⊢
    subst p
    let β := Prod.fst ∘ v.2
    let dirs := selectedPlaneDirections ∘ v.2
    let K (S : FiniteWindowPositiveCut (r := 0) (fun _ => v)) :=
      finiteWindowGroupedCut (r := 0) (fun _ => v) S
    let Z := V v
    let B := NativePositionProperUnarySubset β
    let cost (S : B) := nativeJetMass T κ a R R (S.val.directions (fun _ => dirs))
      (S.val.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
        0 (fun _ => dirs) keep Z (fun _ => 1) 1)
    refine le_trans ?_ (H i g κ a A j L hL N hκ hκ₀' hz hside ha hA hRes hGram
      v.1.property.2 v.1.property.1 β dirs Z keep hc (fun l => selectedPlaneDirections_length_le_two (v.2 l)) (hV v))
    let I := {S : FiniteWindowPositiveCut (r := 0) (fun _ => v) // 0 < (K S).pairs}
    let F (x : I) : B := ⟨K x.val,x.property⟩
    have hF : Function.Injective F := fun _ _ h => Subtype.ext
      (nativePositionRetainedSubsetOfSlots_injective (fun _ : Fin 1 => v.1.property.1)
        (fun _ => β) (congrArg Subtype.val h))
    have he (S : I) : raw (fun _ => v) S.val = cost (F S) := by
      change (if 0 < (K S.val).pairs then _ else _) = _
      rw [if_pos S.property]
      dsimp only [raw, finiteWindowGroupedCutMeasure, cost, F, K, β, dirs, Z, V]
      simp only [Nat.cast_zero, zero_add, inv_one, w, src, keep]
    have hRestrict : (∑' S, raw (fun _ => v) S) = ∑' S : I, raw (fun _ => v) S.val := by
      symm
      apply tsum_subtype_eq_of_support_subset
      intro S hS
      change 0 < (K S).pairs
      by_contra hn
      have hz : raw (fun _ => v) S = 0 := if_neg hn
      exact hS hz
    rw [hRestrict]
    simp_rw [he]
    exact ENNReal.tsum_comp_le_tsum_of_injective hF cost
  change (∑' p : FiniteWindowGroupedCutIndex 0, raw p.1 p.2) ≤ _
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  let e : (Fin 1 → SelectedScalarInputWord) ≃ SelectedScalarInputWord :=
    { toFun := fun p => p 0
      invFun := fun p _ => p
      left_inv := fun p => funext fun k => congrArg p (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  exact (ENNReal.tsum_le_tsum hCut).trans_eq (e.tsum_eq (fun p => ENNReal.ofReal (16*Γ/A^2) *
    nativeJetMass T κ A R R (selectedPlaneDirections ∘ p.2) (V p 0)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
