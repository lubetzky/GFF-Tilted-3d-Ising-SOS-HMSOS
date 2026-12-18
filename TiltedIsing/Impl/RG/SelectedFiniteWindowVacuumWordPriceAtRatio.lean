-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowVacuumExpansionAtRatio
public import TiltedIsing.Impl.RG.SelectedFiniteWindowVacuumHistoryAtRatio
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import all TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
public import TiltedIsing.Impl.Reference.NativeSuccessorMaskedOrdinary
import TiltedIsing.Impl.Reference.LabelledPairedOrders
import TiltedIsing.Impl.Reference.C3NativeCoefficientCarrier
import all TiltedIsing.Impl.Reference.NativeSuccessorAssembly
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Geometric order bound for the labelled auxiliary vacuum -/

public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A vacuum word at depth `j` has its Haar area, the factor `r^2`
for a fully contracted output, and the engineering weight of each input. -/
theorem selectedFiniteWindowVacuumLabelled_wordIntegral_scaled_le_atRatio_withGammaBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B : ℝ, 1 ≤ Γ ∧ Γ ≤ max 1 (384 / Real.pi^2) ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ) {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → 1 ≤ r * L →
        ∀ [Fact (0 < T)] (n : ℕ) (f : Fin (n+1) → ℕ)
          (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
          (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hd : ∀ i l, (dirs i l).length ≤ 2)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
        let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        let C := (packet7C3Parameters D).shellCovariance c L j z
        let X (y : Y) (i : Fin (n+1)) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
          nativeOrdinaryOccurrenceJet c L T a (β i l) ((dirs i l).map ![(1,0),(0,1)]) (y i (.inl l))
        ‖∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤
          (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ENNReal.ofReal (r^2) *
            (∏ k, ENNReal.ofReal (r^(f k/2) * r^(ordinaryJetOrder (dirs k)) / r^2) * (U k).variation Set.univ) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
              ENNReal.ofReal ((B/Γ)^n * (4 * Real.sqrt Γ)^(∑ k, f k))) := by
  classical
  obtain ⟨B, hB, hI⟩ := selectedFiniteWindowVacuumLabelledHistory_integral_le_atRatio P
  let Γ : ℝ := max 1 (384/Real.pi^2)
  have hΓ : 1 ≤ Γ := le_max_left _ _
  refine ⟨Γ, B, hΓ, le_rfl, hB, ?_⟩
  intro i z j L hL D c t T a r hz hSide _ n f β hf dirs hd U _ Y μ C X
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β k
  have hEq := finiteWindowLabelledVacuum_wordIntegral_eq_histories_atRatio D z L j β hf dirs U
  dsimp only at hEq
  rw [hEq]
  split_ifs with hb
  · let m := firstTreeRoleCount role .fastBlack
    let ext := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hb
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (q : Fin m) := slot (Fin.castAdd ext (Fin.castAdd m q))
    let v (q : Fin m) := slot (Fin.castAdd ext (Fin.natAdd m q))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let bv := A.blackVertex
    let wv := A.whiteVertex
    let χ (q : Fin m) := (β (u q).1 (u q).2).1
    let ψ (q : Fin m) := (β (v q).1 (v q).2).1
    let d (h : Fin m) := dirs (u h).1 (u h).2
    let e (h : Fin m) := dirs (v h).1 (v h).2
    let K (y : Y) := torusCovarianceAtRatio D z j L χ ψ
      (fun h => y (u h).1 (.inl (u h).2)) (fun h => y (v h).1 (.inl (v h).2)) d e
    let J := ∑ i, ordinaryJetOrder (dirs i)
    have hJ : (∑ h, (d h).length) + (∑ h, (e h).length) = J := by
      let E := centeredProjectedWickSlot β k hb
      let count (x : Σ i, Fin (f i)) := (dirs x.1 x.2).length
      have hsigma := Fintype.sum_sigma' (fun i (l : Fin (f i)) => (dirs i l).length)
      change (∑ i, count i) = J at hsigma
      have hs := (E.sum_comp count).trans hsigma
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hs
      have hz : ext = 0 := by
        letI : IsEmpty {p // role p = .external} := ⟨by
          rintro ⟨p,hp⟩
          change (if (β ((jetKernelOneStepInputEnum f).symm p).1
            ((jetKernelOneStepInputEnum f).symm p).2).2 then
            FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = .external at hp
          split at hp <;> cases hp⟩
        exact Fintype.card_of_isEmpty
      letI : IsEmpty (Fin ext) := Fin.isEmpty_iff.mpr hz
      have hLeft (l : Fin m) : E (.inl l) = u l := by
        simp [E, centeredProjectedWickSlot, u, slot, σ, role, m, ext, finSumFinEquiv_apply_left]
      have hRight (l : Fin m) : E (.inr (.inl l)) = v l := by
        simp [E, centeredProjectedWickSlot, v, slot, σ, role, m, ext, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Fin.natAdd, Fin.addNat, Nat.add_comm]
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hLeft, hRight, count, d, e] using hs
    have hJle : J ≤ 2 * (∑ i, f i) := by
      unfold J
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold ordinaryJetOrder
      calc
        _ ≤ ∑ l : Fin (f i), 2 := Finset.sum_le_sum fun l _ => hd i l
        _ = _ := by simp [mul_comm]
    let Trees := wickSpanningTrees (V := Fin (n+1))
    let M := (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * (∏ k, (U k).variation Set.univ)
    let F := ENNReal.ofReal ((Γ*r)^(m-n) * (B/r)^n * (2*r)^J)
    let V (S : Trees) (H : JetKernelOneStepCompatibleHistories S.val.toList bv wv) :=
      (A.wickSign * (contractionHistorySign H.val : ℂ)) *
        ∫ᵛ y, (∫ p in Set.Icc (fun _ : S.val => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S.val bv wv (K y) p H.val).det) *
          contractionCovarianceProduct (K y) H.val ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    have hcap (i : Fin (n+1)) :
        Nat.card {l : Fin m ⊕ Fin m // Sum.elim bv wv l = i} = f i := by
      have h := referenceUV_torusPlaced_capacity β k hb i
      change _ = f i - (referenceUV_placedSlots k i).card at h
      rw [show referenceUV_placedSlots k i = ∅ by simp [referenceUV_placedSlots, k],
        Finset.card_empty, Nat.sub_zero] at h
      exact h
    have htotal : (∑ k, f k)/2 = m := by
      have h := referenceUV_torusPlaced_sum_capacity β k hb
      have hnone (i : Fin (n+1)) : referenceUV_placedSlots k i = ∅ := by
        simp [referenceUV_placedSlots, k]
      simp only [hnone, Finset.card_empty, Nat.sub_zero] at h
      change (∑ k, f k) = 2*m at h
      omega
    have hc : (∑ S : Trees, Fintype.card (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) ≤
        Nat.card (JetKernelOneStepAssignedWickTrees f) := by
      have h := jetKernelOneStep_wick_histories_sum_le_assigned bv wv
      rw [show (fun i => Nat.card {l : Fin m ⊕ Fin m // Sum.elim bv wv l = i}) = f from
        funext hcap] at h
      rw [← Finset.sum_coe_sort] at h
      simpa only [Trees, JetKernelOneStepCompatibleHistories, Fintype.card_coe] using h
    have hV (S : Trees) (H : JetKernelOneStepCompatibleHistories S.val.toList bv wv) :
        ‖V S H‖ₑ ≤ M * F := by
      dsimp only [V]
      rw [enorm_mul]
      have hsign : ‖A.wickSign * (contractionHistorySign H.val : ℂ)‖ₑ = 1 := by
        obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
        rw [← ofReal_norm, hε, norm_mul, firstTree_unitSign_norm, firstTree_unitSign_norm,
          one_mul, ENNReal.ofReal_one]
      rw [hsign, one_mul]
      have h := hI i z j hz hL hSide (0 : Fin (n+1)) S.val S.property u v χ ψ H d e
        (fun h => hd _ _) (fun h => hd _ _) U
      dsimp only at h
      rw [hJ] at h
      refine h.trans ?_
      dsimp only [M, F]
      apply mul_le_mul' le_rfl
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le) _) (by positivity)) (by positivity)
    change ‖∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList bv wv,
      (A.wickSign * (contractionHistorySign H : ℂ)) *
        ∫ᵛ y, (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S bv wv (K y) p H).det) *
          contractionCovarianceProduct (K y) H ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤ _
    rw [← Finset.sum_coe_sort]
    simp_rw [← Finset.sum_coe_sort (compatibleContractionHistories _ _ _)]
    change ‖∑ S : Trees, ∑ H : JetKernelOneStepCompatibleHistories S.val.toList bv wv, V S H‖ₑ ≤ _
    calc
      _ ≤ ∑ S : Trees, ∑ H : JetKernelOneStepCompatibleHistories S.val.toList bv wv, ‖V S H‖ₑ :=
        (enorm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => enorm_sum_le _ _)
      _ ≤ ∑ S : Trees, ∑ _ : JetKernelOneStepCompatibleHistories S.val.toList bv wv, M * F :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun H _ => hV S H
      _ = M * ((↑(∑ S : Trees, Fintype.card
            (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) : ℝ≥0∞) * F) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ac_rfl
      _ ≤ M * ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) * F) := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        exact_mod_cast hc
      _ ≤ _ := by
        have h := referenceUV_torusShell_assignmentWeight_le f Γ B hΓ hB.le
        rw [htotal, show n+1-1 = n by omega, ← ENNReal.ofReal_pow hB.le] at h
        have hdeg : ∑ i, f i = 2 * (∑ i, f i / 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by obtain ⟨k,hk⟩ := hf i; omega
        have hm : (∑ i, f i / 2) = m := by omega
        let R := r^2 * ∏ i, (r^(f i/2) / r^2)
        have hR : R = r^m / r^(2*n) := by
          dsimp only [R]
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hm, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ← pow_mul]
          rw [show 2*(n+1) = 2*n+2 by omega, pow_add]
          field_simp
        have hpow : r^(m-n) * (B/r)^n ≤ R * B^n := by
          rw [hR, div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
            div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)]
          calc
            _ = (r^(m-n) * r^(2*n)) * B^n := by ring
            _ ≤ (r^m * r^n) * B^n := by
              rw [← pow_add, ← pow_add]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr₁ (by omega))
                (pow_nonneg hB.le _)
            _ = _ := by ring
        have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
        have hderiv : (2*r)^J ≤ 4^(∑ i, f i) * r^J := by
          rw [mul_pow, show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hJle) (by positivity)
        have hF : F ≤ ENNReal.ofReal (R * r^J) *
            (ENNReal.ofReal (B^n) * ENNReal.ofReal (Γ^(m-n)) *
              ENNReal.ofReal (4^(∑ i, f i) : ℝ)) := by
          dsimp only [F]
          rw [← ENNReal.ofReal_mul (pow_nonneg hB.le _ : 0 ≤ B^n),
            ← ENNReal.ofReal_mul (show 0 ≤ B^n * Γ^(m-n) by positivity),
            ← ENNReal.ofReal_mul (show 0 ≤ R * r^J by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = (r^(m-n) * (B/r)^n) * (2*r)^J * Γ^(m-n) := by rw [mul_pow]; ring
            _ ≤ (R * B^n) * (4^(∑ i, f i) * r^J) * Γ^(m-n) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hpow hderiv (by positivity) (by positivity))
                (pow_nonneg hΓ₀ _)
            _ = _ := by ring
        have hR' : ENNReal.ofReal (R * r^J) =
            ENNReal.ofReal (r^2) *
              ∏ i, ENNReal.ofReal (r^(f i/2) * r^(ordinaryJetOrder (dirs i)) / r^2) := by
          dsimp only [R, J]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
            ← ENNReal.ofReal_mul (sq_nonneg _), ← Finset.prod_pow_eq_pow_sum,
            mul_assoc, ← Finset.prod_mul_distrib]
          congr 2
          exact Finset.prod_congr rfl fun i _ => by ring
        calc
          _ ≤ M * ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
            (ENNReal.ofReal (R * r^J) * (ENNReal.ofReal (B^n) * ENNReal.ofReal (Γ^(m-n)) *
              ENNReal.ofReal (4^(∑ i, f i) : ℝ)))) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl hF)
          _ = (M * ENNReal.ofReal (R * r^J)) * ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
              ((ENNReal.ofReal (B^n) * ENNReal.ofReal (Γ^(m-n))) *
                ENNReal.ofReal (4^(∑ i, f i) : ℝ))) := by ac_rfl
          _ ≤ (M * ENNReal.ofReal (R * r^J)) *
              ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
                ENNReal.ofReal ((B/Γ)^n * (4 * Real.sqrt Γ)^(∑ k, f k))) := by
            apply mul_le_mul' le_rfl
            let count := (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞)
            let four := ENNReal.ofReal (4^(∑ i, f i) : ℝ)
            calc
              _ = (count * ENNReal.ofReal (B^n) * ENNReal.ofReal (Γ^(m-n))) * four := by
                dsimp only [count, four]
                ac_rfl
              _ ≤ (count * ENNReal.ofReal ((B/Γ)^n * (Real.sqrt Γ)^(∑ i, f i))) * four :=
                mul_le_mul' h le_rfl
              _ = _ := by
                rw [mul_assoc, show four = ENNReal.ofReal (4^(∑ i, f i) : ℝ) from rfl,
                  ← ENNReal.ofReal_mul (by positivity), mul_pow]
                congr 2
                ring
          _ = _ := by rw [hR', Finset.prod_mul_distrib]; dsimp only [M]; ac_rfl
  · simp only [enorm_zero, zero_le]

/-- The original existential estimate follows by dropping the explicit upper bound. -/
theorem selectedFiniteWindowVacuumLabelled_wordIntegral_scaled_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B : ℝ, 1 ≤ Γ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ) {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → 1 ≤ r * L →
        ∀ [Fact (0 < T)] (n : ℕ) (f : Fin (n+1) → ℕ)
          (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
          (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hd : ∀ i l, (dirs i l).length ≤ 2)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
        let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        let C := (packet7C3Parameters D).shellCovariance c L j z
        let X (y : Y) (i : Fin (n+1)) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
          nativeOrdinaryOccurrenceJet c L T a (β i l) ((dirs i l).map ![(1,0),(0,1)]) (y i (.inl l))
        ‖∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤
          (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ENNReal.ofReal (r^2) *
            (∏ k, ENNReal.ofReal (r^(f k/2) * r^(ordinaryJetOrder (dirs k)) / r^2) * (U k).variation Set.univ) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
              ENNReal.ofReal ((B/Γ)^n * (4 * Real.sqrt Γ)^(∑ k, f k))) := by
  obtain ⟨Γ, B, hΓ, _, hB, h⟩ := selectedFiniteWindowVacuumLabelled_wordIntegral_scaled_le_atRatio_withGammaBound P
  exact ⟨Γ, B, hΓ, hB, h⟩

/-- The scaled vacuum word bounds sum geometrically over the occupied
arity when the degree-weighted engineering mass is small. -/
theorem selectedFiniteWindowVacuumLabelled_arity_sum_scaled_le_atRatio_withGammaBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B : ℝ, 1 ≤ Γ ∧ Γ ≤ max 1 (384 / Real.pi^2) ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ) {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → 1 ≤ r * L →
        ∀ [Fact (0 < T)] {I : Type*} (f : I → ℕ) (β : ∀ k, Fin (f k) → Bool × Bool)
          (hf : ∀ k, Even (f k))
          (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
          (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation],
        ∀ A : ℝ, 16 * Real.sqrt Γ ≤ A →
          let mass := ∑' k, ENNReal.ofReal (A^(f k)) * (ENNReal.ofReal (r^(f k/2) * r^(ordinaryJetOrder (dirs k)) / r^2) * (U k).variation Set.univ)
          let θ := ENNReal.ofReal (B/Γ)
          θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          let C := (packet7C3Parameters D).shellCovariance c L j z
          let F (n : ℕ) (p : Fin (n+1) → I) :=
            let Y := ∀ k, (Fin (f (p k)) ⊕ Fin 0) → ℝ × ℝ
            let ν := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U (p k)))
            let X (y : Y) (k : Fin (n+1)) := ExteriorAlgebra.ιMulti ℂ (f (p k)) fun l =>
              nativeOrdinaryOccurrenceJet c L T a (β (p k) l)
                ((dirs (p k) l).map ![(1,0),(0,1)]) (y k (.inl l))
            ‖∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
              (fun k => splitAlg (substitute (X y k))))) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]‖ₑ
          let area := (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ENNReal.ofReal (r^2)
          (∀ n, ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) * (∑' p, F n p) ≤
            (area * mass) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
          (∑' n, ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) * (∑' p, F n p)) ≤ 2 * area * mass := by
  classical
  obtain ⟨Γ, B, hΓ, hΓbound, hB, H⟩ := selectedFiniteWindowVacuumLabelled_wordIntegral_scaled_le_atRatio_withGammaBound P
  refine ⟨Γ, B, hΓ, hΓbound, hB, ?_⟩
  intro i z j L hL D c t T a r hz hSide _ I f β hf dirs hd U _ A hA mass θ hsmall C F area
  let m (k : I) := ENNReal.ofReal (A^(f k)) * (ENNReal.ofReal (r^(f k/2) * r^(ordinaryJetOrder (dirs k)) / r^2) * (U k).variation Set.univ)
  let V (k : I) := ENNReal.ofReal (r^(f k/2) * r^(ordinaryJetOrder (dirs k)) / r^2) * (U k).variation Set.univ
  let R := 4 * Real.sqrt Γ
  have hR : 0 ≤ R := by positivity
  have hReserve : 4 * R ≤ A := by dsimp only [R]; linarith
  have hθ : 0 ≤ B/Γ := div_nonneg hB.le (zero_le_one.trans hΓ)
  have hA₀ : 0 ≤ A := (mul_nonneg (by norm_num) hR).trans hReserve
  have hF (n : ℕ) (p : Fin (n+1) → I) :
      F n p ≤ area * (ENNReal.ofReal ((n+1).factorial : ℝ) * θ^n) * ∏ k, m (p k) := by
    have hv := H i z j hL hz hSide n (f ∘ p) (fun k => β (p k)) (fun k => hf (p k))
      (fun k => dirs (p k)) (fun k => hd (p k)) (fun k => U (p k))
    refine hv.trans ?_
    let d := f ∘ p
    have hc := assigned_count_le_factorial_four d
    have hc' : (Nat.card (JetKernelOneStepAssignedWickTrees d) : ℝ≥0∞) ≤
        ENNReal.ofReal ((n+1).factorial : ℝ) * ENNReal.ofReal (4^(∑ k, d k) : ℝ) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← Finset.prod_pow_eq_pow_sum]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hc)
    have hpow : ENNReal.ofReal (4^(∑ k, d k) : ℝ) * ENNReal.ofReal (R^(∑ k, d k)) ≤
        ∏ k, ENNReal.ofReal (A^(d k)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hA₀ _), Finset.prod_pow_eq_pow_sum]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hReserve _)
    rw [ENNReal.ofReal_mul (pow_nonneg hθ _), ENNReal.ofReal_pow hθ]
    refine (mul_le_mul' le_rfl (mul_le_mul' hc' le_rfl)).trans ?_
    calc
      _ = (area * (ENNReal.ofReal ((n+1).factorial : ℝ) * θ^n)) *
          ((ENNReal.ofReal (4^(∑ k, d k) : ℝ) * ENNReal.ofReal (R^(∑ k, d k))) *
            ∏ k, V (p k)) := by
        dsimp only [area, θ, R, d, V]
        ac_rfl
      _ ≤ _ := by
        rw [show (∏ k, m (p k)) = (∏ k, ENNReal.ofReal (A^(d k))) * ∏ k, V (p k) from
          Finset.prod_mul_distrib]
        exact mul_le_mul' le_rfl (mul_le_mul' hpow le_rfl)
  have hterm (n : ℕ) : ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) * (∑' p, F n p) ≤
      (area * mass) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    have hsum := ENNReal.tsum_le_tsum (hF n)
    rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+1) => m),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsum
    have hcancel : ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
        ENNReal.ofReal ((n+1).factorial : ℝ) = 1 := by
      have hpos : (0 : ℝ) < (n+1).factorial := by positivity
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
    refine (mul_le_mul' le_rfl hsum).trans ?_
    calc
      _ = (ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
          ENNReal.ofReal ((n+1).factorial : ℝ)) * ((area*mass) * (θ*mass)^n) := by
        rw [mul_pow, pow_succ mass]
        change _ = _
        ac_rfl
      _ ≤ _ := by rw [hcancel, one_mul]; exact mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
  refine ⟨hterm, (ENNReal.tsum_le_tsum hterm).trans_eq ?_⟩
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  ac_rfl

/-- The original existential estimate follows by dropping the explicit upper bound. -/
theorem selectedFiniteWindowVacuumLabelled_arity_sum_scaled_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B : ℝ, 1 ≤ Γ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ) {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → 1 ≤ r * L →
        ∀ [Fact (0 < T)] {I : Type*} (f : I → ℕ) (β : ∀ k, Fin (f k) → Bool × Bool)
          (hf : ∀ k, Even (f k))
          (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
          (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation],
        ∀ A : ℝ, 16 * Real.sqrt Γ ≤ A →
          let mass := ∑' k, ENNReal.ofReal (A^(f k)) * (ENNReal.ofReal (r^(f k/2) * r^(ordinaryJetOrder (dirs k)) / r^2) * (U k).variation Set.univ)
          let θ := ENNReal.ofReal (B/Γ)
          θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          let C := (packet7C3Parameters D).shellCovariance c L j z
          let F (n : ℕ) (p : Fin (n+1) → I) :=
            let Y := ∀ k, (Fin (f (p k)) ⊕ Fin 0) → ℝ × ℝ
            let ν := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U (p k)))
            let X (y : Y) (k : Fin (n+1)) := ExteriorAlgebra.ιMulti ℂ (f (p k)) fun l =>
              nativeOrdinaryOccurrenceJet c L T a (β (p k) l)
                ((dirs (p k) l).map ![(1,0),(0,1)]) (y k (.inl l))
            ‖∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
              (fun k => splitAlg (substitute (X y k))))) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]‖ₑ
          let area := (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ENNReal.ofReal (r^2)
          (∀ n, ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) * (∑' p, F n p) ≤
            (area * mass) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
          (∑' n, ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) * (∑' p, F n p)) ≤ 2 * area * mass := by
  obtain ⟨Γ, B, hΓ, _, hB, h⟩ := selectedFiniteWindowVacuumLabelled_arity_sum_scaled_le_atRatio_withGammaBound P
  exact ⟨Γ, B, hΓ, hB, h⟩

end TiltedIsing.Impl.Reference.Packet7R1
