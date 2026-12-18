-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryRetained
import TiltedIsing.Impl.RG.FiniteWindowStagedMixedEngineering
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget

/-! # Unary ordinary retained coefficients with an independent ratio -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open GMT20Parameters Packet7R1 TwoRun

private theorem unarySubsetWeight_le {f : ℕ} (β : Fin f → Bool × Bool) (a Γ : ℝ)
    (ha : 0 ≤ a) (hΓ : 0 ≤ Γ) :
    (∑' K : NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β),
      ENNReal.ofReal (a^K.degree * Γ^K.pairs)) ≤ ENNReal.ofReal ((a + Real.sqrt Γ)^f) := by
  classical
  let KType := NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β)
  let cut (K : KType) := K.slots 0
  have hInj : Function.Injective cut := by
    rintro ⟨S, _, _, _⟩ ⟨S', _, _, _⟩ h
    have he : S = S' := funext fun i => by
      rw [Fin.eq_zero i]
      exact h
    subst S'
    rfl
  let price (s : Finset (Fin f)) :=
    a^s.card * (Real.sqrt Γ)^(f - s.card)
  have hPrice (K : KType) : a^K.degree * Γ^K.pairs = price (cut K) := by
    have hF : K.degree + 2*K.pairs = f := by
      have h := Fintype.card_congr K.pick
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
        Finset.card_univ, Nat.zero_add, one_nsmul] at h
      omega
    have hDeg : K.degree = (cut K).card := by
      rw [K.degree_eq, Fin.sum_univ_one]
    have hPairs : f - (cut K).card = 2*K.pairs := by omega
    change _ = a^(cut K).card * (Real.sqrt Γ)^(f - (cut K).card)
    rw [hPairs, pow_mul, Real.sq_sqrt hΓ, ← hDeg]
  have hSum : (∑ s, price s) = (a + Real.sqrt Γ)^f := by
    simpa only [price, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_compl]
      using (Fintype.prod_add (fun _ : Fin f => a) (fun _ : Fin f => Real.sqrt Γ)).symm
  simp_rw [hPrice]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hInj (fun s => ENNReal.ofReal (price s))).trans ?_
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun s _ => by dsimp [price]; positivity), hSum]

/-- The retained unary sum includes the uncontracted word and every
balanced proper contraction. Its degree reserve is the outgoing field
weight plus the square root of the uniform Gram cost. -/
theorem stagedOrdinaryRetainedUnary_weightedMass_le_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ Γ : ℝ, 0 < κ₀ ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let R := stagedScale j
      letI : Fact (0 < packet7InitialRadius w.D / 2 * L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      ‖z‖ ≤ 1/2 → 1 ≤ R*L → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ a : ℝ, 0 ≤ a → ∀ t : StagedTerm w,
      let KType := NativePositionRetainedSubset (fun _ : Fin 1 => t.f) (fun _ => t.β)
      let ν (K : KType) := K.coefficient (selectedTorusGeometryAtRatio w.D z j L) (0 : Fin 1)
        (fun _ => t.dirs) (Fin.elim0 : Fin 0 → Σ _ : Fin 1, Fin 0)
        (fun _ => t.kernel) (fun _ => 1) 1
      let M := stagedAnchoredVariation w κ R (stagedScale_pos j) t.kernel
      M < ⊤ →
      (∑' K, ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
        R^(ordinaryJetOrder (K.directions (fun _ => t.dirs)))) *
        stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K)) ≤
      (M * ENNReal.ofReal ((Real.sqrt R)^t.f * R^(ordinaryJetOrder t.dirs))) *
        ENNReal.ofReal ((a + Real.sqrt Γ)^t.f) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hRow⟩ := stagedOrdinaryRetainedSubset_anchoredVariation_le_atPrescribedRatio P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16 * G)
  refine ⟨κ₀, Γ, hκ₀, le_max_left _ _, ?_⟩
  intro i z j L hL N w R hz hSide κ hκ hκ₀' a ha t KType ν M hM
  let C := M * ENNReal.ofReal ((Real.sqrt R)^t.f * R^(ordinaryJetOrder t.dirs))
  have hEach (K : KType) :
      ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
        R^(ordinaryJetOrder (K.directions (fun _ => t.dirs)))) *
        stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K) ≤
        C * ENNReal.ofReal (a^K.degree * Γ^K.pairs) := by
    have h := hRow i z j L hL N hz hSide κ hκ hκ₀' (fun _ : Fin 1 => t) 0 K 1 (fun _ => hM)
    have hMass : stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K) ≤
        M * ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun k : Fin 1 => t.f - (K.slots k).card)) : ℝ≥0∞) *
          (ENNReal.ofReal ((G*R)^K.pairs) * ENNReal.ofReal ((2*R)^(
            (∑ l : Fin K.pairs, (t.dirs (K.pick (.inl l)).2).length) +
              ∑ l : Fin K.pairs, (t.dirs (K.pick (.inr (.inl l))).2).length)))) := by
      simpa only [Nat.zero_add, Fin.prod_univ_succ, Fin.prod_univ_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
        enorm_one, one_mul, pow_zero, Nat.sub_zero, G, R, M, ν, w] using h
    have hG : 0 ≤ G := div_nonneg (by norm_num) (sq_nonneg _)
    rw [← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hG (stagedScale_pos j).le) _)] at hMass
    have hBound := stagedMixedRetainedSubset_engineeringMass_le K (p := 0) le_rfl
      (Nat.zero_le K.pairs) (fun _ => t.dirs) (fun _ => t.dirs_len) a B G R Γ ha hB
      (by dsimp [G]; positivity) (stagedScale_pos j) (le_max_right _ _)
      M (stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K)) 1
    have hCount : (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun k : Fin 1 => t.f - (K.slots k).card)) : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast assignedWickTrees_one_card_le _
    refine (hBound (by simpa only [enorm_one, one_mul, pow_zero, Nat.sub_zero] using hMass)).trans ?_
    simpa only [C, Nat.zero_add, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, enorm_one, one_mul,
      pow_zero, Nat.sub_zero,
      Nat.mul_zero, div_one, mul_one] using
      (mul_le_mul' (a := C) le_rfl (mul_le_mul' hCount
        (le_refl (ENNReal.ofReal (a^K.degree * Γ^K.pairs)))))
  refine (ENNReal.tsum_le_tsum hEach).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (unarySubsetWeight_le t.β a Γ ha (zero_le_one.trans (le_max_left _ _)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
