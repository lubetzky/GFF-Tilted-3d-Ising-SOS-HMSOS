-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootScalarHistory
public import TiltedIsing.Impl.RG.WardTwoRootSeriesBudget
import all TiltedIsing.Impl.RG.WardAbsoluteScalarTuple
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1

/-- The absolute fully contracted rows with two prescribed source
positions have the factorial tree reserve and the two-root scaling. -/
theorem selectedWardTwoRootScalarTuple_geometricMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {n q : ℕ} {f src : Fin (n+2) → ℕ} (keep : Fin 2 → Σ i, Fin (src i))
          (A : GaussianOccurrenceFamily (Fin (n+2)) (q+q+0))
          (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
          (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          A.blackVertex = (fun l => (pick (.inl l)).1) →
          A.whiteVertex = (fun l => (pick (.inr (.inl l))).1) →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (n+2) → ℂ) (a : ℝ),
          4*Real.sqrt Γ ≤ a →
          let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
          let factor := (n.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)
          let row (H : Hist) := factor • wardTwoRootAbsoluteHistoryRow D g j L A
            (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅
            pick χ ψ dirs keep H U
          let w (i : Fin (n+2)) := ‖inputScale i^(f i/2)‖ₑ *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
          let b (i : Fin (n+2)) := ENNReal.ofReal
            (a^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) * w i
          let e (i : Fin (n+2)) := ENNReal.ofReal
            (a^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2) * w i
          (∑' H, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(row H).variation) ≤
            (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) * (b 0 * b 1 * ∏ i : Fin n, e i.succ.succ) := by
  classical
  obtain ⟨B, κ₀, hB, hκ, hHist⟩ := selectedWardTwoRootScalarHistory_weightedMass P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  let θ := (16*B)/Γ
  have hΓ : 1 ≤ Γ := le_max_left _ _
  have hΓ₀ : 0 < Γ := zero_lt_one.trans_le hΓ
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ₀ hκcap n q f src keep A pick χ ψ dirs hDirs hb hw U _
    inputScale a ha Hist factor row w b e
  let r := n+1
  have hr : 0 < r := Nat.succ_pos n
  by_cases hq : r ≤ q
  · let k := ∑ i, ordinaryJetOrder (dirs i)
    have hR : 0 < R := by dsimp only [R]; positivity
    have ha₀ : 0 ≤ a := (by positivity : 0 ≤ 4*Real.sqrt Γ).trans ha
    have hF : ∑ i, f i = q+q := by
      simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, add_zero] using
        (Fintype.card_congr pick).symm
    have hk : k ≤ 4*q := by
      calc
        _ ≤ ∑ i, f i * 2 := by
          apply Finset.sum_le_sum
          intro l _
          simpa [ordinaryJetOrder] using
            (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (f l)))) (fun i _ => hDirs l i))
        _ = _ := by rw [← Finset.sum_mul, hF]; omega
    let M (i : Fin (n+2)) :=
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
    let E := (Real.sqrt R)^(∑ i, f i) * R^k / R^(2*r)
    let X := ((r-1).factorial : ℝ) / 4^(r+1) * a^(∑ i, f i)
    have hScale : (B/R)^r * (G*R)^(q-r) * (2*R)^k ≤ θ^r * Γ^q * E := by
      have he : (Real.sqrt R)^(∑ i, f i) = R^q := by
        rw [hF, ← two_mul, pow_mul, Real.sq_sqrt hR.le]
      unfold E
      rw [he]
      exact scalarHistory_engineeringCost_le hq hk B G R Γ hB (by dsimp [G]; positivity)
        hR hΓ₀ (le_max_right _ _)
    let N := Nat.card (JetKernelOneStepAssignedWickTrees f)
    have hN : (N : ℝ) ≤ ((r-1).factorial : ℝ) / 4^(r+1) * 4^(∑ i, f i) := by
      have hc := referenceUV_wickTree_assignments_four_vertex_reserve f (by omega : 2 ≤ r+1)
      rw [Finset.prod_pow_eq_pow_sum, show r+1-2 = r-1 by omega] at hc
      have hc' : (4 : ℝ)^(r+1) * N ≤ ((r-1).factorial : ℝ) * 4^(∑ i, f i) := by exact_mod_cast hc
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (N : ℝ)] using hc')
    have hA : (N : ℝ)*Γ^q ≤ X := by
      refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
      have hΓpow : Γ^q = (Real.sqrt Γ)^(∑ i, f i) := by
        rw [hF, ← two_mul, pow_mul, Real.sq_sqrt hΓ₀.le]
      dsimp only [X]
      rw [hΓpow, mul_assoc, ← mul_pow]
      gcongr
    have hRaw := (hHist i g j hz L hrL κ hκ₀ hκcap keep A pick χ ψ dirs hDirs hb hw U factor).2
    have hMain : (∑' H : Hist, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)
          ∂(row H).variation) ≤
        ((∏ i, M i) * ENNReal.ofReal (R^2)) * (‖factor‖ₑ * ENNReal.ofReal E) * ENNReal.ofReal
          (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * a^(∑ i, f i)) := by
      refine hRaw.trans ?_
      change ((∏ i, M i) * ENNReal.ofReal (R^2)) * ((N : ℝ≥0∞) * (‖factor‖ₑ *
        (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(q-r)) * ENNReal.ofReal ((2*R)^k)))) ≤ _
      rw [← ENNReal.ofReal_pow (div_nonneg hB.le hR.le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal hScale)))).trans ?_
      calc
        _ = ((∏ i, M i) * ENNReal.ofReal (R^2)) * ((‖factor‖ₑ * ENNReal.ofReal E) *
            ENNReal.ofReal (θ^r) * ENNReal.ofReal ((N : ℝ)*Γ^q)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (pow_nonneg hθ.le _),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          ac_rfl
        _ ≤ _ := by
          refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hA))).trans_eq ?_
          have hProd : θ^r * X = ((r-1).factorial : ℝ) / 4^(r+1) * θ^r * a^(∑ i, f i) := by
            dsimp only [X]
            ring
          calc
            _ = ((∏ i, M i) * ENNReal.ofReal (R^2)) * (‖factor‖ₑ * ENNReal.ofReal E) *
                (ENNReal.ofReal (θ^r) * ENNReal.ofReal X) := by ac_rfl
            _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg hθ.le _), hProd]
    have hFact : ((n+1 : ℕ) : ℂ) * (((n+1).factorial : ℕ) : ℂ)⁻¹ = (n.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, ← mul_assoc,
        mul_comm ((n+1 : ℕ) : ℂ) ((n.factorial : ℂ)⁻¹), mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), mul_one]
    have hNorm : ‖((n+1 : ℕ) : ℂ)‖ₑ = (n+1 : ℝ≥0∞) := by
      rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
    refine hMain.trans ?_
    have h := wardTwoRoot_engineeringWeight_le f (fun i => ordinaryJetOrder (dirs i))
      R a θ hR ha₀ hθ.le M ((n+1 : ℕ) : ℂ) inputScale
    rw [hFact, hNorm] at h
    refine Eq.trans_le ?_ h
    change _ = _
    have hRfac : r-1 = n := Nat.add_sub_cancel n 1
    rw [hRfac]
    generalize (∏ i, M i) = M₀
    generalize ENNReal.ofReal (R^2) = A₀
    generalize ‖factor‖ₑ * ENNReal.ofReal E = B₀
    generalize ENNReal.ofReal ((n.factorial : ℝ) / 4^(r+1) * θ^r * a^(∑ i, f i)) = C₀
    ac_rfl
  · letI : IsEmpty Hist := ⟨fun H => by
      have he := wickSpanningTrees_toList_length H.1.val H.1.property
      have hc := contractionHistory_le H.2.val
      omega⟩
    rw [tsum_empty]
    exact zero_le

end TiltedIsing.Impl.RG.Weak51.WardMerger
