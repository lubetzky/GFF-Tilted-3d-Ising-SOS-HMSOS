-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteScalarHistory
import all TiltedIsing.Impl.RG.WardAbsoluteConnectedBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1

private theorem scalarHistory_engineeringCost_le {r q k : ℕ}
    (hq : r ≤ q) (hk : k ≤ 4*q) (B G R Γ : ℝ) (hB : 0 < B)
    (hG : 0 ≤ G) (hR : 0 < R) (hΓ : 0 < Γ) (hGΓ : 16*G ≤ Γ) :
    (B/R)^r * (G*R)^(q-r) * (2*R)^k ≤
      ((16*B)/Γ)^r * Γ^q * (R^q * R^k / R^(2*r)) := by
  have h2 : (2 : ℝ)^k ≤ 16^q :=
    (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by rw [pow_mul]; norm_num)
  have hq' : q-r+r = q := Nat.sub_add_cancel hq
  have hr : R^r ≠ 0 := pow_ne_zero _ hR.ne'
  have hg : Γ^r ≠ 0 := pow_ne_zero _ hΓ.ne'
  calc
    _ = 2^k * ((B/R)^r * (G*R)^(q-r) * R^k) := by rw [mul_pow (2 : ℝ)]; ring
    _ ≤ 16^q * ((B/R)^r * (G*R)^(q-r) * R^k) := by gcongr
    _ = (16*B)^r * (16*G)^(q-r) * R^(q-r) * R^k / R^r := by
      rw [show (16 : ℝ)^q = 16^(q-r)*16^r from by rw [← pow_add, hq']]
      simp only [div_pow, mul_pow]
      ring
    _ ≤ (16*B)^r * Γ^(q-r) * R^(q-r) * R^k / R^r := by gcongr
    _ = _ := by
      have hΓq : Γ^q = Γ^(q-r)*Γ^r := by rw [← pow_add, hq']
      have hRq : R^q = R^(q-r)*R^r := by rw [← pow_add, hq']
      rw [hΓq, hRq, pow_mul R, pow_two]
      rw [div_pow]
      field_simp [hr, hg]
      rw [← pow_mul, Nat.mul_comm 2 r, pow_mul]

/-- At a positive ordinary order, the absolute fully contracted scalar
tuple costs geometric ordinary activity. The distinguished source keeps
its position and pays the rooted degree weight without an inverse area. -/
theorem selectedWardAbsoluteScalarTuple_geometricMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 0 < L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {r q t : ℕ} {f src : Fin (r+1) → ℕ} (_hr : 0 < r) (_ht : t = 0) (hRoot : 0 < src 0)
          (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
          (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
          (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          A.blackVertex = (fun l => (pick (.inl l)).1) →
          A.whiteVertex = (fun l => (pick (.inr (.inl l))).1) →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (a : ℝ),
          4*Real.sqrt Γ ≤ a →
          let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
          let factor := (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)
          let row (H : Hist) := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
            A pick H 0 χ ψ dirs (fun _ : Fin 1 => ⟨0,⟨0,hRoot⟩⟩) (.inr 0) U factor
          let w (i : Fin (r+1)) := ‖inputScale i^(f i/2)‖ₑ *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
          (∑' H, ‖row H Set.univ‖ₑ) ≤ ENNReal.ofReal θ^r *
            ((ENNReal.ofReal (a^(f 0) * (Real.sqrt R)^(f 0) * R^(ordinaryJetOrder (dirs 0))) * w 0) *
              ∏ i : Fin r, ENNReal.ofReal (a^(f i.succ) * (Real.sqrt R)^(f i.succ) *
                R^(ordinaryJetOrder (dirs i.succ)) / R^2) * w i.succ) := by
  classical
  obtain ⟨B, κ₀, hB, hκ, hHist⟩ := selectedWardAbsoluteScalarHistory_mass_le P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  let θ := (16*B)/Γ
  have hΓ : 1 ≤ Γ := le_max_left _ _
  have hΓ₀ : 0 < Γ := zero_lt_one.trans_le hΓ
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ₀ hκcap r q t f src hr ht hRoot A pick χ ψ dirs hDirs hb hw U _
    inputScale a ha Hist factor row w
  subst t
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
    let M (i : Fin (r+1)) :=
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
    have hRaw := (hHist i g j hz L hL κ hκ₀ hκcap hRoot A pick χ ψ dirs hDirs hb hw U factor).2
    have hMain : (∑' H : Hist, ‖row H Set.univ‖ₑ) ≤
        (∏ i, M i) * (‖factor‖ₑ * ENNReal.ofReal E) * ENNReal.ofReal
          (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * a^(∑ i, f i)) := by
      refine hRaw.trans ?_
      change (∏ i, M i) * ((N : ℝ≥0∞) * (‖factor‖ₑ *
        (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(q-r)) * ENNReal.ofReal ((2*R)^k)))) ≤ _
      rw [← ENNReal.ofReal_pow (div_nonneg hB.le hR.le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal hScale)))).trans ?_
      calc
        _ = (∏ i, M i) * ((‖factor‖ₑ * ENNReal.ofReal E) *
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
            _ = (∏ i, M i) * (‖factor‖ₑ * ENNReal.ofReal E) *
                (ENNReal.ofReal (θ^r) * ENNReal.ofReal X) := by ac_rfl
            _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg hθ.le _), hProd]
    exact hMain.trans (by
      simpa only [one_mul, enorm_one] using rootedConnected_engineeringWeight_le hr f
        (fun i => ordinaryJetOrder (dirs i)) R a θ hR ha₀ hθ.le M 1 inputScale)
  · letI : IsEmpty Hist := ⟨fun H => by
      have he := wickSpanningTrees_toList_length H.1.val H.1.property
      have hc := contractionHistory_le H.2.val
      omega⟩
    rw [tsum_empty]
    exact zero_le

end TiltedIsing.Impl.RG.Weak51.WardMerger
