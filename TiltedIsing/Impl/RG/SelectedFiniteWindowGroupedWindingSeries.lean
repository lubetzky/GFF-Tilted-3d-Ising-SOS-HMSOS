-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedOrdinaryCutPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutWinding
import Mathlib.Tactic

/-! # The linear winding count in the ordinary grouped series -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Doubling the tree-line constant in the price pays the linear count
of possible winding locations, including the order-zero cut. -/
theorem finiteWindowGroupedOrdinaryWindingPrice_series_le :
    ∃ C' : ℝ≥0∞, C' < ⊤ ∧
    ∀ (j : ℕ) (a A B Γ C : ℝ)
      (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hC : 0 ≤ C)
      (haA : a ≤ A/2) (hGram : Γ ≤ (A/2)^2)
      (hConnected : a + 4*Real.sqrt Γ ≤ A) (M : PlaneInputIndex → ℝ≥0∞),
      let t := ENNReal.ofReal (2*(2*B/Γ))
      let x := ∑' q, envelopeActivity A 1 j M q
      t * (2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
        ENNReal.ofReal (2*(p.1 : ℝ)+C) *
          finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2) ≤
        ENNReal.ofReal (2+C) * (x + C' * t * (2*x)^2) := by
  obtain ⟨C', hC', H⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le
  refine ⟨C', hC', ?_⟩
  intro j a A B Γ C ha hA hB hΓ hC haA hGram hConnected M t x hSmall
  let Price (B' : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedRetainedPrice j a B' Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2
  have hScale (p : Σ r, FiniteWindowGroupedCutIndex r) :
      Price (2*B) p = ENNReal.ofReal ((2 : ℝ)^p.1) * Price B p := by
    have hΓ₀ := zero_le_one.trans hΓ
    simp only [Price, finiteWindowGroupedRetainedPrice, finiteWindowRetainedCutPrice,
      finiteWindowRetainedCutFactor]
    rw [show a ^ (finiteWindowGroupedCut p.2.1 p.2.2).degree * (2*B)^p.1 *
        Γ^((finiteWindowGroupedCut p.2.1 p.2.2).pairs-p.1) =
        (2 : ℝ)^p.1 * (a^(finiteWindowGroupedCut p.2.1 p.2.2).degree*B^p.1*
          Γ^((finiteWindowGroupedCut p.2.1 p.2.2).pairs-p.1)) by rw [mul_pow]; ring,
      ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  have hCount (r : ℕ) : 2*(r : ℝ)+C ≤ (2+C)*2^r := by
    have hr : (r : ℝ) ≤ 2^r := by exact_mod_cast r.lt_two_pow_self.le
    have h₂ : (1 : ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 2*2^r+C*2^r := add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num))
        (le_mul_of_one_le_right hC h₂)
      _ = _ := by ring
  calc
    _ ≤ ∑' p, ENNReal.ofReal (2+C) * Price (2*B) p := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      rw [hScale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hCount p.1)) le_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (H j a A (2*B) Γ ha hA (by positivity) hΓ haA hGram
        hConnected M hSmall)

/-- The full ordinary cut series at the window ratio has one
volume-scale winding factor on the common lifted input. -/
theorem finiteWindowGroupedOrdinaryCut_windingSeries_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B Γ C η c κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
    ∃ C' : ℝ≥0∞, C' < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 1 ≤ R*L → 0 ≤ a → 0 < A →
      a ≤ A/2 → Γ ≤ (A/2)^2 → a+4*Real.sqrt Γ ≤ A →
      ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞),
        (∀ q, M q < ⊤) →
        (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
          (∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x)
            ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
              M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
        let t := ENNReal.ofReal (2*(2*B/Γ))
        let x := ∑' q, envelopeActivity A 1 j M q
        t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
          let K := finiteWindowGroupedCut p.2.1 p.2.2
          let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
          let νT := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L) U p.2
          let νP := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
          nativeJetMass T κ a R R (K.directions dirs) (νT-νP)) ≤
          ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) *
            (ENNReal.ofReal (2+C) * (x + C' * t * (2*x)^2)) := by
  obtain ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηCap, hc, hκ₀, H⟩ :=
    finiteWindowGroupedOrdinaryCut_winding_le_of_retainedPrice P ηmax hηmax
  obtain ⟨C', hC', hPrice⟩ := finiteWindowGroupedOrdinaryWindingPrice_series_le
  refine ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηCap, hc, hκ₀, C', hC', ?_⟩
  intro i z κ a A j L hL D T R hκ hcap hz hside ha hA haA hGram hConn U M hM hU t x hSmall
  let q := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  let cost (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    ENNReal.ofReal (2*(p.1 : ℝ)+C) *
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2
  calc
    _ ≤ ∑' p, q * cost p := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      refine (H i z κ a j L hL hκ hcap hz hside ha U M p.2 (fun _ => hM _)
        (hU p.1 p.2)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(p.1 : ℝ)+C)]
      dsimp only [q, cost]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (hPrice j a A B Γ C ha hA hB.le hΓ hC.le haA hGram hConn M hSmall)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
