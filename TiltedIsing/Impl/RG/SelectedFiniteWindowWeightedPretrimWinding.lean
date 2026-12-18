-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowWeightedInputDefect

/-! # The full physical-to-plane pretrim defect from the incoming tables -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The actual physical cut and the lifted plane cut have a common
pretrim defect estimate. One summand prices the difference of the incoming
tables and the other prices the winding of the stronger plane table. -/
theorem finiteWindowGroupedOrdinaryCut_pretrimDefect_le_of_weightedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η c : ℝ, ∃ θ C₁ C₂ : ℝ≥0∞,
      1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ θ < ⊤ ∧ C₁ < ⊤ ∧ C₂ < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L),
        let D := packet7C3SelectedChart P i
        let T := packet7InitialRadius D/2*L
        let R := ((2 : ℝ)^j)⁻¹
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
        0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 1 ≤ R*L → 0 ≤ a → 0 < A →
        a+A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
        ∀ (U V : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞) (e Δ : ℝ≥0∞),
          e ≠ 0 → e < ⊤ → Δ < ⊤ → θ*(6*e) ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ q, M q < ⊤) →
          (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
            (∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x)
              ∂(V (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
                M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
          (∑' q, envelopeActivity A 1 j M q) ≤ e →
          let x Y := ∑' q, envelopeActivity A 1 j (torusReceivingWordMass T κ j Y) q
          x U ≤ e → x V ≤ e → x (U-V) ≤ Δ →
          let I := Σ r, FiniteWindowGroupedCutIndex r
          let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
          let dirs (p : I) := (K p).directions fun k => selectedPlaneDirections ∘ (p.2.1 k).2
          let tor (Y : SelectedPlaneWords) (p : I) :=
            finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L) Y p.2
          let plane (p : I) :=
            finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) V p.2
          nativeJetFamilyMass (fun p : I => (K p).degree) T κ a R R dirs (tor U-plane) ≤
            C₁*Δ + ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))*(C₂*e) := by
  obtain ⟨B₁,Γ₁,κ₁,_,hΓ₁,hκ₁,C₁,hC₁,hMove⟩ :=
    finiteWindowGroupedOrdinaryCut_differenceSeries_le_of_weightedInput P
  obtain ⟨B₂,Γ₂,Q,η,c,κ₂,_,hΓ₂,hQ,hη,hηCap,hc,hκ₂,C,hC,hWind⟩ :=
    finiteWindowGroupedOrdinaryCut_windingSeries_le_of_quarterReserve P ηmax hηmax
  let θ₁ := ENNReal.ofReal (2*(2*B₁/Γ₁))
  let θ₂ := ENNReal.ofReal (2*(2*B₂/Γ₂))
  let θ := max θ₁ θ₂
  let C₂ := ENNReal.ofReal (2+Q)*(1+C)*2
  refine ⟨max Γ₁ Γ₂,min κ₁ κ₂,η,c,θ,C₁,C₂,hΓ₁.trans (le_max_left ..),
    lt_min hκ₁ hκ₂,hη,hηCap,hc,max_lt_iff.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩,
    hC₁,by dsimp only [C₂]; finiteness,?_⟩
  intro i z κ a A j L hL D T R hκ hκ₀ hz hSide ha hA hRes hΓ hConn
    U V M e Δ he₀ he hΔ hSmall hM hPlane hPrice x hU hV hDef I K dirs tor plane
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  have h₁ : θ₁*(6*e) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (le_max_left θ₁ θ₂) le_rfl).trans hSmall
  let y := ∑' q, envelopeActivity A 1 j M q
  have hy : 2*y ≤ 6*e := (mul_le_mul' le_rfl hPrice).trans (mul_le_mul' (by norm_num) le_rfl)
  have h₂ : θ₂*(2*y) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (le_max_right θ₁ θ₂) hy).trans hSmall
  have hΓ₁' := le_max_left Γ₁ Γ₂
  have hΓ₂' := le_max_right Γ₁ Γ₂
  have hRoot (γ : ℝ) (hγ : γ ≤ max Γ₁ Γ₂) : a+4*Real.sqrt γ ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) (by norm_num))).trans hConn
  have hm := hMove i z κ a A j L hL hκ (hκ₀.trans (min_le_left ..))
    (hz.le.trans (by norm_num)) hSide ha hA hRes (hΓ₁'.trans hΓ) (hRoot Γ₁ hΓ₁')
    U V e Δ he₀ he hΔ h₁ hU hV hDef
  have hw := hWind i z κ a A j L hL hκ (hκ₀.trans (min_le_right ..)) hz hSide
    ha hA hRes (hΓ₂'.trans hΓ) (hRoot Γ₂ hΓ₂') V M hM hPlane h₂
  let w := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  let mass := nativeJetFamilyMass (m := 0) (fun p : I => (K p).degree) T κ a R R dirs
  have hActualInput : mass (tor U-tor V) ≤ C₁*Δ := hm
  have hBudget : 2*y + C*θ₂*(2*y)^2 ≤ (1+C)*(2*e) := by
    have hb : 2*y ≤ 2*e := mul_le_mul' le_rfl hPrice
    have hSmall₁ : θ₂*(2*y) ≤ 1 := h₂.trans (ENNReal.inv_le_one.mpr (by norm_num))
    rw [add_mul, one_mul, pow_two, mul_assoc C, ← mul_assoc θ₂]
    exact add_le_add hb (mul_le_mul' le_rfl ((mul_le_mul' hSmall₁ hb).trans_eq (one_mul _)))
  have hActualWinding : mass (tor V-plane) ≤ w*(C₂*e) := by
    refine hw.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hBudget)).trans_eq ?_)
    change w*(ENNReal.ofReal (2+Q)*((1+C)*(2*e))) = w*(C₂*e)
    dsimp only [C₂]
    ac_rfl
  exact (nativeJetFamilyMass_sub_le _ T κ a R R dirs (tor U) (tor V) plane).trans
    (add_le_add hActualInput hActualWinding)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
