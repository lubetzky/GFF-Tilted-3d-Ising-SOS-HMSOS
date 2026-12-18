-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput

/-! # Fixed-window winding of the moving auxiliary pretrim -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The grouped pretrim cuts converge in total weighted variation as
the auxiliary period grows. Both shell geometries use the ratio of the
fixed physical window, and the winding term uses the stronger plane
exponent. -/
theorem finiteWindowAuxiliaryPretrim_tendsto_and_planeMass_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η : ℝ, ∃ θ : ℝ≥0∞,
      1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ θ < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ ρ L : ℝ)
        (hL : 0 < L) (N j : ℕ),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,N⟩
        let R := stagedScale j
        let z := zAt w g j
        let ζ := 1+zAt w g (j+1)
        let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
        0 ≤ κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ ρ →
        ‖z‖ < 1/4 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
        ∀ (t : ℝ≥0∞) (u : ℝ → ∀ q : SectorWord 0, VM q.1 0)
          (v : ∀ q : SectorWord 0, VM q.1 0),
          t ≠ 0 → t < ⊤ → θ*(6*t) ≤ (2 : ℝ≥0∞)⁻¹ →
          (let Side := {B : ℝ // 0 < B}
           let l : Filter Side := comap Subtype.val atTop
           let mass (B : Side) := WordMassAt w κ j B.val B.property
           ∃ E : PlaneInputIndex → ℝ≥0∞, (∑' p, envelopeActivity ρ 1 j E p) ≤ t ∧
             (∀ᶠ B in l, ∀ p, mass B (u B.val) p ≤ E p ∧ mass B v p ≤ E p) ∧
             ∀ p, Tendsto (fun B => mass B (u B.val-v) p) l (𝓝 0)) →
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
            (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
          let I := Σ r, FiniteWindowGroupedCutIndex r
          let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
          let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
          let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
            (nativePositionShellGeometryPAtRatio D j z) (finiteWindowOrdinaryAsPlaneWords v) p.2
          let defect (B : {B : ℝ // 0 < B}) :=
            let T := packet7InitialRadius D/2*B.val
            letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
            letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
            let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
              (selectedTorusGeometryAtRatio D z j B.val)
              (finiteWindowOrdinaryAsPlaneWords (u B.val)) p.2
            nativeJetFamilyMass (fun p : I => (K p).degree) T κ a R R dirs (tor-plane)
          Tendsto defect (comap Subtype.val atTop) (𝓝 0) ∧
            nativeJetPlaneFamilyMass (fun p : I => (K p).degree) (κ+η) a R R dirs plane < ⊤ := by
  obtain ⟨bp,Γp,κp,hbp,hΓp,hκp,Cp,hCp,Hplane⟩ :=
    finiteWindowGroupedOrdinaryCut_planeMass_le_of_wordPrice P
  obtain ⟨Γw,κw,η,c,θw,C₁,C₂,hΓw,hκw,hη,hηcap,hc,hθw,hC₁,hC₂,H⟩ :=
    finiteWindowGroupedOrdinaryCut_pretrimDefect_le_of_weightedRows P
      (min ηmax (κp/2)) (lt_min hηmax (half_pos hκp))
  let Γ := max Γw Γp
  let θp := ENNReal.ofReal (2*(bp/Γp))
  let θ := max θw θp
  have hΓ : 1 ≤ Γ := hΓw.trans (le_max_left ..)
  refine ⟨Γ,min κw (κp/2),η,θ,hΓ,lt_min hκw (half_pos hκp),hη,
    hηcap.trans (min_le_left ..),max_lt_iff.mpr ⟨hθw,ENNReal.ofReal_lt_top⟩,?_⟩
  intro i g κ ρ L hL N j D w R z ζ a hκ hκcap hρ hz hζ hDiv t u v
    ht₀ ht hSmall hMoving hPlane I K dirs plane defect
  let Side := {B : ℝ // 0 < B}
  let l : Filter Side := comap Subtype.val atTop
  let mass (B : Side) := WordMassAt w κ j B.val B.property
  let Δ (B : Side) := ∑' p, envelopeActivity ρ 1 j (mass B (u B.val-v)) p
  obtain ⟨E,hAct,hBounds,hDiff⟩ := hMoving
  have hΔ : Tendsto Δ l (𝓝 0) :=
    activity_tendsto_of_movingWords w κ ρ j u v E (hAct.trans_lt ht) hBounds hDiff
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  have ha : 0 < a := mul_pos hρpos
    (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have haBound : a ≤ 3*ρ/4 := by
    have hSqrt : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_left hSqrt hρpos.le]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have hRoot (γ : ℝ) (hγ : γ ≤ Γ) : a+4*Real.sqrt γ ≤ ρ := by
    have := Real.sqrt_le_sqrt hγ
    linarith
  let M := ordinaryPlaneWordMass (κ+η) j v
  obtain ⟨hM,hPrice⟩ := ordinaryPlaneWordMass_activity_le (κ+η) ρ hρpos j v t ht hPlane
  have hWord (r : ℕ) (p : FiniteWindowGroupedCutIndex r) (k : Fin (r+1)) :
      (∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x)
        ∂(finiteWindowOrdinaryAsPlaneWords v (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
          M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k)) :=
    (ordinaryPlaneWordMass_allocated (κ+η) j v p k).ge
  refine ⟨?_,?_⟩
  swap
  · let y := ∑' p, envelopeActivity ρ 1 j M p
    have hy : 2*y ≤ 6*t := (mul_le_mul' le_rfl hPrice).trans
      (mul_le_mul' (by norm_num) le_rfl)
    have hp : θp*(2*y) ≤ (2 : ℝ≥0∞)⁻¹ :=
      (mul_le_mul' (le_max_right θw θp) hy).trans hSmall
    have hκp' : κ+η ≤ κp := by linarith [hκcap.trans (min_le_right ..),hηcap.trans (min_le_right ..)]
    refine (Hplane i z (κ+η) a ρ j (by linarith) hκp' hz ha hρpos (by linarith)
      ((le_max_right Γw Γp).trans hGram) (hRoot Γp (le_max_right ..))
      _ M hM hWord hp).trans_lt ?_
    have hyFin := hPrice.trans_lt ht
    finiteness
  have hVal : Tendsto (fun B : Side => (B : ℝ)) l atTop := tendsto_comap
  have hScale : Tendsto (fun B : Side => R * B.val) l atTop :=
    hVal.const_mul_atTop (stagedScale_pos j)
  have hExp : Tendsto (fun B : Side => ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*B.val))))
      l (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp hScale).const_mul_atTop hc)
    simpa only [Function.comp_def, neg_mul, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  have hUpper : Tendsto (fun B => C₁*Δ B +
      ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*B.val)))*(C₂*t)) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      (ENNReal.Tendsto.const_mul hΔ (Or.inr hC₁.ne)).add
        (ENNReal.Tendsto.mul_const hExp (Or.inr (ENNReal.mul_lt_top hC₂ ht).ne))
  have hActivity (F : PlaneInputIndex → ℝ≥0∞) (hF : ∀ p, F p ≤ E p) :
      (∑' p, envelopeActivity ρ 1 j F p) ≤ t := by
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans hAct
    rcases p with ⟨f,m,β,χ⟩
    by_cases h : Even f ∧ 0 < f ∧ m ≤ 2
    · simpa only [envelopeActivity, ite_eq_left h] using
        mul_le_mul' (show _ ≤ _ from le_rfl) (hF ⟨f,m,β,χ⟩)
    · simp [envelopeActivity,h]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hBounds,hScale.eventually_ge_atTop 1,(tendsto_order.mp hΔ).2 t (pos_iff_ne_zero.mpr ht₀)]
    with B hBoundsB hSide hDiff
  have hSub : finiteWindowOrdinaryAsPlaneWords (u B.val) - finiteWindowOrdinaryAsPlaneWords v =
      finiteWindowOrdinaryAsPlaneWords (u B.val-v) := by
    funext f m β χ
    cases m <;> simp [finiteWindowOrdinaryAsPlaneWords]
  apply H i z κ a ρ j B.val B.property hκ (hκcap.trans (min_le_left ..)) hz hSide ha.le hρpos
    (by linarith) ((le_max_left Γw Γp).trans hGram) (hRoot Γw (le_max_left ..)) _ _ M t (Δ B)
    ht₀ ht (hDiff.trans ht) ((mul_le_mul' (le_max_left θw θp) le_rfl).trans hSmall) hM hWord hPrice
  · exact hActivity _ (fun p => (hBoundsB p).1)
  · exact hActivity _ (fun p => (hBoundsB p).2)
  · rw [hSub]
    exact le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
