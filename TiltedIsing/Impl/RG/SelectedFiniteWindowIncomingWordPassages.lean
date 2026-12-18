-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm

/-! # Incoming word comparisons on the positive physical periods -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem envelopeActivity_unweighted_lt_top (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (j : ℕ) (M : PlaneInputIndex → ℝ≥0∞)
    (h : (∑' p, envelopeActivity ρ δ j M p) < ⊤) :
    (∑' p, envelopeActivity ρ 1 j M p) < ⊤ := by
  let C := max 1 δ⁻¹
  have hC : 1 ≤ C := le_max_left ..
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hMul : 1 ≤ C * δ := by
    rw [← inv_mul_cancel₀ hδ.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hδ.le
  have hPoint (p : PlaneInputIndex) :
      envelopeActivity ρ 1 j M p ≤ ENNReal.ofReal (C^2) * envelopeActivity ρ δ j M p := by
    obtain ⟨f,m,β,χ⟩ := p
    by_cases hp : Even f ∧ 0 < f ∧ m ≤ 2
    · let R := ((2 : ℝ)^j)⁻¹
      let A := (ρ * Real.sqrt R)^f * R^(ordinaryJetOrder (selectedPlaneDirections ∘ β)+m) / R^2
      have hA : 0 ≤ A := by dsimp [A,R]; positivity
      have hCoeff : A * (1 : ℝ)^m / (m.factorial : ℝ) ≤
          C^2 * (A * δ^m / (m.factorial : ℝ)) := by
        have hCD : 1 ≤ C^2 * δ^m := by
          calc
            1 ≤ (C*δ)^m := one_le_pow₀ hMul
            _ = C^m * δ^m := mul_pow _ _ _
            _ ≤ C^2 * δ^m := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hC hp.2.2) (pow_nonneg hδ.le _)
        rw [one_pow, mul_one, ← mul_div_assoc, mul_left_comm]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hA hCD) (by positivity)
      simp only [envelopeActivity,ite_eq_left hp]
      change ENNReal.ofReal (A * 1^m / (m.factorial : ℝ)) * M ⟨f,m,β,χ⟩ ≤
        ENNReal.ofReal (C^2) * (ENNReal.ofReal (A * δ^m / (m.factorial : ℝ)) * M ⟨f,m,β,χ⟩)
      rw [← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hCpos.le 2)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) le_rfl
    · simp only [envelopeActivity,ite_eq_right hp,mul_zero,le_rfl]
  refine (ENNReal.tsum_le_tsum hPoint).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- Incoming priced words with the physical-period table extended by zero
outside its eventual bound. This extension is used only to supply a
finite-variation table on the whole positive-period domain. -/
structure FiniteWindowIncomingWordPassages (D : AdaptedInfraredCutoffData)
    (g κ κ' ρ B : ℝ) (j : ℕ) (a : Fin 3 → Bool → ℂ) where
  cutoff : Window → SelectedPlaneWords
  physical : {L : ℝ // 0 < L} → SelectedPlaneWords
  plane : SelectedPlaneWords
  price : PlaneInputIndex → ℝ≥0∞
  price_lt_top : ∀ p, price p < ⊤
  activity_lt_top : (∑' p, envelopeActivity ρ 1 j price p) < ⊤
  ordinary_small : ENNReal.ofReal B * (∑' p, envelopeActivity ρ 0 j price p) < 1
  plane_le : ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 →
    (∫⁻ x, referencePlanar_steinerWeight (κ') (((2 : ℝ)^j)⁻¹ • x)
      ∂(plane p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ price p
  physical_le : ∀ L : {L : ℝ // 0 < L}, ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 →
    let T := packet7InitialRadius D/2*L.val
    letI : Fact (0 < ((2 : ℝ)^j)⁻¹*T) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    torusReceivingWordMass T κ' j (physical L) p ≤ price p
  cutoff_rows :
    ∀ᶠ L : {L : ℝ // 0 < L} in comap Subtype.val atTop,
      let T := packet7InitialRadius D/2*L.val
      letI : Fact (0 < ((2 : ℝ)^j)⁻¹*T) := ⟨mul_pos (stagedScale_pos j)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      (∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L.val,L.property,N⟩
        (∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 →
          torusReceivingWordMass T κ' j (cutoff w) p ≤ price p) ∧ P267ConservingSectorJetsAt w g j (cutoff w) a) ∧
      ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 → Tendsto (fun N =>
        VectorMeasure.etvDist (cutoff ⟨D,L.val,L.property,N⟩ p.1 p.2.1 p.2.2.1 p.2.2.2)
          (physical L p.1 p.2.1 p.2.2.1 p.2.2.2)) atTop (𝓝 0)
  period_tendsto : ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 → Tendsto
    (fun L : {L : ℝ // 0 < L} =>
      let T := packet7InitialRadius D/2*L.val
      letI : Fact (0 < ((2 : ℝ)^j)⁻¹*T) := ⟨mul_pos (stagedScale_pos j)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      torusReceivingWordMass T κ j (physical L - plane) p) (comap Subtype.val atTop) (𝓝 0)

/-- The fixed-depth invariant supplies the exact incoming tables and
their price to the positive-depth retained-cut estimates. -/
theorem P267MarkedRowsAt.exists_incomingWordPassages
    {D : AdaptedInfraredCutoffData} {g κ κ' ρ B : ℝ} {j : ℕ} {a : Fin 3 → Bool → ℂ}
    (h : P267MarkedRowsAt D g κ κ' ρ B j a) :
    Nonempty (FiniteWindowIncomingWordPassages D g κ κ' ρ B j a) := by
  classical
  obtain ⟨_,_,hρ,_,δ,M,U,V,Y,hδ,hM,hAct,hSmall,hPlane,hPhysical,hPeriod⟩ := h
  let Side := {L : ℝ // 0 < L}
  let ell : Filter Side := comap Subtype.val atTop
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : Side) := packet7InitialRadius D/2*L.val
  let mass (L : Side) (W : SelectedPlaneWords) (p : PlaneInputIndex) :=
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    torusReceivingWordMass (T L) κ' j W p
  let good (L : Side) := ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 → mass L (V L.val) p ≤ M p
  let V' (L : Side) : SelectedPlaneWords := if good L then V L.val else 0
  have hVal : Tendsto (Subtype.val : Side → ℝ) ell atTop := tendsto_comap
  have hGood : ∀ᶠ L in ell, good L := ((hVal.eventually hPhysical).mono fun L hL p he hf hm =>
    (hL L.property).1 p ⟨he,hf,hm⟩)
  have hV : ∀ᶠ L in ell, V' L = V L.val := hGood.mono fun L h => ite_eq_left h
  have h0 : (∑' p, envelopeActivity ρ 0 j M p) ≤ ∑' p, envelopeActivity ρ δ j M p := by
    apply ENNReal.tsum_le_tsum
    rintro ⟨f,m,β,col⟩
    cases m with
    | zero => simp only [envelopeActivity,pow_zero,mul_one,le_rfl]
    | succ m => by_cases hp : Even f ∧ 0 < f ∧ m+1 ≤ 2 <;>
        simp [envelopeActivity,hp,zero_pow (Nat.succ_ne_zero m)]
  refine ⟨⟨U,V',Y,M,hM,envelopeActivity_unweighted_lt_top ρ δ hρ hδ j M hAct,
    (mul_le_mul' le_rfl h0).trans_lt hSmall,fun p he hf hm => hPlane p ⟨he,hf,hm⟩,?_,?_,?_⟩⟩
  · intro L p he hf hm
    change mass L (V' L) p ≤ M p
    by_cases h : good L
    · simpa only [V',ite_eq_left h] using h p he hf hm
    · obtain ⟨f,m,β,col⟩ := p
      simp only [V',ite_eq_right h,mass,torusReceivingWordMass,Pi.zero_apply,VectorMeasure.variation_zero,
        lintegral_zero_measure,zero_le]
  · filter_upwards [hVal.eventually hPhysical,hV] with L hL hEq
    refine ⟨(hL L.property).2.1.mono fun N hN => ⟨fun p he hf hm => hN.1 p ⟨he,hf,hm⟩,hN.2⟩,?_⟩
    intro p he hf hm
    rw [hEq]
    exact (hL L.property).2.2 p ⟨he,hf,hm⟩
  · intro p he hf hm
    refine ((hPeriod p ⟨he,hf,hm⟩).comp hVal).congr' (hV.mono fun L hL => ?_)
    simp only [Function.comp_apply,dite_eq_left L.property,hL]
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
