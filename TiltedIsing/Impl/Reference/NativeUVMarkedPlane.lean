-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVTwoLegLimit
public import TiltedIsing.Impl.Reference.NativeUVWordFamily
public import TiltedIsing.Impl.Reference.LabelledComparisonNorm
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import all TiltedIsing.Impl.Reference.PositionShellMassLimit
import Mathlib.Tactic

/-! # Weighted plane comparison for pinned UV source words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem markedEnvelope_tsum_le (M : ℝ) :
    (∑' l : NativeUVMarkedIndex,
      ENNReal.ofReal M * ((8 : ℝ≥0∞)⁻¹ ^ l.1.val * (2 : ℝ≥0∞)⁻¹ ^ l.2.1)) ≤
      ENNReal.ofReal M * 6 := by
  let f (l : NativeCenteredZeroIndex) := ENNReal.ofReal M * match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  exact (ENNReal.tsum_comp_le_tsum_of_injective
    (f := (Sum.inl : NativeUVMarkedIndex → NativeCenteredZeroIndex)) Sum.inl_injective f).trans
    (nativeCenteredZeroEnvelope_tsum_le M)

/-- A common per-word bound in the stronger spatial norm controls a marked
family in the weaker norm, including summation over order and degree. -/
private theorem marked_weightedComparison_of_envelope
    (t κ ρ M : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hρ : 1 ≤ ρ)
    (U : ℝ → ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hlim : ∀ l, Tendsto (fun L => (U L l - V l).variation univ) atTop (𝓝 0)) :
    let price (l : NativeUVMarkedIndex) := ENNReal.ofReal (ρ ^ l.1.val)
    let envelope (l : NativeUVMarkedIndex) :=
      ENNReal.ofReal M * ((8 : ℝ≥0∞)⁻¹ ^ l.1.val * (2 : ℝ≥0∞)⁻¹ ^ l.2.1)
    (∀ (L : ℝ) (hL : 1 ≤ t*L) (l : NativeUVMarkedIndex),
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      price l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L l).variation) ≤ envelope l) →
    (∑' l, price l * (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation)) ≤
      ENNReal.ofReal M * 6 ∧
    Tendsto (fun L : ℝ => ∑' l, price l * if hL : 1 ≤ t*L then
        letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L l - V l).variation
      else 0) atTop (𝓝 0) := by
  intro price envelope hU
  have hE : (∑' l, envelope l) ≤ ENNReal.ofReal M * 6 := markedEnvelope_tsum_le M
  have hEf : (∑' l, envelope l) < ⊤ := hE.trans_lt (by finiteness)
  have hPlane (l : NativeUVMarkedIndex) :
      price l * (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation) ≤ envelope l :=
    receivingPlane_steinerMass_le_of_tendsto ht hκ.le (fun L => U L l) (V l) (hlim l)
      _ _ ENNReal.ofReal_ne_top (fun L hL => hU L hL l)
  refine ⟨(ENNReal.tsum_le_tsum hPlane).trans hE, ?_⟩
  let err (L : ℝ) (l : NativeUVMarkedIndex) :=
    if hL : 1 ≤ t*L then
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L l - V l).variation
    else 0
  have hstrong (L : ℝ) (hL : 1 ≤ t*L) (l : NativeUVMarkedIndex) :
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      price l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L l - V l).variation) ≤
        envelope l + envelope l := by
    letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
    let S := referenceUV_torusSteinerWeight (I := Fin l.1.val ⊕ Fin 1) (t*L) κ
    calc
      _ ≤ price l * (∫⁻ x, S x ∂((U L l).variation + (V l).variation)) :=
        mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
      _ = price l * (∫⁻ x, S x ∂(U L l).variation) +
          price l * (∫⁻ x, S x ∂(V l).variation) := by rw [lintegral_add_measure, mul_add]
      _ ≤ _ := add_le_add (hU L hL l) ((mul_le_mul' le_rfl
        (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar (t*L) κ hκ.le))).trans
        (hPlane l))
  have hsum : (∑' l, (envelope l + envelope l)) < ⊤ := by
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hEf, hEf⟩
  apply tendsto_massSum_zero_of_envelope (fun L l => price l * err L l)
    (fun l => envelope l + envelope l) hsum
  · refine Eventually.of_forall fun L l => ?_
    unfold err
    split
    · rename_i hL
      apply le_trans (mul_le_mul' le_rfl (lintegral_mono ?_)) (hstrong L hL l)
      intro x
      unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      apply ENNReal.ofReal_le_ofReal
      gcongr
      · exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
      · linarith
    · simp
  · intro l
    have hp : 1 ≤ price l := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
    have hErr : Tendsto (fun L => err L l) atTop (𝓝 0) :=
      steinerVariation_half_tendsto ht hκ (fun L => U L l) (V l) (hlim l)
        (envelope l + envelope l) (ne_top_of_le_ne_top hsum.ne (ENNReal.le_tsum
          (f := fun k => envelope k + envelope k) l)) (fun L hL =>
        (le_mul_of_one_le_left' hp).trans (hstrong L hL l))
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hErr (a := price l)
      (Or.inr ENNReal.ofReal_ne_top)

/-- The fixed-period, source-pinned C.3 family admits an aligned plane
family in the working spatial and degree weights. The room in the UV
mass estimate pays for the sum over degrees and coupling orders. -/
theorem nativeUV_markedPlaneComparison_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
      ∀ (w : K) (top : NativeUVC3TopDilation),
      ∃ U : (L : Ici (1 : ℝ)) → (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin 1 → Bool) →
          (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ,
        (∀ (L : Ici (1 : ℝ)) f hf χ β r,
          let hL : 0 < L.val := zero_lt_one.trans_le L.property
          letI : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M => VectorMeasure.etvDist (U L f hf χ β r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ β (.inr 0)))
            atTop (𝓝 0)) ∧
        ∀ χ (z q : ℂ), ‖z‖ ≤ d → ∀ t : ℝ, 0 < t →
        ∃ V : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ,
          let u L := nativeUVMarkedMeasure z q (fun f hf β r =>
            U ⟨max 1 (t*L), le_max_left _ _⟩ f hf χ β r)
          (∑' l, ENNReal.ofReal (ρ ^ l.1.val) *
            (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation)) ≤
              ENNReal.ofReal (C * ‖z‖ * ‖q‖) ∧
          Tendsto (fun L => nativeJetFamilyMassAt (fun l : NativeUVMarkedIndex => l.1.val)
            (t*L) (κ/2) ρ 1 1 (fun _ _ => []) (fun l => u L l - V l)) atTop (𝓝 0) := by
  obtain ⟨η, d, C, hη, hd, hC, hMass⟩ :=
    nativeUV_markedPeriodMass_on_compact K hK hpos (8*ρ) (by positivity [zero_lt_one.trans_le hρ])
  refine ⟨η/2, d/2, 12*C, half_pos hη, half_pos hd, by positivity, ?_⟩
  intro w top
  have hFamily (L : Ici (1 : ℝ)) :=
    letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
    hMass w L (zero_lt_one.trans_le L.property) L.property
  choose U hCut hBudget using hFamily
  have hU (L : Ici (1 : ℝ)) (f : ℕ) (hf : 2 ≤ f ∧ Even f) (χ : Fin 1 → Bool)
      (β : Fin f → Bool × Bool) (r : ℕ) :
      let hL : 0 < L.val := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M => VectorMeasure.etvDist (U L f hf χ β r)
        (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ β (.inr 0)))
        atTop (𝓝 0) := by
    dsimp only
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hCut L f hf χ β r top) (fun _ => zero_le) (fun M => ?_)
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono fun _ => nativeUVWeight_one_le η hη.le _
  refine ⟨U, hU, ?_⟩
  intro χ z q hz t ht
  let p (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 (t*L), le_max_left _ _⟩
  have hp : Tendsto p atTop atTop := tendsto_Ici_atTop.mpr
    (tendsto_atTop_mono (fun L => le_max_right (1 : ℝ) (t*L)) (tendsto_id.const_mul_atTop ht))
  let u L := nativeUVMarkedMeasure z q (fun f hf β r => U (p L) f hf χ β r)
  have hPlane (l : NativeUVMarkedIndex) :=
    nativeUVMarked_tendsto_of_cutoffLimits K hK hpos top w l.1.property.1 χ l.2.2 (l.2.1+1)
      (fun L => U L l.1.val l.1.property χ l.2.2 (l.2.1+1))
      (fun L => hU L l.1.val l.1.property χ l.2.2 (l.2.1+1))
  choose V hVol using hPlane
  let v (l : NativeUVMarkedIndex) := (z^(l.2.1+1) * q) • V l
  have hLim (l : NativeUVMarkedIndex) :
      Tendsto (fun L => (u L l - v l).variation univ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul ((hVol l).comp hp)
      (a := ‖z^(l.2.1+1)*q‖ₑ) (Or.inr (enorm_ne_top : ‖z^(l.2.1+1)*q‖ₑ ≠ ⊤))
    simpa only [mul_zero, u, v, nativeUVMarkedMeasure, ← smul_sub, VectorMeasure.variation_smul,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm, VectorMeasure.etvDist,
      Function.comp_apply] using h
  have hz₂ : ‖(2 : ℂ)*z‖ ≤ d := by
    rw [norm_mul, Complex.norm_two]
    linarith
  have hStrong (L : ℝ) (hL : 1 ≤ t*L) (l : NativeUVMarkedIndex) :
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      ENNReal.ofReal (ρ ^ l.1.val) *
        (∫⁻ x, referenceUV_torusSteinerWeight (t*L) (η/2) x ∂(u L l).variation) ≤
        ENNReal.ofReal (2*C*‖z‖*‖q‖) *
          ((8 : ℝ≥0∞)⁻¹ ^ l.1.val * (2 : ℝ≥0∞)⁻¹ ^ l.2.1) := by
    letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
    letI : Fact (0 < (1 : ℝ)*(t*L)) := ⟨by simpa using (Fact.out : 0 < t*L)⟩
    let Y f hf β r := U ⟨t*L, hL⟩ f hf χ β r
    let U₂ := nativeUVMarkedMeasure ((2 : ℂ)*z) q Y
    let E := nativeJetMass (t*L) (η/2) (8*ρ) 1 1 (fun _ => []) (U₂ l)
    have hE : E ≤ ENNReal.ofReal (2*C*‖z‖*‖q‖) := by
      have hBound := nativeUVMarkedMeasure_mass_le (t*L) (η/2) (8*ρ) (half_pos hη).le
        ((2 : ℂ)*z) q Y
      rw [show 2*(η/2) = η by ring] at hBound
      refine (ENNReal.le_tsum (f := fun k => nativeJetMass (t*L) (η/2) (8*ρ) 1 1
        (fun _ => []) (U₂ k)) l).trans (hBound.trans ?_)
      rw [← ofReal_norm]
      refine (mul_le_mul' (le_rfl (a := ENNReal.ofReal ‖q‖))
        (show _ ≤ ENNReal.ofReal (C * ‖(2 : ℂ)*z‖) from ?_)).trans_eq ?_
      · refine le_trans ?_ (hBudget ⟨t*L,hL⟩ ((2 : ℂ)*z) hz₂)
        apply ENNReal.tsum_le_tsum
        intro r
        apply mul_le_mul' le_rfl
        apply ENNReal.tsum_le_tsum
        intro f
        split_ifs with hf
        · apply mul_le_mul' le_rfl
          exact Finset.single_le_sum (f := fun χ' => ∑ β, ∫⁻ y,
            nativeUVWeight η (referenceUV_toSquareTorus (t*L) ∘ y)
              ∂(U ⟨t*L,hL⟩ f hf χ' β (r+1)).variation)
            (fun _ _ => zero_le) (Finset.mem_univ χ)
        · rfl
      · rw [← ENNReal.ofReal_mul (norm_nonneg _), norm_mul, Complex.norm_two]
        congr 1
        ring
    let A := (8 : ℝ≥0∞)⁻¹ ^ l.1.val * (2 : ℝ≥0∞)⁻¹ ^ (l.2.1+1)
    have hPow : U₂ l = ((2 : ℂ)^(l.2.1+1)) • u L l := by
      simp only [U₂, u, nativeUVMarkedMeasure, mul_pow, mul_assoc, smul_smul, Y, p,
        max_eq_right hL]
    have hCancel : A * E = ENNReal.ofReal (ρ ^ l.1.val) *
        (∫⁻ x, referenceUV_torusSteinerWeight (t*L) (η/2) x ∂(u L l).variation) := by
      dsimp only [E]
      rw [hPow, nativeJetMass_smul_eq, ← ofReal_norm, norm_pow, Complex.norm_two]
      simp only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul, mul_pow]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 ^ l.1.val),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      dsimp only [A]
      rw [← ENNReal.inv_pow, ← ENNReal.inv_pow]
      calc
        _ = (((8 : ℝ≥0∞)^l.1.val)⁻¹ * (8 : ℝ≥0∞)^l.1.val) *
            (((2 : ℝ≥0∞)^(l.2.1+1))⁻¹ * (2 : ℝ≥0∞)^(l.2.1+1)) *
            (ENNReal.ofReal (ρ^l.1.val) *
              (∫⁻ x, referenceUV_torusSteinerWeight (t*L) (η/2) x ∂(u L l).variation)) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel (by positivity) (by finiteness),
          ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul, one_mul]
    rw [← hCancel]
    refine (mul_le_mul' le_rfl hE).trans ?_
    rw [mul_comm]
    apply mul_le_mul' le_rfl
    apply mul_le_mul' le_rfl
    rw [pow_succ]
    exact mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (by norm_num))
  obtain ⟨hMassV, hCmp⟩ := marked_weightedComparison_of_envelope t (η/2) ρ
    (2*C*‖z‖*‖q‖) ht (half_pos hη) hρ u v hLim hStrong
  refine ⟨v, ?_, ?_⟩
  · simp only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C*‖z‖*‖q‖)] at hMassV
    convert hMassV using 2 <;> ring
  · refine hCmp.congr' ?_
    filter_upwards [(tendsto_id.const_mul_atTop ht).eventually (eventually_ge_atTop 1)] with L hL
    change 1 ≤ t*L at hL
    have hT : 0 < t*L := zero_lt_one.trans_le hL
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hT, dite_eq_left hL,
      nativeJetFamilyMass, nativeJetMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul, u, p]

end TiltedIsing.Impl.Reference.Packet7R1
