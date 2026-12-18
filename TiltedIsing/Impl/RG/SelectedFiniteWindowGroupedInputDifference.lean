-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedWindingSeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowAtRatioDifferenceMass

/-! # Changes of the incoming words in the grouped pretrim series -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed difference of two ordinary cuts on the same torus and
at the same incoming ratio is bounded by marking one changed slot.
A relative envelope for the input difference charges it once per cut. -/
theorem finiteWindowGroupedOrdinaryCut_difference_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ a →
      ∀ {r : ℕ} (p : FiniteWindowGroupedCutIndex r) (U V : SelectedPlaneWords)
        (M : PlaneInputIndex → ℝ≥0∞) (δ : ℝ≥0∞),
        let q k := finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k)
        (∀ k, M (q k) < ⊤) →
        (∀ k, torusReceivingWordMass T κ j U (q k) ≤ M (q k)) →
        (∀ k, torusReceivingWordMass T κ j V (q k) ≤ M (q k)) →
        (∀ k, torusReceivingWordMass T κ j (U-V) (q k) ≤ δ*M (q k)) →
        let K := finiteWindowGroupedCut p.1 p.2
        let d k := selectedPlaneDirections ∘ (p.1 k).2
        let cut Y := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L) Y p
        nativeJetMass T κ a R R (K.directions d) (cut U-cut V) ≤
          δ * (r+1 : ℕ) * finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.1 p.2 := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := selectedFiniteWindowSubset_differenceMass_le_atRatio P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i z κ a j L hL D T R hκ hcap hz hside ha r p U V M δ q hM hU hV hDiff K d cut
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let u (k : Fin (r+1)) := U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0
  let v (k : Fin (r+1)) := V (p.1 k).1.val 0 (p.1 k).2 Fin.elim0
  let mass (k : Fin (r+1)) (μ : VM (p.1 k).1.val 0) :=
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation
  have hu : ∀ k, mass k (u k) ≤ M (q k) := hU
  have hv : ∀ k, mass k (v k) ≤ M (q k) := hV
  have hδ : ∀ k, mass k (u k-v k) ≤ δ*M (q k) := hDiff
  have hslots (k : Fin (r+1)) : Nonempty (Fin (p.1 k).1.val ⊕ Fin 0) :=
    ⟨.inl ⟨0, (p.1 k).1.property.2⟩⟩
  let (k : Fin (r+1)) : IsFiniteMeasure (u k).variation := by
    let := hslots k
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x =>
      referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (R • x)).trans_lt ((hu k).trans_lt (hM k))
  let (k : Fin (r+1)) : IsFiniteMeasure (v k).variation := by
    let := hslots k
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x =>
      referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (R • x)).trans_lt ((hv k).trans_lt (hM k))
  have hRaw := H i z κ j L hL hκ hcap hz hside K 0 d
    (fun k l => selectedPlaneDirections_length_le_two ((p.1 k).2 l))
    (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0) u v ((r+1 : ℂ)⁻¹) a ha
    (fun k => (p.1 k).1.property.2) (fun k => (hu k).trans_lt (hM k))
    (fun k => (hv k).trans_lt (hM k))
  have hProd (l : Fin (r+1)) :
      (∏ k, mass k (if k = l then u k-v k else if k < l then u k else v k)) ≤ δ * ∏ k, M (q k) := by
    let changed (k : Fin (r+1)) :=
      mass k (if k = l then u k-v k else if k < l then u k else v k)
    have hAt : changed l ≤ δ*M (q l) := by simpa only [changed, ite_eq_left rfl, ite_true] using hδ l
    have hOther (k : Fin (r+1)) (hk : k ∈ Finset.univ.erase l) : changed k ≤ M (q k) := by
      dsimp only [changed]
      rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
      split_ifs
      · exact hu k
      · exact hv k
    calc
      _ = changed l * ∏ k ∈ Finset.univ.erase l, changed k :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
      _ ≤ (δ*M (q l)) * ∏ k ∈ Finset.univ.erase l, M (q k) :=
        mul_le_mul' hAt (Finset.prod_le_prod hOther)
      _ = _ := by
        rw [mul_assoc]
        exact congrArg (δ * ·) (Finset.mul_prod_erase Finset.univ (fun k => M (q k)) (Finset.mem_univ l))
  have hSum :
      (∑ l : Fin (r+1), ∏ k, mass k (if k = l then u k-v k else if k < l then u k else v k)) ≤
        (r+1 : ℕ) * (δ * ∏ k, M (q k)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hProd l)
  have hWeight :
      ENNReal.ofReal (a^K.degree*(Real.sqrt R)^K.degree*
          R^(ordinaryJetOrder (K.directions d)+0) / R^2) =
        ENNReal.ofReal (1/R^2) *
          ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions d))) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/R^2)]
    congr 1
    simp only [mul_pow, Nat.add_zero]
    ring
  unfold nativeJetMass
  rw [hWeight, mul_assoc]
  refine (mul_le_mul' le_rfl hRaw).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hSum)).trans_eq ?_
  unfold finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice finiteWindowRetainedCutFactor
  dsimp only [R, K, d, q]
  simp only [pow_zero]
  ac_rfl

/-- A single input error controls the complete pretrim difference on
one torus. The smallness budget includes the slot count at each order. -/
theorem finiteWindowGroupedOrdinaryCut_differenceSeries_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ a → 0 < A →
      a ≤ A/2 → Γ ≤ (A/2)^2 → a+4*Real.sqrt Γ ≤ A →
      ∀ (U V : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞) (δ : ℝ≥0∞),
        (∀ q, M q < ⊤) →
        (∀ q, torusReceivingWordMass T κ j U q ≤ M q) →
        (∀ q, torusReceivingWordMass T κ j V q ≤ M q) →
        (∀ q, torusReceivingWordMass T κ j (U-V) q ≤ δ*M q) →
        let t := ENNReal.ofReal (2*(2*B/Γ))
        let x := ∑' q, envelopeActivity A 1 j M q
        t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
          let K := finiteWindowGroupedCut p.2.1 p.2.2
          let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
          let cut Y := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L) Y p.2
          nativeJetMass T κ a R R (K.directions dirs) (cut U-cut V)) ≤
          δ * (3*(x+C*t*(2*x)^2)) := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedOrdinaryCut_difference_le_of_wordPrice P
  obtain ⟨C,hC,hSeries⟩ := finiteWindowGroupedOrdinaryWindingPrice_series_le
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,C,hC,?_⟩
  intro i z κ a A j L hL D T R hκ hcap hz hside ha hA haA hΓA hConn U V M δ hM hU hV hδ t x hSmall
  let price (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    ENNReal.ofReal (2*(p.1 : ℝ)+1) *
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2
  calc
    _ ≤ ∑' p, δ*price p := by
      refine ENNReal.tsum_le_tsum fun p =>
        (H i z κ a j L hL hκ hcap hz hside ha p.2 U V M δ
          (fun _ => hM _) (fun _ => hU _) (fun _ => hV _) (fun _ => hδ _)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) p.1]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul' le_rfl ((hSeries j a A B Γ 1 ha hA hB.le hΓ zero_le_one
        haA hΓA hConn M hSmall).trans_eq ?_)
      change ENNReal.ofReal (2+1) * (x+C*t*(2*x)^2) = 3 * (x+C*t*(2*x)^2)
      norm_num

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
