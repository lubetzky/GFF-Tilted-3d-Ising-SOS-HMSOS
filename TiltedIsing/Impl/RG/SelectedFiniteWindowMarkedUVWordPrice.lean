-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVJointMass

/-! # The marked UV seed has a summable common word price -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The seed with the reserved degree weight controls each actual signed
grouped UV word at the working weight. The price is independent of the
cutoff, period and transfer, provided the joint seed and calibration
caps are shared. -/
theorem finiteWindowMarkedUV_groupedWords_of_commonPrice
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
    {m : ℕ} (B : Fin m → ℤˣ → ℂ) (κ ρ d : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hd : 1 ≤ d)
    (γ σ K A : ℝ≥0∞) (hσ : σ ≠ 0) (hσt : σ ≠ ⊤) (hK : K < ⊤) (hA : A < ⊤)
    (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d) :
    let P := packet7C3Parameters w.D
    let s := packet7InitialRadius w.D / 2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < (1:ℝ)*T) := ⟨by simpa using hT⟩
    let mass := nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ ((8*ρ)*d)
    let F := {f : ℕ // Even f ∧ 0 < f}
    let row (f : F) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
      finiteWindowMarkedUVRow w g top N f.property.2 B β i.1 i.2
    let e (f : ℕ) : ℝ≥0∞ := ((8 : ℝ≥0∞)⁻¹)^f * (K * ((σ^m)⁻¹ * A))
    ‖(g : ℂ) / P.discriminant‖ₑ ≤ γ →
    (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      ∏ i, B i (ω i)‖ₑ ≤ K) →
    referenceUV_uvJointMass γ σ mass ≤ A →
    (∑' f : F, ∑' _ : Fin f.val → Bool × Bool, e f.val) < ⊤ ∧
    ∃ V : ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val m,
      (∀ f β E, MeasurableSet E → HasSum (fun i => row f β i E) (V f β E)) ∧
      (∀ f β, nativeJetMass T κ ρ 1 1 (fun _ => []) (V f β) ≤ e f.val) := by
  classical
  intro P s T hs hT mass F row e hg hCal hMass
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < (1:ℝ)*T) := ⟨by simpa using hT⟩
  let C := K * ((σ^m)⁻¹ * A)
  have hC : C < ⊤ := ENNReal.mul_lt_top hK
    (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hσ)).lt_top hA)
  have hHalf (f : ℕ) : (4 : ℝ≥0∞)^f * ((8 : ℝ≥0∞)⁻¹)^f = ((2 : ℝ≥0∞)⁻¹)^f := by
    rw [← mul_pow]
    congr 1
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
    have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := (ENNReal.ofReal_ofNat 8).symm
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [h4, h8, h2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hValues : (∑' f : F, ∑' _ : Fin f.val → Bool × Bool, e f.val) < ⊤ := by
    have hSum (f : F) : (∑' _ : Fin f.val → Bool × Bool, e f.val) =
        ((2 : ℝ≥0∞)⁻¹)^f.val * C := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [Nat.cast_pow]
      norm_num
      rw [show e f.val = ((8 : ℝ≥0∞)⁻¹)^f.val * C by rfl, ← mul_assoc, hHalf]
    simp_rw [hSum]
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun f : ℕ => ((2 : ℝ≥0∞)⁻¹)^f * C)).trans_lt ?_
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr (by norm_num)) hC
  refine ⟨hValues,?_⟩
  obtain ⟨V,hSigned,_,hV⟩ := finiteWindowMarkedUV_groupedMass_of_jointSeed
    w g top N B κ (8*ρ) d hκ (by positivity) hd γ σ K A hσ hK hA hz hg hCal hMass
  let X := ∑' f : ℕ, ∑' r : ℕ, ‖(g : ℂ) / P.discriminant‖ₑ ^ r * mass r m f
  have hX : σ^m * X ≤ A := finitePreparedSeed_evaluatedSlice_le_of_jointDegree hMass hg m
  have hX' : X ≤ (σ^m)⁻¹ * A := by
    rw [← ENNReal.inv_mul_cancel_left (pow_ne_zero _ hσ) (ENNReal.pow_ne_top hσt) (b := X)]
    exact mul_le_mul' le_rfl hX
  refine ⟨V,hSigned,fun f β => ?_⟩
  have hBig :
      nativeJetMass T κ (8*ρ) 1 1 (fun _ => []) (V f β) ≤ C := by
    refine ((Finset.single_le_sum (f := fun b => nativeJetMass T κ (8*ρ) 1 1 (fun _ => []) (V f b))
      (fun b _ => zero_le) (Finset.mem_univ β)).trans (ENNReal.le_tsum (f := fun f : F => ∑ b,
        nativeJetMass T κ (8*ρ) 1 1 (fun _ => []) (V f b)) f)).trans ?_
    exact hV.trans (mul_le_mul' le_rfl hX')
  have hScale : nativeJetMass T κ ρ 1 1 (fun _ => []) (V f β) =
      ((8 : ℝ≥0∞)⁻¹)^f.val * nativeJetMass T κ (8*ρ) 1 1 (fun _ => []) (V f β) := by
    unfold nativeJetMass
    have hρPow : ρ^f.val = (8 : ℝ)⁻¹^f.val * (8*ρ)^f.val := by
      rw [← mul_pow]
      congr 1
      ring
    have hWeight : ENNReal.ofReal (ρ^f.val) =
        ((8 : ℝ≥0∞)⁻¹)^f.val * ENNReal.ofReal ((8*ρ)^f.val) := by
      rw [hρPow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_ofNat 8]
    simp only [Real.sqrt_one, one_pow, mul_one, div_one, hWeight, mul_assoc]
  rw [hScale]
  exact mul_le_mul' le_rfl hBig

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
