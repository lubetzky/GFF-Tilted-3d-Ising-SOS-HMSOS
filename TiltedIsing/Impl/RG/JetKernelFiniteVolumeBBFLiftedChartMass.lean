-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedFiberMass
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedMass
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # The winding mass in the normalized chart -/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The engineering bound applies to an arbitrary signed selected
coefficient, with the same factorial and half-scale weight as before. -/
theorem finiteVolumeBBFOutputFactor_weighted_le
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w x, ‖τ w x‖ = 1) (κ ρ s cΓ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) (u : ℂ) :
    finiteVolumeJetChartWeight Γ κ ρ (s / 2) ⟨n, α, x⟩ *
        ‖finiteVolumeBBFOutputFactor Γ τ ρ s cΓ ζ r q n α x * u‖ ≤
      (4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) * (Real.sqrt cΓ / ρ) ^ (2 * q)) *
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 x)) *
        (‖u‖ / ((n + 2).factorial : ℝ)) := by
  let f := n + 2
  let c : ℂ := ((ρ ^ (2 * q + f) * (Real.sqrt s) ^ (2 * q + f) : ℝ) : ℂ) *
    (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')))))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  let z := c⁻¹ * u
  have hz : c * z = u := by
    dsimp only [z]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hspatial : finiteVolumeJetBBFPositionWeight Γ κ (s / 2) (Fin.cons 0 x) ≤
      finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 x) := by
    unfold finiteVolumeJetBBFPositionWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg _))) hκ)
  obtain ⟨k, hk⟩ := heven
  have hf : f = 2 * k := by dsimp only [f]; omega
  have hhalf : f / 2 = k := by omega
  have hbound := jetKernelOneStep_engineering_jet_le (r + 1) q k (jetWordOrder α)
    ρ s cΓ ζ z hρ hs hcΓ hζ
  rw [← hf] at hbound
  change _ ≤ _ * (s ^ 2)⁻¹ * ‖c * z‖ at hbound
  rw [hz, ← hhalf] at hbound
  have hnorm : ‖finiteVolumeBBFOutputFactor Γ τ ρ s cΓ ζ r q n α x * u‖ =
      ‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖ := by
    change ‖(((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ (f / 2)) *
      (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j))⁻¹ * c⁻¹ * u‖ = _
    simp only [norm_mul, norm_inv, norm_prod, finiteVolumeBBFLegGauge_norm Γ τ hτ,
      Finset.prod_const_one, inv_one, one_mul, z, mul_assoc]
  rw [hnorm]
  let W t := finiteVolumeJetBBFPositionWeight Γ κ t (Fin.cons 0 x)
  let C := 4 / ((r + 1).factorial : ℝ) *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ f * (Real.sqrt cΓ / ρ) ^ (2 * q)
  change (ρ ^ f * (s / 2) ^ (((n : ℝ) + 2) / 2 - 2) / (f.factorial : ℝ) *
    ((s / 2) ^ jetWordOrder α * W (s / 2))) *
      (‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖) ≤
    C * ((s ^ 2)⁻¹ * W s) * (‖u‖ / (f.factorial : ℝ))
  have hcast : (f : ℝ) = (n : ℝ) + 2 := by simp only [f, Nat.cast_add, Nat.cast_ofNat]
  rw [← hcast]
  calc
    _ = (W (s / 2) / (f.factorial : ℝ)) *
      ((ρ ^ f * (s / 2) ^ ((f : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (f / 2)‖ *
        ‖((r + 1).factorial : ℂ)⁻¹‖) * (s / 2) ^ jetWordOrder α * ‖z‖) := by ring
    _ ≤ (W s / (f.factorial : ℝ)) * (C * (s ^ 2)⁻¹ * ‖u‖) :=
      mul_le_mul (div_le_div_of_nonneg_right hspatial (by positivity)) hbound
        (by positivity) (by dsimp only [W, finiteVolumeJetBBFPositionWeight]; positivity)
    _ = _ := by ring

/-- Removing the unit Wick signs and bounding by the sum of absolute
channels keeps the full residual determinant difference inside each
history. -/
theorem finiteVolumeBBFWordDefectOfMatrices_norm_le
    {L U : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → U) → ℂ)
    (v : Fin (q + q + n) → L × U) (Cq C : Matrix (Fin q) (Fin q) ℂ) :
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let I (h : H) (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    ‖finiteVolumeBBFWordDefectOfMatrices a K v Cq C‖ ≤
      ∑ h : H, ‖jetKernelOneStepInputProduct a K v *
        (contractionCovarianceProduct C h.2.val * (I h Cq - I h C))‖ := by
  intro H I
  let F := jetKernelOneStepInputProduct a K v
  let ext := (monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  let sg (h : H) := (a.wickSign * (contractionHistorySign h.2.val : ℂ)) * ext
  let D (h : H) := contractionCovarianceProduct C h.2.val * (I h Cq - I h C)
  have hs : ‖a.wickSign‖ = 1 := by
    obtain ⟨u, hu⟩ := a.wickSign_is_unit_sign
    rw [hu]
    exact firstTree_unitSign_norm u
  have hExt : ‖ext‖ = 1 := renormalizedExternalExtractionCost_eq_one n
  have hs' (h : H) : ‖sg h‖ = 1 := by
    simp only [sg, norm_mul, hs, hExt, firstTree_unitSign_norm, mul_one]
  change ‖∑ h : H, (sg h * F) * D h‖ ≤ ∑ h : H, ‖F * D h‖
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [mul_assoc, norm_mul, hs', one_mul]

/-- On one retained quotient row the position weight is constant.
The full pinned-lift mass therefore bounds the finite sum of the
absolute internal fiber sums. -/
private theorem pinned_row_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m n : ℕ}
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ])
    (F : FiniteVolumeBBFAnchoredLifts JetLeg m n → ℂ)
    (S : FiniteVolumeBBFAnchoredLifts JetLeg m n → ℝ) (w : ℝ) (hw : 0 < w)
    (hs : ∀ z : Fin m → JetLeg × Q[Γ],
      Summable (fun v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0 => S v.val))
    (h : ∀ (z : Fin m → JetLeg × Q[Γ])
      (v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0), w * ‖F v.val‖ ≤ S v.val) :
    w * ‖∑ z : Fin m → JetLeg × Q[Γ],
        ∑' v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0, F v.val‖ ≤
      ∑ z : Fin m → JetLeg × Q[Γ],
        ∑' v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0, S v.val := by
  have habs (z : Fin m → JetLeg × Q[Γ]) :
      Summable (fun v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0 => ‖F v.val‖) := by
    apply ((hs z).div_const w).of_nonneg_of_le (fun _ => norm_nonneg _)
    exact fun v => (le_div_iff₀ hw).mpr (by simpa only [mul_comm ‖F v.val‖ w] using h z v)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw.le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  calc
    _ ≤ w * ∑' v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0, ‖F v.val‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (habs z)) hw.le
    _ = ∑' v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0, w * ‖F v.val‖ :=
      (tsum_mul_left).symm
    _ ≤ _ := ((habs z).mul_left w).tsum_le_tsum (h z) (hs z)

/-- Pass the absolute mass to the same physical chart that represents
the normalized contraction, including its exact vertex factorials. -/
theorem finiteVolumeBBFEncodeSelectedRow_norm_le_of_pinned_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (F : FiniteVolumeBBFAnchoredLifts JetLeg (q + q) n → ℂ)
    (S : FiniteVolumeBBFAnchoredLifts JetLeg (q + q) n → ℝ) (hS : Summable S)
    (h : ∀ v, (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
        (fun i : Fin (n + 2) => ((v.val (Fin.natAdd (q + q) i)).2 : Q[Γ])) * ‖F v‖ ≤ S v) :
    let W := fun (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) =>
      jetKernelOneStepDatumNormalization a *
        ∑ z : Fin (q + q) → JetLeg × Q[Γ],
          ∑' v : FiniteVolumeBBFWordFiber Γ z α x 0, F v.val
    ‖finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cΓ hρ hs ζ r q (by omega) W‖ ≤
      ((4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) * (Real.sqrt cΓ / ρ) ^ (2 * q)) /
        ∏ i, ((a.words i).length.factorial : ℝ)) * ∑' v, S v := by
  intro W
  let C := 4 / ((r + 1).factorial : ℝ) *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) * (Real.sqrt cΓ / ρ) ^ (2 * q)
  let P := ∏ i, ((a.words i).length.factorial : ℝ)
  have hP : 0 < P := Finset.prod_pos (fun _ _ => by positivity)
  have hd : ‖jetKernelOneStepDatumNormalization a‖ = ((n + 2).factorial : ℝ) / P := by
    simp only [P, jetKernelOneStepDatumNormalization, norm_div, norm_prod, Complex.norm_natCast]
  have hsplit := finiteVolumeBBF_tsum_pinned_mass Γ S hS
  let I := FiniteVolumeBBFQuotientCoordinates Γ JetLeg (q + q) n
  let R (i : I) := ∑' v : FiniteVolumeBBFWordFiber Γ i.2.2 i.1 (Fin.cons 0 i.2.1) 0, S v.val
  have hrow (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 x)) *
        ‖∑ z : Fin (q + q) → JetLeg × Q[Γ],
          ∑' v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0, F v.val‖ ≤
      ∑ z, R (α, x, z) := by
    apply pinned_row_le Γ α x F S _ (by unfold finiteVolumeJetBBFPositionWeight; positivity)
      (fun z => hsplit.1 (α, x, z))
    intro z v
    have hp : (fun i : Fin (n + 2) => ((v.val.val (Fin.natAdd (q + q) i)).2 : Q[Γ])) =
        Fin.cons 0 x := by
      funext i
      have hi := congrArg Prod.snd (congrFun v.property (Fin.natAdd (q + q) i))
      simpa only [Function.comp_apply, Fin.append_right] using hi
    simpa only [hp] using h v.val
  have hcoord (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
      finiteVolumeJetChartWeight Γ κ ρ (s / 2) ⟨n, α, x⟩ *
        ‖finiteVolumeBBFOutputFactor Γ τ ρ s cΓ ζ r q n α x * W α (Fin.cons 0 x)‖ ≤
      (C / P) * ∑ z, R (α, x, z) := by
    refine (finiteVolumeBBFOutputFactor_weighted_le Γ τ hτ κ ρ s cΓ hκ hρ hs hcΓ ζ hζ
      heven α x (W α (Fin.cons 0 x))).trans ?_
    simp only [W, norm_mul, hd]
    let u := ‖∑ z : Fin (q + q) → JetLeg × Q[Γ],
      ∑' v : FiniteVolumeBBFWordFiber Γ z α (Fin.cons 0 x) 0, F v.val‖
    let w := (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 x)
    have hf : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
    change C * w * ((((n + 2).factorial : ℝ) / P * u) / (n + 2).factorial) ≤ _
    calc
      _ = (C / P) * (w * u) := by field_simp [hP.ne', hf]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow α x) (by dsimp only [C]; positivity)
  change ‖finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (by positivity) n
    (fun α x => finiteVolumeBBFOutputFactor Γ τ ρ s cΓ ζ r q n α x * W α (Fin.cons 0 x))‖ ≤ _
  rw [finiteVolumeJetChartOfDegree_norm, ← hsplit.2]
  change _ ≤ (C / P) * ∑ i : I, R i
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => hcoord α x)

end TiltedIsing.Impl.RG
