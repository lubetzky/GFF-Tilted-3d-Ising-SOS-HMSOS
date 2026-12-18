-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedRows
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import Mathlib.Tactic

/-! # Absolute quotient mass of the signed marked root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem quotientMarkedMass_le_of_lift
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ}
    (row : (Fin n → JetLeg × HexCoord) → ℂ) (coef : (Fin n → JetLeg × Q[Γ]) → ℂ)
    (pivot : Fin n) (anchor : HexCoord) (reserve : Bool) (κ ℓ s : ℝ) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s) :
    let proj (v : Fin n → JetLeg × HexCoord) := fun i => ((v i).1, ((v i).2 : Q[Γ]))
    let W (v : Fin n → JetLeg × HexCoord) := (s ^ 2)⁻¹ *
      (jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v pivot).2) *
        jetKernelOneStepLineWeight κ s (anchor - (v pivot).2))
    (∀ z, HasSum (fun v : {v // proj v = z} => row v.val) (coef z) ∧
      Summable (fun v : {v // proj v = z} => ‖row v.val‖)) →
    Summable (fun v => W v * ‖row v‖) →
    let weight (z : Fin n → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
        (if reserve then finiteVolumeJetBBFLineWeight Γ κ s ((anchor : Q[Γ]) - (z pivot).2) else 1)
    (∑ z, weight z * ‖coef z‖) ≤ ∑' v, W v * ‖row v‖ := by
  intro proj W hrow hsum weight
  have hpos (z) : 0 ≤ weight z := by
    apply mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)
    split_ifs
    · exact (Real.exp_pos _).le
    · exact zero_le_one
  have hW (v) : weight (proj v) ≤ W v := by
    have hquot : finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (proj v j).2) ≤
        jetPositionWeight κ s (fun j => (v j).2) := by
      unfold finiteVolumeJetBBFPositionWeight jetPositionWeight
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (finiteVolumeJetDiameter_le_lift Γ _) hs.le)) hκ)
    have hκℓ : jetPositionWeight κ s (fun j => (v j).2) ≤
        jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v pivot).2) := by
      simp only [jetPositionWeight, sub_eq_add_neg, jetPositionDiameter_translate]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hℓ)
        (Real.sqrt_nonneg _))
    have hline : (if reserve then
        finiteVolumeJetBBFLineWeight Γ κ s ((anchor : Q[Γ]) - (proj v pivot).2) else 1) ≤
        jetKernelOneStepLineWeight κ s (anchor - (v pivot).2) := by
      split_ifs
      · have hd : finiteVolumeJetDistance Γ ((anchor : Q[Γ]) - (proj v pivot).2) ≤
            ‖rgIntegerDisplacement (anchor - (v pivot).2)‖ := by
          change finiteVolumeJetDistance Γ (QuotientAddGroup.mk' Γ anchor -
            QuotientAddGroup.mk' Γ (v pivot).2) ≤ _
          rw [← map_sub]
          exact finiteVolumeJetDistance_le_lift Γ _
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs.le)) hκ)
      · exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    dsimp only [weight, W]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg s))
    exact mul_le_mul (hquot.trans hκℓ) hline (by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact zero_le_one)
      (Real.exp_pos _).le
  let G (z : Fin n → JetLeg × Q[Γ]) (v : {v // proj v = z}) := weight z * ‖row v.val‖
  have hG (z) : Summable (G z) := (hrow z).2.mul_left _
  have hGsum : Summable (fun p : Σ z, {v // proj v = z} => G p.1 p.2) :=
    (summable_sigma_of_nonneg (fun p => mul_nonneg (hpos p.1) (norm_nonneg _))).2
      ⟨hG, Summable.of_finite⟩
  let E := Equiv.sigmaFiberEquiv proj
  have hposSum : Summable (fun v => weight (proj v) * ‖row v‖) :=
    hsum.of_nonneg_of_le (fun _ => mul_nonneg (hpos _) (norm_nonneg _))
      (fun v => mul_le_mul_of_nonneg_right (hW v) (norm_nonneg _))
  change (∑ z, weight z * ‖coef z‖) ≤ _
  calc
    _ ≤ ∑ z, ∑' v : {v // proj v = z}, G z v := by
      apply Finset.sum_le_sum
      intro z _
      rw [show (∑' v, G z v) = weight z * ∑' v : {v // proj v = z}, ‖row v.val‖ from
        tsum_mul_left]
      have hn := norm_tsum_le_tsum_norm (hrow z).2
      rw [(hrow z).1.tsum_eq] at hn
      exact mul_le_mul_of_nonneg_left hn (hpos z)
    _ = ∑' p : Σ z, {v // proj v = z}, G p.1 p.2 := by rw [hGsum.tsum_sigma, tsum_fintype]
    _ = ∑' v, weight (proj v) * ‖row v‖ := by
      rw [← E.tsum_eq (fun v => weight (proj v) * ‖row v‖)]
      apply tsum_congr
      intro p
      change weight p.1 * ‖row p.2.val‖ = weight (proj p.2.val) * ‖row p.2.val‖
      rw [p.2.property]
    _ ≤ _ := hposSum.tsum_le_tsum
      (fun v => mul_le_mul_of_nonneg_right (hW v) (norm_nonneg _)) hsum

set_option backward.isDefEq.respectTransparency false in
private theorem bareQuotientRows_le_of_anchoredNorm_aux
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ s : ℝ) (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a)
    (reserve : Bool) (pivot : (l : Fin (2 * n)) → Fin (l.val + 1)) :
    let Γ := torusFirstStepModePeriodLattice T
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let coeff (l : Fin (2 * n)) (z : Fin (l.val + 1) → JetLeg × Q[Γ]) :=
      ∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y i else 0
    let mass (l : Fin (2 * n)) :=
      ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
          (if reserve then finiteVolumeJetBBFLineWeight Γ κ s
            (((-torusFirstStepModeCoordinates r : HexCoord) : Q[Γ]) - (z (pivot l)).2)
           else 1)) * ‖coeff l z‖
    ‖(monomialBasis n).coord ∅ Y‖ + ∑ l : Fin (2 * n),
      (s ^ 2 * c₁ ^ (l.val + 1)) * mass l ≤ singleInsertionNorm out a c₀ x Y := by
  intro Γ rB rW coeff mass
  obtain ⟨row, hrow, hmass⟩ := witnessEndpoint_bareSignedRows_of_anchoredNorm y cut out grid
    p Y hY x r hr base hbase a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha
  obtain ⟨hsum, hbound⟩ := hmass pivot
  refine le_trans (add_le_add (le_refl _) (Finset.sum_le_sum ?_)) hbound
  intro l _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (pow_nonneg hc₁ _))
  by_cases heven : Even (l.val + 1)
  · exact quotientMarkedMass_le_of_lift Γ (row l) (coeff l) (pivot l)
      (-torusFirstStepModeCoordinates r) reserve κ ℓ s hκ hℓ hs (hrow l heven) (hsum l)
  · have hzero (z : Fin (l.val + 1) → JetLeg × Q[Γ]) : coeff l z = 0 := by
      dsimp only [coeff]
      apply Finset.sum_eq_zero
      intro i _
      apply ite_eq_right
      intro h
      apply heven
      have hword : Even (witnessBareSiteWord out i).length := by
        unfold witnessBareSiteWord
        split_ifs with hi
        · simpa only [List.length_ofFn] using hi
        · simp
      simpa only [h, List.length_ofFn] using hword
    have hm : mass l = 0 := by simp only [mass, hzero, norm_zero, mul_zero, Finset.sum_const_zero]
    rw [hm]
    exact tsum_nonneg (fun v => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s))
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (norm_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- The signed quotient rows keep the exponential distance from the
chosen pivot to the marked insertion, along with the full word diameter.
The same single-insertion budget controls the scalar and all positive
degrees (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareQuotientRows_pivot_le_of_anchoredNorm
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ s : ℝ) (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a)
    (pivot : (l : Fin (2 * n)) → Fin (l.val + 1)) :
    let Γ := torusFirstStepModePeriodLattice T
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let coeff (l : Fin (2 * n)) (z : Fin (l.val + 1) → JetLeg × Q[Γ]) :=
      ∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y i else 0
    let mass (l : Fin (2 * n)) :=
      ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
          finiteVolumeJetBBFLineWeight Γ κ s
            (((-torusFirstStepModeCoordinates r : HexCoord) : Q[Γ]) - (z (pivot l)).2)) * ‖coeff l z‖
    ‖(monomialBasis n).coord ∅ Y‖ + ∑ l : Fin (2 * n),
      (s ^ 2 * c₁ ^ (l.val + 1)) * mass l ≤ singleInsertionNorm out a c₀ x Y := by
  simpa only [ite_true] using bareQuotientRows_le_of_anchoredNorm_aux
    y cut out grid p Y hY x r hr base hbase a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha true pivot

set_option backward.isDefEq.respectTransparency false in
/-- The signed ordered root coefficients of the physical bare shell
have full quotient mass bounded by the original norm of the insertion.
The fibre sum is taken before the absolute value. Together with its scalar
coefficient, the radius-weighted budget is independent of the torus
volume (Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareQuotientRows_le_of_anchoredNorm
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ s : ℝ) (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let coeff (l : Fin (2 * n)) (z : Fin (l.val + 1) → JetLeg × Q[Γ]) :=
      ∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y i else 0
    let mass (l : Fin (2 * n)) :=
      ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2)) * ‖coeff l z‖
    ‖(monomialBasis n).coord ∅ Y‖ + ∑ l : Fin (2 * n),
      (s ^ 2 * c₁ ^ (l.val + 1)) * mass l ≤ singleInsertionNorm out a c₀ x Y := by
  simpa only [Bool.false_eq_true, ite_false, mul_one] using bareQuotientRows_le_of_anchoredNorm_aux
    y cut out grid p Y hY x r hr base hbase a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha false (fun _ => 0)

end TiltedIsing.Impl.Transfer
