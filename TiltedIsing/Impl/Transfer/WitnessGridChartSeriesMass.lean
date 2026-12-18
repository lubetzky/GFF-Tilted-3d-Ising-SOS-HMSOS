-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartBulkSeries
public import TiltedIsing.Impl.Transfer.WitnessGridChartCarry
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.JetKernelCarry
import TiltedIsing.Impl.RG.JetKernelOneStepSeries
import Mathlib.Tactic

/-! # Summed planar mass of the actual canonical shell data -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

private theorem normalizedInput_half_norm_le {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (ζ : ℂ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
    (V.normalize ζ).normAt κ ρ (s / 2) ≤ ENNReal.ofReal 4 * V.normAt κ ρ s := by
  apply V.normAt_normalize_halve_le_of_factors ζ κ ρ s 4 hκ hs.le
  intro n a hV
  obtain ⟨x, hx⟩ := hV
  have he : Even (n + 2) := by
    by_contra ho
    exact hx (V.support _ _ (fun h => ho h.2.1) _)
  have hreal : ((n + 2 : ℕ) : ℝ) / 2 = (((n + 2) / 2 : ℕ) : ℝ) := by
    generalize h : n + 2 = m at he ⊢
    obtain ⟨k, rfl⟩ := he
    rw [show (k + k) / 2 = k by omega]
    push_cast
    ring
  have hinv : ‖ζ⁻¹ ^ ((n + 2) / 2)‖ ≤ (96 / 95 : ℝ) ^ ((n + 2) / 2) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (jetCarry_inverse_norm_le ζ hζ) _
  have hf : (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ ((n + 2) / 2)‖ *
        (1 / 2 : ℝ) ^ jetWordOrder a ≤ 4 * s ^ ((n + 2 : ℝ) / 2 - 2) := by
    calc
      _ ≤ (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) * (96 / 95 : ℝ) ^ ((n + 2) / 2) *
        (1 / 2 : ℝ) ^ jetWordOrder a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity)
      _ = (4 * (1 / 2 : ℝ) ^ jetWordOrder a * (48 / 95 : ℝ) ^ ((n + 2) / 2)) *
          s ^ ((n + 2 : ℝ) / 2 - 2) := by
        push_cast at hreal
        rw [hreal]
        exact jetCarry_scale_identity s hs _ _
      _ ≤ _ := by
        have h1 : (1 / 2 : ℝ) ^ jetWordOrder a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : (48 / 95 : ℝ) ^ ((n + 2) / 2) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ 4 * 1 * (48 / 95 : ℝ) ^ ((n + 2) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
          _ ≤ 4 * 1 * 1 := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = _ := by ring
  rw [← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ρ ^ (n + 2) * ((s / 2) ^ ((n + 2 : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ ((n + 2) / 2)‖ * (1 / 2 : ℝ) ^ jetWordOrder a) := by ring
    _ ≤ ρ ^ (n + 2) * (4 * s ^ ((n + 2 : ℝ) / 2 - 2)) :=
      mul_le_mul_of_nonneg_left hf (pow_nonneg hρ.le _)
    _ = _ := by ring

private theorem contractedMass_finite {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) :
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
      ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).normAt κ ρ (s / 2)) < ⊤ := by
  have hA := ((S.oneStepEstimate ρ (1 / 96) ζ hρ le_rfl) hζ hreserve).2 V
  have hpre := hA.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV)
  refine (ENNReal.tsum_le_tsum fun z => ?_).trans_lt hpre
  exact ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).normAt_half_le_pretrimNorm
    κ ρ s S.kappa_nonneg S.scale_pos.le

private theorem unaryMass_finite {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) :
    (∑' d, (witnessGridShellDatum g V ζ 0 d).normAt κ ρ (s / 2)) < ⊤ := by
  let f (d : JetKernelOneStepColorDatum 1) :=
    ((JetKernel.oneStepColorContraction g 1 d (fun _ => V)).normalize ζ).normAt κ ρ (s / 2)
  simp_rw [witnessGridShellDatum_unary]
  change (∑' d, f d) < ⊤
  let E := Equiv.sumCompl (fun d : JetKernelOneStepColorDatum 1 => 0 < d.pairs)
  rw [← E.tsum_eq f, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' d : {d : JetKernelOneStepColorDatum 1 // 0 < d.pairs}, f d.val) +
    (∑' d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs}, f d.val) < ⊤
  have hpos : (∑' d : {d : JetKernelOneStepColorDatum 1 // 0 < d.pairs}, f d.val) < ⊤ := by
    rw [← witnessGridCanonicalSelfEquiv.tsum_eq (fun d => f d.val)]
    simp_rw [witnessGridCanonicalSelfEquiv_apply]
    exact contractedMass_finite S hρ ζ hζ hreserve V hV
  have hpairless :
      (∑' d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs}, f d.val) ≤
      (V.normalize ζ).normAt κ ρ (s / 2) :=
    witnessGridPairlessCarry_norm_sum_le g V ζ κ ρ (s / 2)
  have hcarry := normalizedInput_half_norm_le V ζ κ ρ s S.kappa_nonneg hρ S.scale_pos hζ
  have hfinite : (V.normalize ζ).normAt κ ρ (s / 2) < ⊤ :=
    hcarry.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV)
  exact ENNReal.add_lt_top.mpr ⟨hpos, hpairless.trans_lt hfinite⟩

private theorem branchingMass_finite {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hsmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1) :
    (∑' r : ℕ, ∑' d, (witnessGridShellDatum g V ζ (r + 1) d).normAt κ ρ (s / 2)) < ⊤ := by
  let N := (V.normAt κ ρ s).toReal
  let lam := c₁ / cΓ
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hlam : 0 ≤ lam := (div_pos S.line_pos S.gram_pos).le
  have hVnorm : V.normAt κ ρ s = ENNReal.ofReal N := (ENNReal.ofReal_toReal hV.ne).symm
  let w (r : ℕ) := lam * N ^ 2 * (1 / 2 : ℝ) ^ r
  have hw (r : ℕ) : 0 ≤ w r := by
    dsimp [w]
    positivity
  have hsum : Summable w :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hbound (r : ℕ) :
      (∑' d, (witnessGridShellDatum g V ζ (r + 1) d).normAt κ ρ (s / 2)) ≤
        ENNReal.ofReal (w r) := by
    have hA := ((S.oneStepEstimate ρ (1 / 96) ζ hρ le_rfl) hζ hreserve).1
      (r + 2) (by omega) (fun _ => V)
    refine (ENNReal.tsum_le_tsum (fun d =>
      (witnessGridShellDatum g V ζ (r + 1) d).normAt_half_le_pretrimNorm κ ρ s
        S.kappa_nonneg S.scale_pos.le)).trans (hA.trans ?_)
    simp only [hVnorm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hN, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (jetKernelOneStepMajorant_le r lam N hlam hN hsmall).2
    apply le_of_eq
    rw [jetKernelOneStepMajorant_eq, ← inv_pow]
    push_cast
    simp only [lam, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum]
  exact ENNReal.ofReal_lt_top

/-- The pairless mass estimate gives normal convergence of
the actual full planar datum sum, including the untrimmed carry. -/
theorem witnessGridCanonicalSeries_norm_finite
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hsmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1) :
    (∑' r, ∑' d, (witnessGridShellDatum g V ζ r d).normAt κ ρ (s / 2)) < ⊤ := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact ENNReal.add_lt_top.mpr
    ⟨unaryMass_finite S hρ ζ hζ hreserve V hV, branchingMass_finite S hρ ζ hζ hreserve V hV hsmall⟩

end TiltedIsing.Impl.Transfer
