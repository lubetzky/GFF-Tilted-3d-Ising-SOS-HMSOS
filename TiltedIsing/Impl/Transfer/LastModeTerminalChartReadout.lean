-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalReadout
public import TiltedIsing.Impl.Transfer.LastModeTerminalChartSymbol
import Mathlib.Tactic

/-! # Readout of a stopped weighted chart in rescaled fields -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Grassmann Lozenge
open scoped FirstSourceGaussianBanach

/-- At a bounded terminal table the norm of the positive-degree exterior
readout is bounded by the weighted chart norm. The coefficients here are
the actual ordered chart Fourier symbols, with the anchor volume and the
ordered factorial. Both colours use the orthonormal field normalization
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalChartReadout_le
    (b m : ℕ) (H lo hi L ρ : ℝ) (hlo : 0 < lo) (hL : 1 ≤ L) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : RGTorusShape) (s κ : ℝ), rgTorusShapeNorm T ≤ H →
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ κ →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (u : FiniteVolumeJetChart Γ) (p : Fin 2 → ℝ × ℝ) (d : ℕ), d ≤ b →
      ∀ (M : Type) [Fintype M], Fintype.card M ≤ m →
      ∀ (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d),
      (∀ v a, |jetMomentumCoordinate (q v) a| ≤ L * s) →
      (∀ v, (∑ a, ‖ψ v a‖) ≤ Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) →
      let K (k : Fin d) (i : Fin (2 * (k.val + 1)) → M) :=
        if InfraredReciprocalMomentum (∑ j, infraredPhysicalMomenta p (α ∘ i) (q ∘ i) j) then
          ((rgTorusVolume T : ℂ) / ((2 * (k.val + 1)).factorial : ℂ)) *
            finiteVolumeJetRowSymbol Γ (finiteVolumeJetChartDecode Γ κ ρ s u) (2 * k.val)
              (α ∘ i) (q ∘ i)
        else 0
      ‖∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ ∘ i)‖ ≤ B * ‖u‖ := by
  classical
  obtain ⟨C, hC, hread⟩ := lastMode_terminalReadout_le_of_anchoredRows b H lo hi 1 hlo zero_le_one
  let D (k : ℕ) := (m : ℝ) ^ (2 * (k + 1)) * (L ^ (2 * (2 * (k + 1))) / ρ ^ (2 * (k + 1)))
  have hD (k : ℕ) : 0 ≤ D k := by dsimp only [D]; positivity
  let W := ∑ k ∈ Finset.range b, D k
  have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => hD k
  refine ⟨C * W, mul_nonneg hC hW, ?_⟩
  intro T s κ hshape hstop htop hκ Γ inst u p d hd M instM hM α q ψ hq hψ K
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs : 0 < s := pos_of_mul_pos_right (hlo.trans_le hstop) hN.le
  let V : ℝ := rgTorusVolume T
  have hK (k : Fin d) :
      (∑ i, ‖K k i‖) ≤ V * (W * ‖u‖) * s ^ (1 - (k.val : ℝ)) := by
    let n := k.val
    let f := 2 * (n + 1)
    have hrow (i : Fin f → M) :
        ‖K k i‖ ≤ V * (L ^ (2 * f) / ρ ^ f) * ‖u‖ * s ^ (1 - (n : ℝ)) := by
      have h := lastMode_terminalChartSymbol_le Γ κ ρ s L hκ hρ hs hL u (2 * n)
        (α ∘ i) (q ∘ i) (fun j a => hq (i j) a)
      have hm : (2 * n + 2 : ℕ) = f := rfl
      have he : ((((2 * n : ℕ) : ℝ) + 2) / 2 - 2) = - (1 - (n : ℝ)) := by
        push_cast
        ring
      have hfρ : ρ ^ f ≠ 0 := pow_ne_zero f hρ.ne'
      have hfac : ((f.factorial : ℝ)) ≠ 0 := by positivity
      have hs' : s ^ (1 - (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      change ‖if _ then _ else (0 : ℂ)‖ ≤ _
      split_ifs
      · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        change V / (f.factorial : ℝ) * _ ≤ _
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
        simp only [hm, he, Real.rpow_neg hs.le]
        field_simp
      · simp only [norm_zero]
        positivity
    have hcard : (Fintype.card (Fin f → M) : ℝ) ≤ (m : ℝ) ^ f := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM) _
    have hsum : (∑ i, ‖K k i‖) ≤ V * (D n * ‖u‖) * s ^ (1 - (n : ℝ)) := by
      calc
        _ ≤ (Fintype.card (Fin f → M) : ℝ) *
            (V * (L ^ (2 * f) / ρ ^ f) * ‖u‖ * s ^ (1 - (n : ℝ))) := by
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
            (Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i)
        _ ≤ (m : ℝ) ^ f * (V * (L ^ (2 * f) / ρ ^ f) * ‖u‖ * s ^ (1 - (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by dsimp only [D, f]; ring
    have hDW : D n ≤ W :=
      Finset.single_le_sum (fun r _ => hD r) (Finset.mem_range.mpr (k.isLt.trans_le hd))
    exact hsum.trans (by gcongr)
  have h := hread T s ‖u‖ W hshape hstop htop (norm_nonneg _) hW d hd
    (fun k => Fin (2 * (k.val + 1)) → M) K (fun _ i => ψ ∘ i)
    (fun _ i j => by simpa only [Function.comp_apply, one_mul] using hψ (i j))
    (fun k => by simpa only [mul_comm ‖u‖ W] using hK k)
  simpa only [mul_assoc] using h

end TiltedIsing.Impl.Transfer
