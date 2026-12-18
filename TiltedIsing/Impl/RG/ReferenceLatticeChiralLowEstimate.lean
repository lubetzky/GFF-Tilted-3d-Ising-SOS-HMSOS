-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralAdaptiveSplit
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandSplit
import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridLocalMass
import TiltedIsing.Impl.RG.ReferenceLatticeChiralLowTrace
import TiltedIsing.Impl.RG.ReferenceLatticeChiralRootTrace
import TiltedIsing.Impl.RG.ReferenceLatticeChiralShellTrace
import TiltedIsing.Impl.RG.ReferenceLatticeShellTelescope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Trace duality for the full low part, -/

public section

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

private theorem intermediate_eq_shell_sum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M : ℕ) (a : (ℤ × ℤ) → ℂ) :
    referenceLatticeChiralScaleMatrix χ B hB N ω M a -
      referenceLatticeChiralScaleMatrix χ B hB N ω 0 a =
      ∑ j ∈ Finset.range M, referenceLatticeChiralShellMatrix χ B hB N ω (1 + (j : ℤ)) a := by
  ext i l
  let e := referenceLatticeModeEnumeration χ B hB N
  let c := a ((e i).1 - (e l).1)
  simp only [referenceLatticeChiralScaleMatrix, referenceLatticeChiralShellMatrix,
    Matrix.sub_apply, Matrix.sum_apply, ← Finset.sum_mul, ← sub_mul]
  change (referenceLatticeTorusScalePropagator χ B M ω (e i).1 -
    referenceLatticeTorusScalePropagator χ B 0 ω (e i).1) * c =
      (∑ j ∈ Finset.range M, referenceLatticeTorusShellPropagator χ B (1 + (j : ℤ)) ω (e i).1) * c
  rw [referenceLatticeShellPropagator_sum_eq_sub_scalePropagator χ
    (referenceLatticeModeMomentum B) (e i).1 ω 1 M]
  rw [show 1 + (M : ℤ) - 1 = M by omega, show (1 : ℤ) - 1 = 0 by decide]

private theorem dyadic_sum_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (2 : ℝ) ^ (1 + (j : ℤ))) ≤ 2 * (2 : ℝ) ^ n := by
  have he : (∑ j ∈ Finset.range n, (2 : ℝ) ^ (1 + (j : ℤ))) = 2 * (2 : ℝ) ^ n - 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_one, zpow_natCast, pow_succ]
      ring
  linarith

private theorem nonsing_inv_one_sub_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (hR : ‖R‖ ≤ 1 / 4) : ‖(1 - R)⁻¹‖ ≤ 4 / 3 := by
  have hu := (1 - R).isUnit_iff_isUnit_det.mp (isUnit_one_sub_of_norm_lt_one (by linarith : ‖R‖ < 1))
  let Y := (1 - R)⁻¹
  have hY : Y = 1 + R * Y := by
    have h := Matrix.mul_nonsing_inv (1 - R) hu
    change (1 - R) * Y = 1 at h
    rw [sub_mul, one_mul] at h
    exact eq_add_of_sub_eq h
  have h₁ : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  change ‖Y‖ ≤ _
  have h := calc
    ‖Y‖ = ‖1 + R * Y‖ := congrArg norm hY
    _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖R * Y‖ := norm_add_le _ _
    _ ≤ 1 + ‖R‖ * ‖Y‖ := add_le_add h₁ (Matrix.l2_opNorm_mul R Y)
    _ ≤ 1 + (1 / 4 : ℝ) * ‖Y‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hR (norm_nonneg _)) _
  linarith

/-- The low and middle estimates, The same adaptive
split gives the root mass of the resolvent-corrected low part, the contraction
bound, and the signed quadratic bound, uniformly over the shape family. -/
theorem referenceLatticeChiralBand_exists_adaptive_low_middle
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      let n := ⌈t⌉₊
      let δ := t / n
      let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm
      ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ),
        let F := referenceLatticeChiralSourceField B A
        let P := fun i => referenceLatticeChiralGridPiece S δ (e i) F
        let a := fun i p => referenceLatticeChiralFieldMoment B hB (P i) p 0
        let E := referenceLatticeSourceH2Sq B A + referenceLatticeVolume B
        ∃ (u : Fin (n * n) → ℝ) (M : Fin (n * n) → ℕ),
          (∀ i, 0 ≤ u i) ∧
          (∀ i x, x ∈ referenceLatticeChiralGridBox S δ (e i) → ‖F x‖ ≤ u i) ∧
          (∑ i, u i ^ 2) ≤ C * referenceLatticeSourceH2Sq B A ∧
          (∀ i, M i ≤ N) ∧
          (∀ i, M i < N → (κ * u i) * (2 : ℝ) ^ (-(M i : ℤ)) ≤ 1) ∧
          (∀ i, 0 < M i → (2 : ℝ) ^ M i ≤ 2 * (κ * u i)) ∧
          let R := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ) (a i)
          let T := (1 - R)⁻¹ * (referenceLatticeChiralSourceMatrix χ B hB N ω A - R)
          ‖R‖ ≤ 1 / 4 ∧ ‖(R ^ 2).trace‖ ≤ C * E ∧
          (T.charpoly.roots.map fun z => ‖z‖).sum ≤ C * E := by
  classical
  obtain ⟨κ, D, hκ, hD, hsplit⟩ := referenceLatticeChiralBand_exists_adaptive_split χ K hK hdet hvol
  obtain ⟨d, hd, hcenters⟩ := referenceLatticeChiralGridBox_exists_center K hK hdet
  obtain ⟨J, hJ, hShell⟩ := referenceLatticeChiralShellMatrix_trace_mul_le χ d K hK hdet hvol
  obtain ⟨L, hL, hLow⟩ := referenceLatticeChiralScaleZero_trace_mul_le K hK hdet hvol
  let b := Real.sqrt ((volume : Measure (ℝ × ℝ)).real (Metric.closedBall 0 d))
  let C₁ := 4 * κ * J * b
  let C := D + (4 / 3) * (L + C₁ * D)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro S hS t ht B n δ e hB N ω A F P a E
  obtain ⟨u, M, hu, hA, hsum, hMN, hhigh, hforward, ⟨hR, htrace⟩, hsplit'⟩ :=
    hsplit S hS t ht hB N ω A
  let R := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ) (a i)
  let low := referenceLatticeChiralScaleMatrix χ B hB N ω 0 A
  let J₀ := fun i => referenceLatticeChiralScaleMatrix χ B hB N ω (M i : ℤ) (a i) -
    referenceLatticeChiralScaleMatrix χ B hB N ω 0 (a i)
  let X₀ := referenceLatticeChiralSourceMatrix χ B hB N ω A
  let V := referenceLatticeVolume B
  let H := referenceLatticeSourceH2Sq B A
  have ht₀ : 0 < t := by linarith
  have hV : 0 ≤ V := (referenceLatticeVolume_pos B hB).le
  have hH : 0 ≤ H := mul_nonneg hV (Finset.sum_nonneg fun _ _ => by positivity)
  have hHE : H ≤ E := le_add_of_nonneg_right hV
  have hE : 0 ≤ E := hH.trans hHE
  have hDC : D ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨u, M, hu, hA, hsum.trans (mul_le_mul_of_nonneg_right hDC hH),
    hMN, hhigh, hforward, hR, htrace.trans (mul_le_mul hDC hHE hH hC), ?_⟩
  obtain ⟨_, hδ, hδ₁⟩ := referenceLatticeChiralGrid_width_bounds t ht
  have hδ₀ : 0 ≤ δ := by dsimp [δ, n]; linarith
  have hlocal (i : Fin (n * n)) (X : Matrix _ _ ℂ) :
      ‖(X * J₀ i).trace‖ ≤ ‖X‖ * C₁ * (u i ^ 2) := by
    by_cases hi : M i = 0
    · simp [J₀, hi, mul_nonneg (mul_nonneg (norm_nonneg _) hC₁) (sq_nonneg _)]
    obtain ⟨z, hz⟩ := hcenters S hS δ hδ₀ hδ₁ n (e i)
    obtain ⟨hP, hPI, hPI₂, hPB⟩ := referenceLatticeChiralGridPiece_integral_sq_le_amplitude
      B hB S δ (e i) F (referenceLatticeChiralSourceField_continuous B A)
      z d (u i) (hu i) hz (hA i)
    have hsupport (x : ℝ × ℝ) (hx : d < momentumNorm (z - x)) : P i x = 0 := by
      exact Set.indicator_of_notMem (fun h => (not_le_of_gt hx) (hz x h)) F
    have hL₂ := (Real.sqrt_le_sqrt hPB).trans_eq (by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (volume : Measure (ℝ × ℝ)).real _),
        Real.sqrt_sq (hu i)])
    have hnonneg := hu i
    have hJ₀ : J₀ i = ∑ j ∈ Finset.range (M i),
        referenceLatticeChiralShellMatrix χ B hB N ω (1 + (j : ℤ)) (a i) :=
      intermediate_eq_shell_sum χ B hB N ω (M i) (a i)
    rw [hJ₀, Matrix.mul_sum, Matrix.trace_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (M i), ‖(X * referenceLatticeChiralShellMatrix χ B hB N ω
          (1 + (j : ℤ)) (a i)).trace‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (M i), ‖X‖ * J * (2 : ℝ) ^ (1 + (j : ℤ)) * (b * u i) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjN := lt_of_lt_of_le (Finset.mem_range.mp hj) (hMN i)
        exact (hShell S hS t ht hB N (1 + (j : ℤ)) (by omega) (by omega) ω z
          (P i) hP hPI hPI₂ hsupport X).trans
          (mul_le_mul_of_nonneg_left hL₂ (by positivity))
      _ = (‖X‖ * J * (b * u i)) *
          ∑ j ∈ Finset.range (M i), (2 : ℝ) ^ (1 + (j : ℤ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (‖X‖ * J * (b * u i)) * (2 * (2 : ℝ) ^ M i) :=
        mul_le_mul_of_nonneg_left (dyadic_sum_le _) (by positivity)
      _ ≤ (‖X‖ * J * (b * u i)) * (2 * (2 * (κ * u i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hforward i (Nat.pos_of_ne_zero hi))
          (by norm_num)) (by positivity)
      _ = _ := by dsimp [C₁]; ring
  have hDual (X : Matrix _ _ ℂ) :
      ‖(X * (X₀ - R)).trace‖ ≤ ‖X‖ * (L + C₁ * D) * E := by
    change X₀ - R = low + ∑ i, J₀ i at hsplit'
    rw [hsplit', Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum]
    have hs : (∑ i, ‖(X * J₀ i).trace‖) ≤ (‖X‖ * C₁) * (D * H) := by
      calc
        _ ≤ ∑ i, ‖X‖ * C₁ * u i ^ 2 := Finset.sum_le_sum fun i _ => hlocal i X
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
    calc
      _ ≤ ‖(X * low).trace‖ + ∑ i, ‖(X * J₀ i).trace‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ ‖X‖ * L * E + (‖X‖ * C₁) * (D * H) :=
        add_le_add (hLow S hS t ht₀ χ hB N ω A X) hs
      _ ≤ ‖X‖ * L * E + (‖X‖ * C₁) * (D * E) := by gcongr
      _ = _ := by ring
  let T := (1 - R)⁻¹ * (X₀ - R)
  have hT (X : Matrix _ _ ℂ) : ‖(X * T).trace‖ ≤ ‖X‖ * C * E := by
    change ‖(X * ((1 - R)⁻¹ * (X₀ - R))).trace‖ ≤ _
    rw [← Matrix.mul_assoc]
    refine (hDual _).trans ?_
    have hY := nonsing_inv_one_sub_norm_le R hR
    have hn := (Matrix.l2_opNorm_mul X (1 - R)⁻¹).trans
      (mul_le_mul_of_nonneg_left hY (norm_nonneg X))
    calc
      _ ≤ (‖X‖ * (4 / 3)) * (L + C₁ * D) * E := by gcongr
      _ = ‖X‖ * ((4 / 3) * (L + C₁ * D)) * E := by ring
      _ ≤ _ := by
        have hc : (4 / 3) * (L + C₁ * D) ≤ C := le_add_of_nonneg_left hD
        gcongr
  exact referenceLatticeChiral_root_mass_le_of_trace_dual T (C * E)
    (mul_nonneg hC hE) (fun X => by simpa only [← mul_assoc] using hT X)

end TiltedIsing.Impl.RG
