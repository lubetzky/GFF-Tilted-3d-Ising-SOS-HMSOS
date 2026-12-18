-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedChartBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalResidual
import Mathlib.Tactic

/-! # Counted selected output from the two lifted masses -/

public section

open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A quotient Gram representation controls every residual integral on
the selected word, including the empty minor. -/
theorem sourcedResidualIntegral_le_one_of_gram
    (Γ : AddSubgroup (ℤ × ℤ)) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (A B : JetLeg × Q[Γ] → H) (hJ : ∀ l m, J l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (w : Fin (q + q + n) → JetLeg × Q[Γ]) :
    ‖sourcedResidualIntegral a h
      (jetKernelOneStepCovariance J (fun j => w (Fin.castAdd n j)))‖ ≤ 1 := by
  let l (i : Fin q) := w (Fin.castAdd n (Fin.castAdd q i))
  let m (j : Fin q) := w (Fin.castAdd n (Fin.natAdd q j))
  have hm : jetKernelOneStepCovariance J (fun j => w (Fin.castAdd n j)) =
      fun i j => ⟪A (l i), B (m j)⟫_ℂ := Matrix.ext fun _ _ => hJ _ _
  unfold sourcedResidualIntegral
  rw [hm]
  exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
    (A ∘ l) (B ∘ m) (fun i => hA (l i)) (fun j => hB (m j))

/-- Normalize the signed score with the degree reserve used by the
selection and colour count. The shift term can spend the same reserve
as the residual mass. -/
theorem sourcedBBFChart_mixedScore_norm_le_of_bounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ)
    (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ) (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (W B : ℝ) :
    let π (z : JetLeg × (ℤ × ℤ)) := (z.1, (z.2 : Q[Γ]))
    let D (w : Fin (q + q + (n + 2)) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance J (fun j => w (Fin.castAdd (n + 2) j))
    let t := (4 / 5 : ℝ) ^ (q + q + (n + 2))
    let R := sourcedMixedResidualMass Γ a K G J eOut κ s
    let S (v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedChildShiftScore Γ a h G root m K eOut κ s v
    let M (w : Fin (q + q + (n + 2)) → JetLeg × Q[Γ]) :=
      ∑' v : SourcedWordFiber Γ w, sourcedMixedWordScore Γ a K G root m (D (π ∘ v.val)) v.val
    let U (α : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → Q[Γ]) :=
      jetKernelOneStepDatumNormalization a * ∑ z : Fin (q + q) → JetLeg × Q[Γ],
        M (Fin.append z (fun j => (α j, y j)))
    let P (α : Fin (n + 2) → JetLeg) :=
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
          (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹
    (∀ v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ),
      Summable (fun ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i =>
        ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v)‖)) →
    (∀ w h, ‖sourcedResidualIntegral a h (D w)‖ ≤ 1) → Summable R → Summable S →
    (∑' v, R v) ≤ W → (∑' v, S v) ≤ B →
    ‖sourcedJetChartOfDegree Γ (fun i => (eOut i : Q[Γ])) 2 κ ρ (s / 2)
      hρ (by positivity) n (fun α y => P α * U α y)‖ ≤
      ((4 / ((r + 1).factorial : ℝ) *
        ((5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))) ^ (n + 2) *
        ((5 / 4 : ℝ) * (Real.sqrt cΓ / ρ)) ^ (2 * q)) /
        ∏ i, ((a.words i).length.factorial : ℝ)) * (W + B) := by
  intro π D t R S M U P hshift hJ hR hS hW hB
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht' : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hS₀ : 0 ≤ ∑' v, S v := tsum_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => by dsimp only [sourcedChildShiftScore]; positivity
  have hmass : (∑' v, R v) + t * ∑' v, S v ≤ W + B :=
    add_le_add hW ((mul_le_of_le_one_left hS₀ ht').trans hB)
  have h := sourcedBBFChart_mixedScore_norm_le_of_masses Γ eOut 2 κ ρ s cΓ hκ hρ hs hcΓ
    ζ hζ heven a K G J root m hshift hJ hR hS
  dsimp only at h
  rw [sub_self, Real.rpow_zero, mul_one] at h
  apply (mul_le_mul_iff_right₀ ht).mp
  refine (h.trans (mul_le_mul_of_nonneg_left hmass (by positivity))).trans_eq ?_
  have htinv : (5 / 4 : ℝ) ^ (n + 2) * (5 / 4 : ℝ) ^ (2 * q) = t⁻¹ := by
    rw [← pow_add, show n + 2 + 2 * q = q + q + (n + 2) by omega]
    dsimp only [t]
    rw [← inv_pow, show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num]
  rw [mul_pow, mul_pow]
  calc
    _ = t * t⁻¹ * ((4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) * (Real.sqrt cΓ / ρ) ^ (2 * q)) /
        ∏ i, ((a.words i).length.factorial : ℝ)) * (W + B) := by
      rw [mul_inv_cancel₀ ht.ne', one_mul]
    _ = _ := by rw [← htinv]; ring

end TiltedIsing.Impl.RG
