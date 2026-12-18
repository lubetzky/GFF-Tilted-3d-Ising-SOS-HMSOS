-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYDiscAnchor
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
import Mathlib.Tactic

/-! # Comparing the pinned mass with the native word weight -/

public section

namespace TiltedIsing.Impl.RG

/-- A fixed nonempty source tuple gives one anchor for comparing the
disc weight at the origin to the complete native word weight. The
factor is independent of retained degree, labels and positions. -/
theorem hmsosSampledSourceDiscWeight_le_nativeWordWeight
    {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    ∃ C > (0 : ℝ), ∀ z : SourceRGFixedMarkWord,
      hmsosSampledSourceDiscWeight κ ρ s 0
        ⟨z.1.val, fun i => (z.2 i).1, fun i => (z.2 i).2⟩ ≤
        C * sourceRGFixedMarkWordWeight κ ρ s e z := by
  let i : Fin m := ⟨0, hm⟩
  let t := selectedPatchFourierCoord (e i).1
  let B := Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement (-t)‖))
  refine ⟨s⁻¹ * B, by unfold B; positivity, ?_⟩
  intro z
  let x (k : Fin z.1.val) := (z.2 k).2
  let y (k : Fin z.1.val) := x k - t
  let S := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
    Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1))
  have hMove : jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) x) ≤
      B * jetPositionWeight κ s (Fin.cons t x) := by
    have h := anchoredPositionWeight_moveOrigin_le y (-t) hκ hs.le
    have h0 : (fun k : Fin (z.1.val+1) => (Fin.cons (-t) y : Fin (z.1.val+1) → ℤ × ℤ) k + t) =
        Fin.cons 0 x := by
      funext k
      exact Fin.cases (by simp) (fun l => by simp [y]) k
    have ht : (fun k : Fin (z.1.val+1) => (Fin.cons (0 : ℤ × ℤ) y : Fin (z.1.val+1) → ℤ × ℤ) k + t) =
        Fin.cons t x := by
      funext k
      exact Fin.cases (by simp) (fun l => by simp [y]) k
    unfold jetPositionWeight at h ⊢
    rw [← h0, ← ht, jetPositionDiameter_translate, jetPositionDiameter_translate]
    exact h
  have hSet : Set.range (fun k => rgIntegerDisplacement ((Fin.cons t x : Fin (z.1.val+1) → ℤ × ℤ) k)) ⊆ S := by
    rintro _ ⟨k, rfl⟩
    exact Fin.cases
      (show rgIntegerDisplacement ((Fin.cons t x : Fin (z.1.val+1) → ℤ × ℤ) 0) ∈ S from Or.inr ⟨i, rfl⟩)
      (fun l => show rgIntegerDisplacement ((Fin.cons t x : Fin (z.1.val+1) → ℤ × ℤ) l.succ) ∈ S from Or.inl ⟨l, rfl⟩) k
  have hBound : Bornology.IsBounded S := (Set.finite_range _).isBounded.union
    (Set.finite_range _).isBounded
  have hAnchor : jetPositionWeight κ s (Fin.cons t x) ≤ sourceRGFixedMarkOutgoingWeight κ s x e := by
    unfold jetPositionWeight sourceRGFixedMarkOutgoingWeight
    rw [jetKernelOneStep_diameter_eq_range]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (Metric.diam_mono hSet hBound) hs.le)) hκ)
  have hPower : Real.sqrt s ^ z.1.val = s ^ ((z.1.val : ℝ) / 2 - 1) * s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_add_one hs.ne']
    congr 1
    ring
  have hSpatial := hMove.trans (mul_le_mul_of_nonneg_left hAnchor (Real.exp_pos _).le)
  unfold hmsosSampledSourceDiscWeight sourceRGFixedMarkWordWeight sourceAnchoredAreaWeight
  simp only [mul_pow, hPower]
  change _ * ((s ^ 2)⁻¹ * jetPositionWeight κ s (Fin.cons 0 x)) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSpatial (by positivity))
    (by positivity)).trans_eq ?_
  field_simp [hs.ne']
  ring

end TiltedIsing.Impl.RG
