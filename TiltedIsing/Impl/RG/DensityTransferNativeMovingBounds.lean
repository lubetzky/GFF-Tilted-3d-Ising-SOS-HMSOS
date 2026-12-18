-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingSecond
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingSeedRep
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingStep
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingSymmetry
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingEvolution
import Mathlib.Tactic

/-! # The two moving mass bounds from their centered paths -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Fixed-volume mass bounds for the actual centered initial row,
each local birth and the full second insertion. Only the first step
uses the exceptional factor C. All subsequent steps use a. -/
theorem nativeMovingMarkedReceivingRep_pair_of_centeredSteps
    (window : Window) (g : ℂ) (w : ℤˣ) (κ ρ : ℝ) (j : ℕ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (X₀ : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (C a B₀ BU Q : ℝ≥0∞) (ha : a < 1) :
    let D := window.D
    let L := window.L
    let T := nativeReceivingTransferByTransfer D g L
    let R := nativeReceivingRemainderByTransfer D g w L
    let unit := nativeSourceUnitAtTransfer D g w L
    let Y t := sourceRemainderEvolution T 0 t X₀
    let initial := X₀ - nativeFiniteDensity D g w L 0 • unit 0
    let path (b : Option ℕ) (t : ℕ) := match b with
      | none => sourceRemainderEvolution R 0 t initial
      | some k => sourceRemainderEvolution R k t (unit k)
    let factor := max C a
    let Binit := max B₀ (C*B₀)
    let BX := max Binit (max BU (factor * BU))
    let BY := Binit + Q * ((factor * BU) * (1-a)⁻¹ + BU)
    X₀ 0 = nativeCalibratedInsertion D g w L 0 →
    (∀ t ≤ j, ‖nativeFiniteDensity D g w L t‖ₑ ≤ Q) →
    NativeMovingMarkedReceivingRep window κ ρ 0 initial B₀ →
    (∀ k ≤ j, NativeMovingMarkedReceivingRep window κ ρ k (unit k) BU) →
    (∀ (b : Option ℕ) (t : ℕ) (m : ℝ≥0∞), b.getD 0 ≤ t → t < j →
      NativeMovingMarkedReceivingRep window κ ρ t (path b t) m →
      NativeMovingMarkedReceivingRep window κ ρ (t+1) (R t (path b t))
        ((if t = 0 then C else a)*m)) →
    (∀ b : Option ℕ, b.getD 0 ≤ j → NativeMovingMarkedReceivingRep window κ ρ j (path b j)
      (BX * a^(j-(b.getD 0+1)))) ∧
      NativeMovingMarkedReceivingRep window κ ρ j (Y j) BY := by
  classical
  intro D L T R unit Y initial path factor Binit BX BY hZero hQ hSeed hUnit hStep
  have hNext (b : Option ℕ) (t : ℕ) (ht : b.getD 0 ≤ t) : path b (t+1) = R t (path b t) := by
    cases b
    · simp only [path, sourceRemainderEvolution, Nat.zero_le, if_true, LinearMap.comp_apply]
    · rename_i k
      have hk : k ≤ t := ht
      simp only [path, sourceRemainderEvolution, if_pos hk, LinearMap.comp_apply]
  have hPositive (b : Option ℕ) (k t : ℕ) (hk : 0 < k) (hb : b.getD 0 ≤ k)
      (hkt : k ≤ t) (ht : t ≤ j) (m : ℝ≥0∞)
      (h : NativeMovingMarkedReceivingRep window κ ρ k (path b k) m) :
      NativeMovingMarkedReceivingRep window κ ρ t (path b t) (m * a^(t-k)) := by
    induction t, hkt using Nat.le_induction with
    | base => simpa using h
    | succ t hkt ih =>
      have ht₀ : t ≠ 0 := (hk.trans_le hkt).ne'
      have h' := hStep b t _ (hb.trans hkt) ht (ih (Nat.le_of_succ_le ht))
      rw [if_neg ht₀] at h'
      rw [hNext b t (hb.trans hkt), show t+1-k = (t-k)+1 by omega, pow_succ]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h'
  have hInitial : NativeMovingMarkedReceivingRep window κ ρ j (path none j) (Binit * a^(j-1)) := by
    have h₀ : NativeMovingMarkedReceivingRep window κ ρ 0 (path none 0) B₀ := hSeed
    by_cases hj : j = 0
    · subst j
      simpa only [Nat.zero_sub, pow_zero, mul_one] using h₀.mono (le_max_left B₀ (C*B₀))
    · have h₁ := hStep none 0 B₀ (by decide) (Nat.pos_of_ne_zero hj) h₀
      rw [if_pos rfl, ← hNext none 0 (by decide)] at h₁
      exact (hPositive none 1 j (by decide) (by decide) (Nat.pos_of_ne_zero hj) le_rfl
        (C*B₀) h₁).mono (mul_le_mul' (le_max_right B₀ (C*B₀)) le_rfl)
  have hLocal (k : Fin j) : NativeMovingMarkedReceivingRep window κ ρ j (path (some k.val) j)
      (factor * BU * a^(j-(k.val+1))) := by
    have h₀ : NativeMovingMarkedReceivingRep window κ ρ k.val (path (some k.val) k.val) BU := by
      simpa only [path, sourceRemainderEvolution_self, LinearMap.id_apply] using hUnit k.val k.isLt.le
    have h₁ := hStep (some k.val) k.val BU le_rfl k.isLt h₀
    rw [← hNext (some k.val) k.val le_rfl] at h₁
    have hFactor : (if k.val = 0 then C else a) ≤ factor := by
      split
      · exact le_max_left ..
      · exact le_max_right ..
    exact hPositive (some k.val) (k.val+1) j (Nat.succ_pos _) (Nat.le_succ _) k.isLt le_rfl
      (factor*BU) (h₁.mono (mul_le_mul' hFactor le_rfl))
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases b with _ | k
    · exact hInitial.mono (mul_le_mul' (le_max_left Binit (max BU (factor*BU))) le_rfl)
    · by_cases hk : k = j
      · subst k
        simpa only [path, Option.getD_some, Nat.sub_eq_zero_of_le (Nat.le_succ j), pow_zero, mul_one,
          sourceRemainderEvolution_self, LinearMap.id_apply] using
          (hUnit j le_rfl).mono ((le_max_left BU (factor*BU)).trans (le_max_right ..))
      · exact (hLocal ⟨k, lt_of_le_of_ne hb hk⟩).mono
          (mul_le_mul' ((le_max_right BU (factor*BU)).trans (le_max_right ..)) le_rfl)
  · have hY t : Y (t+1) = T t (Y t) := by
      simp only [Y, sourceRemainderEvolution, Nat.zero_le, if_true, LinearMap.comp_apply]
    have hQ' t (ht : t ≤ j) :
        ‖nativeOutgoingProbe D g w L t (Y t 0)‖ₑ ≤ Q := by
      rw [show Y t 0 = nativeCalibratedInsertion D g w L t from
        nativeReceivingTransferByTransfer_evolution_zero D g w L t X₀ hZero]
      exact hQ t ht
    have hInitial' : NativeMovingMarkedReceivingRep window κ ρ j
        (sourceRemainderEvolution R 0 j (Y 0 - nativeOutgoingProbe D g w L 0 (Y 0 0) • unit 0)) Binit := by
      change NativeMovingMarkedReceivingRep window κ ρ j
        (sourceRemainderEvolution R 0 j (X₀ - nativeOutgoingProbe D g w L 0 (X₀ 0) • unit 0)) Binit
      rw [hZero]
      exact hInitial.mono (mul_le_of_le_one_right' (pow_le_one₀ (by positivity) ha.le))
    let B (k : Fin j) := factor * BU * a^(j-(k.val+1))
    have hLocal' (k : Fin j) :
        NativeMovingMarkedReceivingRep window κ ρ j
          (sourceRemainderEvolution R (k.val+1) j (R k (unit k))) (B k) := by
      have h := hLocal k
      change NativeMovingMarkedReceivingRep window κ ρ j
        (sourceRemainderEvolution R k.val j (unit k)) (B k) at h
      rw [sourceRemainderEvolution_after_first R k.val j k.isLt (unit k)] at h
      exact h
    have h := nativeMovingMarkedReceivingRep_of_signedBirths window g w κ ρ j hκ hρ Y Binit BU Q B
      hY hQ' hInitial' hLocal' (hUnit j le_rfl)
    have hMass := nativeMovingBirthMass_sum_le_geometric j (factor*BU) a B (fun _ => le_rfl)
    exact h.mono (add_le_add_right (mul_le_mul' le_rfl (add_le_add_left hMass BU)) Binit)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
