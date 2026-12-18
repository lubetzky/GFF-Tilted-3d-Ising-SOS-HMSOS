-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftAnchorProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarRunningMass

/-! # Sum of the weighted child-shift scores -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The ordinary rooted history sum applied to the normalized shifted
inputs. The original absolute planar masses suffice for the sourced
slots through `sourcedShiftInput_dom_of_anchor` and
`sourcedShiftInput_weighted_norm_of_trivial`. -/
theorem sourcedChildShiftScore_sum_le_single_weight (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ)
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c s lam B : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s) (hB : 0 ≤ B)
    (hroot : 0 < m root)
    (hsep : ∀ i (j₁ : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ), γ ≠ 0 →
      lam ≤ ‖rgIntegerDisplacement (e i j₁ + γ.val - e root j₀)‖)
    (hKs : ∀ i (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ),
      Summable (fun γ : SourcedShiftSlot Γ root m i =>
        Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖))
    (hsum : ∀ l m, Summable (fun z =>
      ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z))
    (hline : ∀ l m,
      (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ B / s ^ 2)
    (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ)
    (hdom : ∀ i, i ≠ root → ∀ y t,
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources i) (fun j => (y.val j).2 + t)))) *
      ‖sourcedShiftInput Γ a root e K (κ + c) s i (fun j => (y.val j).1)
        (fun j => (y.val j).2 + t)‖ ≤ Ahat i y)
    (hAs : ∀ i, i ≠ root → Summable (Ahat i))
    (hN : ∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i)
    (hs0 : Summable (fun p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
      (y (pivot root)).2 = 0} × (ℤ × ℤ) =>
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖sourcedShiftInput Γ a root e K (κ + c) s root (fun j => (p.1.val j).1)
        (fun j => (p.1.val j).2 + p.2)‖))
    (hN0 : ∑' p : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) //
      (y (pivot root)).2 = 0} × (ℤ × ℤ),
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖sourcedShiftInput Γ a root e K (κ + c) s root (fun j => (p.1.val j).1)
        (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root) :
    Summable (fun v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v) ∧
    (∑' v : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
      ∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v) ≤
      Real.exp (-(c * Real.sqrt (s * lam))) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
          Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((∏ i, Nm i) * B ^ r)) := by
  have hmass := sourcedLiftedHistoryMass_sum_le a root pivot g hg
    (sourcedShiftInput Γ a root e K (κ + c) s) sourcedNoSources (κ + c) s B hs hB
    hsum hline Ahat Nm hdom hAs hN hs0 hN0
  let W := Real.exp (-(c * Real.sqrt (s * lam)))
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hterm (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      (∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v) ≤
        W * ∑ h, sourcedLiftedHistoryMass a h g
          (sourcedShiftInput Γ a root e K (κ + c) s) sourcedNoSources (κ + c) s v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ =>
      (sourcedChildShiftScore_le_single_weight Γ a h g root e K eOut hOut κ c s lam hκ hc hs hroot hsep
        hKs v).2)
  have hpos (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      0 ≤ ∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v :=
    Finset.sum_nonneg (fun h _ => by
      unfold sourcedChildShiftScore
      refine mul_nonneg (by positivity) (tsum_nonneg (fun η => ?_))
      split_ifs <;> positivity)
  have hmajor := hmass.1.mul_left W
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hW

end TiltedIsing.Impl.RG
