-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedProfileSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftHistoryMass

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftConvergence
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftSum

/-! # Counted shift mass of the mixed selected word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- In a mixed selected datum, the child-shift scores sum with the same
pinned bulk and planar colour masses as the residual comparison.
The line and period separation estimates provide the decay factor. -/
theorem JetKernelOneStepColorDatum.mixedChildShift_sum_le_of_pinnedNorm
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ s lam P B : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ) (hs : 0 < s) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, (V i).FiniteAt (κ + c) ρ s)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (F : Fin (r + 1) → PlanarSourcedJetRows)
    (hF : ∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤)
    (heven : ∀ i, Even (d.degree i + 2))
    (root : Fin (r + 1)) (hroot : 0 < m root)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l b, g (l.1, l.2 + t) (b.1, b.2 + t) = g l b)
    (hS : ∀ l b, Summable (fun z => ‖g (l, z) (b, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z))
    (hL : ∀ l b, (∑' z, ‖g (l, z) (b, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ B / s ^ 2)
    (hPoint : ∀ l b q, (∑' z : {z : ℤ × ℤ // (z : (ℤ × ℤ) ⧸ Γ) = q},
      ‖g (l, z.val) (b, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z.val) ≤ P)
    {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (hsep : ∀ i (j₁ : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ), γ ≠ 0 →
      lam ≤ ‖rgIntegerDisplacement (e i j₁ + γ.val - e root j₀)‖) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let u (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
    let Nm i := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V (κ + c) s u i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) (κ + c) ρ s
          (d.color i) a x)).toReal
    let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
    let W := (∏ _ ∈ pins, s ^ 2 * P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, B
    let score (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      ∑ h, sourcedChildShiftScore Γ d.family h g root m K eOut κ s v
    Summable score ∧ (∑' v, score v) ≤ Real.exp (-(c * Real.sqrt (s * lam))) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * W)) := by
  intro τ χ K u Nm pins W score
  obtain ⟨hMass, hRow, hdom, _, _⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
    (κ + c) ρ s hρ hs V hV m e F hF heven root hroot pivot
  have hKs := sourcedShiftSlot_summable_of_pinned_anchor Γ d.family root pivot e K (κ + c) s hs hRow
  let a := d.family
  let Y i := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}
  let A (i : Fin (r + 1)) (y : Y i) (t : ℤ × ℤ) :=
    (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
  let bulk (i : Fin (r + 1)) (y : Y i) := if m i = 0 then A i y 0 else ∑' t, A i y t
  have hAbs (i : Fin (r + 1)) (hi : m i ≠ 0) :
      HasSum (fun p : Y i × (ℤ × ℤ) => A i p.1 p.2) (Nm i) :=
    d.mixedAnchor_absolute_hasSum_of_norm θ hθ (κ + c) ρ s hρ hs V m e F i hi
      (hF i hi) (heven i) (pivot i)
  have hmass := sourcedLiftedHistoryMass_sum_le_of_shiftedQuotientProfiles Γ a root pivot g hg e K
    (κ + c) s P B hs hP hB hroot.ne' hPoint hS hL Nm bulk (fun i _ => hMass i)
    (fun i _ => hdom i) hAbs
  let decay := Real.exp (-(c * Real.sqrt (s * lam)))
  have hDecay : 0 ≤ decay := (Real.exp_pos _).le
  have hterm (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
      (∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v) ≤
        decay * ∑ h, sourcedLiftedHistoryMass a h g
          (sourcedShiftInput Γ a root e K (κ + c) s) sourcedNoSources (κ + c) s v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ =>
      (sourcedChildShiftScore_le_single_weight Γ a h g root e K eOut hOut κ c s lam hκ hc hs hroot hsep
        hKs v).2)
  have hpos (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
      0 ≤ ∑ h, sourcedChildShiftScore Γ a h g root m K eOut κ s v :=
    Finset.sum_nonneg (fun h _ => by
      unfold sourcedChildShiftScore
      refine mul_nonneg (by positivity) (tsum_nonneg (fun η => ?_))
      split_ifs <;> positivity)
  have hmajor := hmass.1.mul_left decay
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hDecay

end TiltedIsing.Impl.RG
