-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveShellMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWindow

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # The inherited unary sum in the actual positive source window -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

private theorem wickFactor_self_covariance_zero {q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k : Fin v.2.1.1.val.toList.length ⊕
      (Fin (q - v.2.1.1.val.toList.length) × Fin (q - v.2.1.1.val.toList.length)))
    (hk : v.2.2.2.2 = .inr k) :
    v.wickFactor (D := D) H H Γ Γ mask g g l x = 0 := by
  have hentry {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
      item5IntegratedEntry B B i j = 0 := by
    cases d with
    | zero => exact i.elim0
    | succ d => simp [item5IntegratedEntry, jetGramEntryMark]
  unfold wickFactor
  simp only [hk]
  rcases k with i | ⟨i, k⟩
  · simp only [item5WickMarkCovarianceFactor, item5ProductMark, sub_self, mul_zero, zero_mul,
      MeasureTheory.integral_zero]
  · simp only [item5WickMarkCovarianceFactor, hentry, mul_zero, zero_mul,
      MeasureTheory.integral_zero]

/-- At equal current data and positive order the actual unary window
has only the inherited regular address at each complete center.
Covariance-only addresses vanish individually. -/
theorem sum_cutoffMass_positiveUnary_le {q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord} (he : e ≠ [])
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (h : ChannelIx a) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (∑ v ∈ window (a := a) (e := e) Z (Item5CenteredState.selection D j),
      (v.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F w) ≤
      ∑ z ∈ Z, ((sourceUnaryAt h e z).addressChildren
        (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F w := by
  intro w
  let W := window (a := a) (e := e) Z (Item5CenteredState.selection D j)
  let good (v : Item5CenteredAddress a e) : Prop := v.2.2.2.2 = .inl 0
  let f (v : Item5CenteredAddress a e) :=
    (v.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F w
  let G (z : Fin (q + q) → JetLeg × Pt) := f (sourceUnaryAt h e z)
  have hGood (v : Item5CenteredAddress a e) (hv : v ∈ W) (hi : good v) :
      v = sourceUnaryAt h e v.2.2.1 := by
    have hc := ((mem_window Z _ v).mp hv).2 0
    have ho : v.1 = fun _ => 0 := by
      funext i
      exact Fin.ext (by omega)
    have hw : subword e v.1 (0 : Fin 1) = e := by rw [ho]; simp [subword]
    have hregular : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular := by
      rw [hw] at hc
      simpa [Item5CenteredState.selection, he] using hc
    have hs : v.2.1 = h := (unaryChannel_subsingleton a).allEq _ _
    rcases v with ⟨owner, ch, center, c, mark⟩
    dsimp only at hs
    subst ch
    have hcomp : c = fun _ _ => .regular := by
      funext i _
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      exact hregular
    dsimp only [good] at hi
    have howner : owner = (fun _ : Fin e.length => (0 : Fin 1)) := ho
    simp only [sourceUnaryAt, howner, hi, hcomp]
  have hZero (v : Item5CenteredAddress a e) (hv : ¬ good v) : f v = 0 := by
    cases hm : v.2.2.2.2 with
    | inl i =>
      have hi : i = 0 := Fin.ext (by omega)
      exact (hv (hm.trans (congrArg Sum.inl hi))).elim
    | inr k =>
      unfold f
      rw [addressChildren, Item5AddressFamily.cutoffMass_withWickLinks_allSegments,
        Item5AddressFamily.cutoffMass_scale,
        v.wickFactor_self_covariance_zero H Γ mask g l x k hm, enorm_zero, zero_mul, mul_zero]
  change ∑ v ∈ W, f v ≤ ∑ z ∈ Z, G z
  calc
    _ = ∑ v ∈ W.filter good, f v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hi : good v
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi, hZero v hi]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_injOn (fun v : Item5CenteredAddress a e => v.2.2.1)
      · intro u hu v hv huv
        rw [hGood u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2,
          hGood v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2]
        exact congrArg (sourceUnaryAt h e) huv
      · intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        exact ((mem_window Z _ v).mp (Finset.mem_filter.mp hv).1).1
      · intro v hv
        have hp := Finset.mem_filter.mp hv
        exact (congrArg f (hGood v hp.1 hp.2)).le
      · intro _ _ _
        exact bot_le

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
