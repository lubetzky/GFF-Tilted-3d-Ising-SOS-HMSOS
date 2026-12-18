-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceActivityCaps

/-! # Quantitative positive-shell covariance birth estimate -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- At positive shells, the line and residual-entry covariance births
on the original branching cutoff carry the primitive covariance activity,
the allocated source growth and the indicated ordinary tag. The inputs
are the primitive controls and the recursive new-side predecessor bounds
at the same cutoff. -/
theorem sourceWickCovariance_positive_env_of_primitiveBounds
    {b cΓ : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j m : ℕ)
      (e : SourceWord) (he : e.length = m + 1)
      (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
        Fin (d.family.words i).length)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ τ c₁ M δ q relativeChange activity Cs g B₀ K : ℝ}
      (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
      (htX : D.item5ShellControl (j + 1) (X.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htY : D.item5ShellControl (j + 1) (Y.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htXY : X.RelativePairing Y (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M relativeChange)
      (hζX : 1 + (X.history (j + 1)).2 ≠ 0) (hζY : 1 + (Y.history (j + 1)).2 ≠ 0)
      (hd : 0 ≤ relativeChange) (h₁ : 0 ≤ c₁) (hM : 0 ≤ M)
      (hUX : ‖1 + (X.history (j + 1)).2‖ ≤ 97 / 96) (hUY : ‖1 + (Y.history (j + 1)).2‖ ≤ 97 / 96)
      (hact : ‖1 + (Y.history (j + 1)).2‖ * relativeChange +
        ‖(Y.history (j + 1)).2 - (X.history (j + 1)).2‖ ≤ activity)
      (hLζ : 95 / 96 ≤ ‖1 + (Y.history (j + 1)).2‖)
      (hCs : 0 ≤ Cs) (hg : 0 ≤ g) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hB₀ : 0 ≤ B₀)
      (hC : ∀ e v w, ‖Y.source (j + 1) e v w‖ ≤ Cs * g)
      (hsmall : max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ 1)
      (hlocal : ∀ a, (a = true → some (j + 1) ∈ tags) →
        max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ if a then q else δ)
      (B : Bool → ℕ → ℝ) (hB : ∀ a u, u ≤ m → 0 ≤ B a u) (hK : 1 ≤ K)
      (hKB : ∀ a u, u ≤ m → (Item5InputComponent.all.card : ℝ) *
        (B a u + if a then 0 else inheritedSingletonConstant b Cs) ≤ K)
      (tag : Bool),
      let U := max 1 ((Item5InputComponent.all.card : ℝ) *
        (B₀ + D.item5OrdinaryBranchLocalConstant b M))
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      let t := j + 1
      let s := infraredScale D.shell t
      let old := X.toPrimitive.replaceBefore Y.toPrimitive t
      let new := X.toPrimitive.replaceBefore Y.toPrimitive (t + 1)
      let keep (a : Bool) (ts : List (Option ℕ)) := a = true → ∃ k ∈ ts, k ∈ tags
      let w (a : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep a)
      let P := new.addressRemainder t
      let T := D.item5PositiveAddressTransport.remainder new t
      let localActivity (a : Bool) := if a then q else δ
      let ord a := ENNReal.ofReal (B₀ * localActivity a)
      let pred (a : Bool) u := ENNReal.ofReal ((if a then q else 1) * g ^ (u + 1) * B a u)
      (∀ a, Item5OrdinaryRow.mass (fun p => (P p.slot).cutoffMass F (w a)) κ b s s ≤ ord a) →
      (∀ a o, o ≤ m → Env (item5RelativeOccurrenceRow P (T o) F (w a) κ b s s) (pred a o)) →
      let A := old.sourceWickAddresses new t false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        old.sourceWickMarkKind new t false (v.1.atAnchor 0) v.2 ≠ .child
      Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (D.item5PositiveAddressTransport.wick old new t false m) F (w tag) κ b s
        (infraredScale D.shell (t + 1)) u v else 0)
        (ENNReal.ofReal (if tag then U * q else 1) * ENNReal.ofReal activity *
          ((ENNReal.ofReal (K * g)) ^ e.length *
          (ENNReal.ofReal (C₀ * (max 1 (c₁ / cΓ)) ^ e.length) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 1) * (1 / 2 : ℝ) ^ r)))) := by
  obtain ⟨C₀, hC₀, hcount⟩ := sourceWickCovariance_positive_env_of_predecessorBounds hb hΓ hdegree
  refine ⟨C₀, hC₀, ?_⟩
  intro D X Y j m e he pivot F tags κ τ c₁ M δ q relativeChange activity Cs g B₀ K hκ hτ htX htY htXY
    hζX hζY hd h₁ hM hUX hUY hact hLζ hCs hg hδ hq hB₀ hC hsmall hlocal B hB hK hKB tag
    U hUδ hArity t s old new keep w P T localActivity ord pred hOrd hPred A covariance
  have hU : 0 ≤ U := zero_le_one.trans (le_max_left _ _)
  have hζ : ‖1 + (Y.history (j + 1)).2‖ ≤ 2 := hUY.trans (by norm_num)
  have hcap := covarianceActivityCaps_of_bounds Y.toPrimitive j m F tags
    (κ := κ) (τ := τ) (M := M) B hCs hg hδ hq hB₀ hB hK hKB hζ hUδ tag
  refine hcount X Y j m e he pivot F tags hκ hτ htX htY htXY hζX hζY hd h₁ hM hUX hUY hact hLζ
    hC hsmall localActivity hlocal (mul_nonneg hU hδ) hUδ hArity
    (ENNReal.ofReal (K * g)) (ENNReal.ofReal (if tag then U * q else 1))
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ord (fun _ => ENNReal.ofReal_lt_top)
    pred tag hOrd hPred ?_
  intro provider l hl
  have hh := hcap provider l hl
  simp only [Item5PrescribedExpansion.toPrimitive, ord, pred, localActivity, U] at hh ⊢
  exact hh

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
