-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileUnaryRatio
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileUnaryCovariance

import Mathlib.Tactic

/-! # All fresh positive unary Wick occurrences on the original cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Combine the selected ratio rows with the residual-entry rows. The tag
is tested on the same occurrence in both estimates, and its activity
factors out of the resulting cap, including at zero. -/
theorem unitSourceWickUnary_birth_env_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j m J : ℕ) (hj : j ≤ J)
    (F : Item5Cutoff) (τ : ℝ) (tags : Set (Option ℕ))
    {κ κWide b bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 < b) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J)
    (q : ENNReal) (oldCap newCap : Bool → ENNReal) :
    let X₀ := X.toPrimitive.withUnitSource k e v w₀
    let Y₀ := Y.toPrimitive.withUnitSource k e v w₀
    let old := X₀.replaceBefore Y₀ j
    let new := X₀.replaceBefore Y₀ (j + 1)
    let A := old.sourceWickAddresses new j true
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ
      (fun ts => tag = true → ∃ k ∈ ts, k ∈ tags)
    let activity (tag : Bool) := if tag then q else 1
    (∀ tag, Env (item5RelativeOccurrenceRow (old.addressRemainder j)
      (T.remainder old j m) F (w tag) κ b s s) (activity tag * oldCap tag)) →
    (∀ tag, Env (item5RelativeOccurrenceRow (new.addressRemainder j)
      (T.remainder new j m) F (w tag) κ b s s) (activity tag * newCap tag)) →
    ∀ tag, Env (item5RelativeOccurrenceRow A (T.wick old new j true m)
      F (w tag) κ b s (infraredScale D.shell (j + 1)))
      (activity tag *
        ((ENNReal.ofReal (18 * a j) *
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
            (4 * jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)) * oldCap tag) +
        (ENNReal.ofReal ((193 / 96) * a j) *
          ENNReal.ofReal (32 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) * newCap tag))) := by
  classical
  intro X₀ Y₀ old new A T s w activity hOld hNew tag
  have hRatio := X.unitSourceWickUnary_ratio_env_of_admissible Y k e v w₀ j m J hj F (w tag)
    hκ hκWide hb hdegree hsmall hX hY hXY (hOld tag)
  have hCov := X.unitSourceWickUnary_covariance_env_of_admissible Y k e v w₀ j m J hj F (w tag)
    hκ hκWide hb hΓ hM hdegree hsmall hX hY hXY (hNew tag)
  refine (hRatio.add hCov).of_le (fun u i => ?_) ?_
  · let child := old.sourceWickMarkKind new j true (i.1.atAnchor 0) i.2 = .child
    let row := item5RelativeOccurrenceRow A (T.wick old new j true m)
      F (w tag) κ b s (infraredScale D.shell (j + 1)) u i
    change row ≤ (if child then row else 0) + (if ¬ child then row else 0)
    by_cases hi : child <;> simp [hi]
  · apply le_of_eq
    rw [mul_add]
    ac_rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
