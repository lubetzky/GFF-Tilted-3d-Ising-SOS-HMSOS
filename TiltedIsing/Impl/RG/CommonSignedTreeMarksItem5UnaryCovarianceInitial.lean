-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceAdmissible

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import Mathlib.Tactic

/-! # The initial positive-source covariance birth on the paid endpoint -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The original unary covariance subfamily at shell zero draws its
predecessor envelope from the paid source endpoint. Its sole child
supplies no distinct ordinary endpoint, so the tagged restriction
vanishes on every common cutoff. -/
theorem sourceWickUnary_covariance_initial_env_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (m J : ℕ)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
    (hb : 0 < b) (hbb : b ≤ bWide) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J) :
    open Classical in
    let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
    let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
    let A := old.sourceWickAddresses new 0 true
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell 0
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    ∀ tag, Env (fun u (v : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) =>
      if old.sourceWickMarkKind new 0 true (v.1.atAnchor 0) v.2 ≠ .child then
        item5RelativeOccurrenceRow A (T.wick old new 0 true m) F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s (infraredScale D.shell 1) u v
      else 0)
      (ENNReal.ofReal ((193 / 96) * a 0) *
        ENNReal.ofReal (32 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
          (if tag then 0 else ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ (m + 1)))) := by
  classical
  intro old new A T s keep tag
  have hκWide : κ ≤ κWide := by linarith
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have htrans : SourceTranslation D.p new.initial := hY.2.2.2.2.1
  have hmass : item5EndpointMass (Item5Expansion.positiveWords new.initial) κWide b s ρ ≤
      ENNReal.ofReal Cend :=
    (sourceEndpoint_le_of_degree _ hb.le hbb hs).trans hY.2.2.2.2.2.1
  have h := new.initialSourceOccurrence_env_of_endpointMass htrans hκ hb.le hρ hτ hwide
    m F (keep tag) hmass
  have h' : Env (item5RelativeOccurrenceRow (new.addressRemainder 0) (T.remainder new 0 m)
      F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
      (if tag then 0 else ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ (m + 1))) := by
    dsimp only at h
    cases tag <;>
      simpa only [keep, Bool.true_eq, Bool.false_eq_true, List.not_mem_nil, false_and,
        exists_false, false_implies, true_implies, ite_true, ite_false] using h
  exact X.sourceWickUnary_covariance_env_of_admissible Y 0 m J (Nat.zero_le J) F
    (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) hκ hκWide hb hΓ hM hdegree hsmall hX hY hXY h'

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
