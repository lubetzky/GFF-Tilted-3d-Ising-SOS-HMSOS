-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBUniformItem5ScalarExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
import all TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryUniformPrefactors

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Filter
open scoped Topology

/-- A positive birth inserts a bounded local source and has zero positive
endpoint. The uniform bilinear exhaustion then uses the same Item 5 rate
and predecessor reserve for this insertion. -/
theorem physical_tendsto_unit_of_commonPredecessors_at_pos_birth
    (AD : AdaptedInfraredCutoffData) :
    let D := physicalKernelChart AD false
    ∀ {κ κ₀ τ b ε B₀ ρ Cend Cz c₁ cΓ M δ : ℝ} {J : ℕ}
      (P : Item5PrescribedExpansion D),
      0 < κ → κ ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose →
      0 ≤ τ → κ + 12 * τ ≤ κ₀ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ →
      1 ≤ b → 1 ≤ B₀ → 0 < c₁ → 0 < cΓ → 0 ≤ M → 0 < ρ →
      0 ≤ δ → δ ≤ ε → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      P.withoutSources.Admissible κ₀ (2 * b) ρ Cend Cz 1 c₁ cΓ M δ 0 J →
      (∀ m, ∃ E ET S ST, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds D κ₀ ρ Cend Cz 1 c₁ cΓ M κ τ b ε B₀ m E ET S ST) →
      ∀ j ≤ J, ∀ k : ℕ, 0 < k → ∀ e v w v' w',
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite P.toPrimitive F.1 F.2 j
          (.unit k e v w v' w')) Item5Cutoff.exhaustion
          (𝓝 (P.unitMatrix j k e (v', w') (v, w))) := by
  intro D κ κ₀ τ b ε B₀ ρ Cend Cz c₁ cΓ M δ J P
    hκ hRate hτ hWide hLine hb hB₀ h₁ hΓ hM hρ hδ hδε hDegree hP hPred j hj k hk e v w v' w'
  let B := P.toPrimitive.withUnitSource k e v w
  let X : Item5PrescribedExpansion D := ⟨B.toItem5Expansion, P.oldPair, P.outgoing⟩
  have hXPrimitive : X.toPrimitive = B := rfl
  have hInit : X.initial = P.withoutSources.initial := by
    funext f
    change (if k = 0 ∧ f.2 = [] then _ else fun _ _ _ => (0 : ℂ)) = _
    simp [withoutSources, hk.ne']
    rfl
  have hX : X.Admissible κ₀ (2 * b) ρ Cend Cz 1 c₁ cΓ M δ 0 J := by
    obtain ⟨hZero, hOrd, hLaw, hSym, hTrans, hEnd, hRows⟩ := hP
    refine ⟨hZero, hOrd, hInit.symm ▸ hLaw, hInit.symm ▸ hSym, hInit.symm ▸ hTrans, hInit.symm ▸ hEnd, ?_⟩
    intro t ht
    obtain ⟨hJet, hIn, hOut, _, hPair⟩ := hRows t ht
    refine ⟨hJet, hIn, hOut, ?_, hPair⟩
    intro f a u
    by_cases ht : t = k <;> by_cases hf : f = e ∧ a = v ∧ u = w <;>
      simp [X, B, Item5PrimitivePrefix.withUnitSource, ht, hf]
  have h := physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose_spec.2
    AD X X hκ hRate hτ hWide hLine hb hB₀ h₁ hΓ hM hρ zero_le_one hδ hδε le_rfl hDegree
    hX hX (self_differenceBudget X κ₀ (2 * b) ρ c₁ cΓ M 0 J) hPred
  have hB := h.2.1 j hj e v' w'
  rw [hXPrimitive] at hB
  exact hB

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
