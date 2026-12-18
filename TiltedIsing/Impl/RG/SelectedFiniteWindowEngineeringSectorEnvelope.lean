-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowEngineeringWordEnvelope

/-! # From an ordered sector's engineering price to variation -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A summable engineering price over an ordered sector gives a
variation price on the full word index. Division by the positive
engineering coefficient retains the degree reserve in the activity sum. -/
theorem finiteWindowSectorVariationEnvelope_of_engineeringPrice {m : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (E : SectorWord m → ℝ≥0∞) (hE : (∑' q, E q) < ⊤) :
    let R := ((2 : ℝ)^j)⁻¹
    let tag (q : SectorWord m) : PlaneInputIndex := ⟨q.1,m,q.2⟩
    let c (q : SectorWord m) := ENNReal.ofReal
      (ρ^q.1 * (Real.sqrt R)^q.1 *
        R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) + m) / R^2)
    ∃ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) ∧
      (∀ δ : ℝ, 0 ≤ δ →
        (∑' p, envelopeActivity ρ δ j M p) ≤
          ENNReal.ofReal (δ^m/m.factorial) * ∑' q, E q) ∧
      ∀ q x, c q * x ≤ E q → x ≤ M (tag q) := by
  classical
  intro R tag c
  have ht : Function.Injective tag := by
    intro ⟨f,x⟩ ⟨g,y⟩ h
    change (⟨f,m,x⟩ : PlaneInputIndex) = ⟨g,m,y⟩ at h
    cases h
    rfl
  let e : PlaneInputIndex → ℝ≥0∞ := Function.extend tag E 0
  have heSum : (∑' p, e p) = ∑' q, E q := by
    apply HasSum.tsum_eq
    exact (hasSum_extend_zero ht).mpr ENNReal.summable.hasSum
  have he : (∑' p, e p) < ⊤ := heSum.trans_lt hE
  obtain ⟨M,hM,hAct,hMass⟩ := finiteWindowVariationEnvelope_of_engineeringPrice ρ hρ j e he
  refine ⟨M,hM,?_,?_⟩
  · intro δ hδ
    rw [← heSum,← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    by_cases hp : Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ 2
    · rw [hAct δ hδ p hp]
      by_cases h : p ∈ Set.range tag
      · obtain ⟨q,rfl⟩ := h
        rfl
      · have he₀ : e p = 0 := Function.extend_apply' _ _ _ h
        simp only [he₀,mul_zero,le_rfl]
    · obtain ⟨f,m,β,col⟩ := p
      simp [envelopeActivity,hp]
  · intro q x hx
    let A := Function.update (0 : PlaneInputIndex → ℝ≥0∞) (tag q) x
    have hA (p : PlaneInputIndex) :
        ENNReal.ofReal (ρ^p.1 * (Real.sqrt R)^p.1 *
          R^(ordinaryJetOrder (selectedPlaneDirections ∘ p.2.2.1) + p.2.1) / R^2) * A p ≤ e p := by
      by_cases hp : p = tag q
      · subst p
        simpa only [A,Function.update_self,e,ht.extend_apply] using hx
      · simp [A,Function.update_of_ne hp]
    simpa only [A,Function.update_self] using hMass A hA (tag q)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
