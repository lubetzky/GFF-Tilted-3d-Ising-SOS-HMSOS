-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPlanarCoefficients

/-! # Planar coefficient envelopes on the generic RG carrier

§4 [`sec:model-grassmann`]; §6.2.3 [`sec:hmsos-rooting`]. The envelopes are the nonnegative
coefficient parts themselves, including the zero nonextendable branch.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris Filter Topology
noncomputable section
open scoped Classical

/-- Transfer numerical envelopes and fat geometry to the generic planar carrier. -/
theorem hmsosRgPlanarParts_envelopes
    (β c C ε : ℝ) (C₀ : ℕ) (hR : 2 ≤ historyRadius β)
    (hε : 0 < ε) (hr : 0 < historyRadius β/2)
    (hp : MixedPlanarConclusions β c C C₀ ε hR hε hr) (P : RGPlanarPattern) :
    let a := hmsosRgPlanarParts β hR P
    a.1 = a.2.1+a.2.2 ∧
      a.2.1 ≤ ENNReal.ofReal (Real.exp (-c*β^(2/5 : ℝ)*rgPlanarPatternSize P)) ∧
      a.2.2 ≤ ENNReal.ofReal (Real.exp (C*Real.exp (-β/64)*rgPlanarPatternSize P)) ∧
      (a.2.2 ≠ 0 → historyBudget β ≤ rgPlanarPatternSize P ∧
        IsFatSupportPattern ⟨ε,hε⟩ ⟨historyRadius β/2,hr⟩ P.1) := by
  dsimp only
  by_cases he : HmsosRgPlanarExtendable P
  · obtain ⟨φ,hφ⟩ := he
    rw [hmsosRgPlanarParts_eq β hR P φ hφ]
    have hb := hp.1 φ (hmsosRgPlanarEdges P) (by simpa using hφ)
    simp only [hmsosRgPlanarEdges_card] at hb
    refine ⟨hb.1,hb.2.1,hb.2.2.1,?_⟩
    intro hf
    refine ⟨(hb.2.2.2 hf).1,P.2.1,?_⟩
    simpa only [IsFatPattern,hmsosRgPlanarEdges_coe] using (hb.2.2.2 hf).2
  · simp only [hmsosRgPlanarParts,dif_neg he]
    exact ⟨by simp,bot_le,bot_le,by simp⟩

/-- Finite, nonnegative real planar splitting, with no auxiliary sources or weights. -/
def hmsosRgPlanarRealParts (β : ℝ) (hR : 2 ≤ historyRadius β) (P : RGPlanarPattern) :
    ℝ × ℝ × ℝ :=
  let a := hmsosRgPlanarParts β hR P
  (a.1.toReal,a.2.1.toReal,a.2.2.toReal)

/-- The planar R1 data, including absolute finiteness before real conversion. -/
theorem hmsosRgInput_checkPositive_planar :
    ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      (∀ P : RGPlanarPattern,
        let a := hmsosRgPlanarParts β hR P
        let b := hmsosRgPlanarRealParts β hR P
        a.1 ≠ ⊤ ∧ a.2.1 ≠ ⊤ ∧ a.2.2 ≠ ⊤ ∧
          0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 = b.2.1+b.2.2) ∧
      ∀ P Q : RGPlanarPattern, rgPlanarTranslationRelated P Q →
        hmsosRgPlanarRealParts β hR P = hmsosRgPlanarRealParts β hR Q := by
  obtain ⟨c,C,D,C₀,ε,hc,hC,hD,hC₀,hlim,he⟩ := mixedEnvelopes
  filter_upwards [he] with β hβ
  obtain ⟨hR,hε,hr,hp,ht⟩ := hβ
  refine ⟨hR,?_,?_⟩
  · intro P
    dsimp only [hmsosRgPlanarRealParts]
    have hb := hmsosRgPlanarParts_envelopes β c C (ε β) C₀ hR hε hr hp P
    have ht := (lt_of_le_of_lt hb.2.1 ENNReal.ofReal_lt_top).ne
    have hf := (lt_of_le_of_lt hb.2.2.1 ENNReal.ofReal_lt_top).ne
    refine ⟨?_,ht,hf,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,?_⟩
    · rw [hb.1]
      exact ENNReal.add_ne_top.mpr ⟨ht,hf⟩
    · rw [hb.1,ENNReal.toReal_add ht hf]
  · intro P Q h
    unfold hmsosRgPlanarRealParts
    rw [hmsosRgPlanarParts_translation β hR P Q h]

end
end TiltedIsing.Impl.RG
