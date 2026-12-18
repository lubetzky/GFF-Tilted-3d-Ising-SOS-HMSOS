-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgCovariance
public import TiltedIsing.Impl.RG.HmsosRgPlanarEnvelopes

/-! # The positive coefficient condition on the RG carrier

§6.2.3 [`sec:hmsos-rooting`]. The ENNReal sums are finite in the source temperature
range before their real values are used. The coefficient maps contain no
edge weights, boundary characters or sources.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris Filter Topology
noncomputable section
open scoped Classical

/-- Torus R1 on the generic RG carrier, §6.2.3 [`sec:hmsos-rooting`]: absolute
finite coefficient sums, their nonnegative real splitting, covariance,
and positive completion on every direction-labelled perfect matching. -/
theorem hmsosRgInput_checkPositive_torus :
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
    ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
    ∀ hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂,
      (∀ P : RGTorusPattern T,
        let a := hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P
        let b := hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P
        a.1 ≠ ⊤ ∧ a.2.1 ≠ ⊤ ∧ a.2.2 ≠ ⊤ ∧
          0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 = b.2.1+b.2.2) ∧
      (∀ P Q : RGTorusPattern T, rgTorusTranslationRelated T P Q →
        hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P =
          hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL Q) ∧
      ∀ M : RGTorusPerfectEdgeMatching T,
        0 < rgTorusPatternCompletion
          (fun P => (hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P).1) M.1 := by
  obtain ⟨c,C,hc,hC,hnum⟩ := canonicalCompletion_numericalBounds
  intro K hK
  filter_upwards [hnum K hK] with β hβ
  obtain ⟨hR,hnum⟩ := hβ
  refine ⟨hR,?_⟩
  intro T n Θ₁ Θ₂ hn hL
  refine ⟨?_,?_,?_⟩
  · intro P
    dsimp only [hmsosRgRealParts,hmsosRgCoefficientParts]
    have hb := hnum n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)
      (hmsosRgPattern_connected T n Θ₁ Θ₂ hL P)
    have ht := (lt_of_le_of_lt hb.2.1 ENNReal.ofReal_lt_top).ne
    have hf := (lt_of_le_of_lt hb.2.2.1 ENNReal.ofReal_lt_top).ne
    change _ ≠ ⊤ ∧ _ ≠ ⊤ ∧ _ ≠ ⊤ ∧ 0 ≤ ENNReal.toReal _ ∧
      0 ≤ ENNReal.toReal _ ∧ ENNReal.toReal _ = _
    refine ⟨?_,ht,hf,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,?_⟩
    · rw [hb.1]
      exact ENNReal.add_ne_top.mpr ⟨ht,hf⟩
    · rw [hb.1,ENNReal.toReal_add ht hf]
  · intro P Q h
    have hh := hmsosRgCoefficientParts_translation K hK β hR T n Θ₁ Θ₂ hn hL P Q h
    unfold hmsosRgRealParts
    rw [hh]
  · intro M
    exact lt_of_lt_of_le (by norm_num) (hmsosRgCompletion_one_le K hK β hR T n Θ₁ Θ₂ hL M)

/-- R1 on both generic RG carriers (§6.2.3 [`sec:hmsos-rooting`]). The coefficient
function domains omit all auxiliary dimer weights, characters and sources. -/
structure HmsosRgPositiveConclusion
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) : Prop where
  planar : ∀ P : RGPlanarPattern,
    let a := hmsosRgPlanarParts β hR P
    let b := hmsosRgPlanarRealParts β hR P
    a.1 ≠ ⊤ ∧ a.2.1 ≠ ⊤ ∧ a.2.2 ≠ ⊤ ∧
      0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 = b.2.1+b.2.2
  planarTranslation : ∀ P Q : RGPlanarPattern, rgPlanarTranslationRelated P Q →
    hmsosRgPlanarRealParts β hR P = hmsosRgPlanarRealParts β hR Q
  torus : ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
    ∀ hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂,
      (∀ P : RGTorusPattern T,
        let a := hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P
        let b := hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P
        a.1 ≠ ⊤ ∧ a.2.1 ≠ ⊤ ∧ a.2.2 ≠ ⊤ ∧
          0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ b.1 = b.2.1+b.2.2) ∧
      (∀ P Q : RGTorusPattern T, rgTorusTranslationRelated T P Q →
        hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P =
          hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL Q) ∧
      ∀ M : RGTorusPerfectEdgeMatching T,
        0 < rgTorusPatternCompletion
          (fun P => (hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P).1) M.1

/-- `thm:history-rg-input#check-positive`, §6.2.3 [`sec:hmsos-rooting`], on the
generic RG carriers: nonnegative absolutely finite coefficient sums,
translation covariance, and positive completion in every torus sector. -/
theorem hmsosRgInput_checkPositive
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      HmsosRgPositiveConclusion K hK β hR := by
  filter_upwards [hmsosRgInput_checkPositive_planar,hmsosRgInput_checkPositive_torus K hK]
    with β hp ht
  obtain ⟨hR,hp,hcov⟩ := hp
  obtain ⟨hR',ht⟩ := ht
  exact ⟨hR,hp,hcov,ht⟩

end
end TiltedIsing.Impl.RG
