-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPatternBridge
public import TiltedIsing.Impl.RG.HmsosRgCommonBulk

/-! # Common planar coefficients and linear-sized exceptions

The R3 verification at §6.2.3 [`sec:hmsos-rooting`]; §4.1.1 [`sec:canonical-extension`].
The planar value is independent of the chosen extendable lift, for all
three parts. The input pattern uses the generic RG carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section

/-- `thm:history-rg-input#check-locality`, §6.2.3 [`sec:hmsos-rooting`]. The fixed
small-pattern rule agrees with every extendable planar lift; all exceptions
have at least `cstar*n` lozenges. The constant depends only on compact slopes. -/
theorem hmsosRgInput_checkLocality
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ cstar : ℝ, 0 < cstar ∧
      ∀ (β : ℝ) (hR : 2 ≤ historyRadius β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+),
      1000 ≤ (n : ℕ) →
      ∀ (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
        (IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
          ∀ E : CanonicalPlanarExtension (hmsosRgPattern T n Θ₁ Θ₂ hL P.1),
            hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P = E.coefficients β hR) ∧
        (IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
          ¬ Nonempty (CanonicalPlanarExtension (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) →
            hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P = (0,0,0)) ∧
        (¬ IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
          cstar*(n : ℕ) ≤ rgTorusPatternSize P) ∧
        ((rgTorusPatternSize P : ℝ) < cstar*(n : ℕ) →
          IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) ∧
        (IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
          ∃ L : HmsosRgSmallLift (hmsosRgPattern T n Θ₁ Θ₂ hL P.1),
            rgPlanarPatternSize L.pattern = rgTorusPatternSize P ∧
            hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P =
              hmsosRgPlanarParts β hR L.pattern) := by
  obtain ⟨cstar,hc,hex⟩ := canonicalCompletion_exception_size K hK
  refine ⟨cstar,hc,?_⟩
  intro β hR T n Θ₁ Θ₂ hn hL P
  have hbound : ¬ IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
      cstar*(n : ℕ) ≤ rgTorusPatternSize P := by
    intro hns
    simpa only [hmsosRgPattern_card,rgTorusPatternSize] using
      hex n Θ₁ Θ₂ _ (hmsosRgPattern_connected T n Θ₁ Θ₂ hL P) hns
  refine ⟨?_,?_,hbound,?_,?_⟩
  · intro hs E
    exact canonicalCoefficients_small_eq K hK hn β hR _ hs E
  · intro hs he
    exact canonicalCoefficients_small_unextendable K hK β hR _ hs he
  · intro hs
    by_contra hn
    exact (not_le_of_gt hs) (hbound hn)
  · intro hs
    obtain ⟨L,hLcoef⟩ := canonicalCoefficients_commonBulk K hK hn β hR
      (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)
      (hmsosRgPattern_black T n Θ₁ Θ₂ hL P.1)
      (hmsosRgPattern_matching T n Θ₁ Θ₂ hL P.1 P.2.2.1)
      (hmsosRgPattern_connected T n Θ₁ Θ₂ hL P) hs
    exact ⟨L,by simpa only [hmsosRgPattern_card,rgTorusPatternSize] using L.card,hLcoef⟩

end
end TiltedIsing.Impl.RG
