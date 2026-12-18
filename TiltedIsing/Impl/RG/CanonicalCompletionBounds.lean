-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalCompletion

/-! # Finiteness of the canonical completion

§4.1.1 [`sec:canonical-extension`]: the canonical choices inherit the planar or periodic
coefficient bounds, and hence the finite matching sum is finite.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance canonicalCompletionBoundsTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- An injective planar lift has precisely the torus tile count,
§4.1.1 [`sec:canonical-extension`]. -/
theorem CanonicalPlanarExtension.card {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P) :
    E.pattern.card = P.card := by
  calc
    E.pattern.card = (E.pattern.image (fun e =>
        projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e))).card :=
      (Finset.card_image_of_injOn E.injective).symm
    _ = P.card := congrArg Finset.card E.projects

/-- Every canonical branch retains the same thin/fat numerical bounds
and minimum fat size as its source envelope, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCoefficients_bounds_of_envelopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β c C D ε : ℝ) (C₀ : ℕ) (hR : 2 ≤ historyRadius β)
    (hε : 0 < ε) (hr : 0 < historyRadius β / 2)
    (hp : MixedPlanarConclusions β c C C₀ ε hR hε hr)
    (ht : MixedTorusConclusions β c C D C₀ ε hR hε hr)
    {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    let a := canonicalCoefficients K hK β hR P
    a.1 = a.2.1 + a.2.2 ∧
      a.2.1 ≤ ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
      a.2.2 ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
      (a.2.2 ≠ 0 → historyBudget β ≤ P.card) := by
  dsimp only
  unfold canonicalCoefficients
  split_ifs with hs he he
  · let E := Classical.choice he
    have hb := hp.1 E.reference E.pattern E.in_reference
    change mixedCoefficient E.reference β hR E.pattern = _ ∧
      mixedThinCoefficient E.reference β hR E.pattern ≤ _ ∧
      mixedFatCoefficient E.reference β hR E.pattern ≤ _ ∧ _
    rw [← E.card]
    exact ⟨hb.1, hb.2.1, hb.2.2.1, fun hn => (hb.2.2.2 hn).1⟩
  · exact ⟨by simp, bot_le, bot_le, by simp⟩
  · let φ := Classical.choose he
    have hb := ht.1 n Θ₁ Θ₂ φ P
    exact ⟨hb.1, hb.2.1, hb.2.2.1, fun hn => (hb.2.2.2 hc hn).1⟩
  · exact ⟨by simp, bot_le, bot_le, by simp⟩

/-- Finiteness of all canonical coefficients follows from the two source
envelopes, §4.1.1 [`sec:canonical-extension`]. No occurrence in a physical-sector matching
is assumed of the small-pattern branch. -/
theorem canonicalCoefficients_ne_top_of_envelopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β c C D ε : ℝ) (C₀ : ℕ) (hR : 2 ≤ historyRadius β)
    (hε : 0 < ε) (hr : 0 < historyRadius β / 2)
    (hp : MixedPlanarConclusions β c C C₀ ε hR hε hr)
    (ht : MixedTorusConclusions β c C D C₀ ε hR hε hr)
    {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (canonicalCoefficients K hK β hR P).1 ≠ ⊤ := by
  unfold canonicalCoefficients
  split_ifs with hs he he
  · let E := Classical.choice he
    have hb := hp.1 E.reference E.pattern E.in_reference
    change mixedCoefficient E.reference β hR E.pattern ≠ ⊤
    rw [hb.1]
    exact ENNReal.add_ne_top.mpr
      ⟨(lt_of_le_of_lt hb.2.1 ENNReal.ofReal_lt_top).ne,
        (lt_of_le_of_lt hb.2.2.1 ENNReal.ofReal_lt_top).ne⟩
  · exact ENNReal.zero_ne_top
  · let φ := Classical.choose he
    have hb := ht.1 n Θ₁ Θ₂ φ P
    change periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β)
      (historyBudget β) (historyLength β) (historyRadius β) hR P ≠ ⊤
    rw [hb.1]
    exact ENNReal.add_ne_top.mpr
      ⟨(lt_of_le_of_lt hb.2.1 ENNReal.ofReal_lt_top).ne,
        (lt_of_le_of_lt hb.2.2.1 ENNReal.ofReal_lt_top).ne⟩
  · exact ENNReal.zero_ne_top

/-- A finite sum of finite canonical activity products is finite,
§4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_ne_top_of_coefficientsFinite
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hf : ∀ P ∈ canonicalCompletionPatterns M,
      (canonicalCoefficients K hK β hR P).1 ≠ ⊤) :
    canonicalCompletion K hK β hR M ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  intro F hF
  apply ENNReal.prod_ne_top
  intro P hP
  exact hf P (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 hP)

/-- The canonical matching weight is finite and positive for every torus
tiling at all sufficiently large inverse temperatures, §4.1.1 [`sec:canonical-extension`].
The temperature regime is independent of the torus and matching. -/
theorem canonicalCompletion_eventually_finite_positive
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)),
        canonicalCompletion K hK β hR M ≠ ⊤ ∧
          0 < canonicalCompletion K hK β hR M := by
  obtain ⟨c,C,D,C₀,ε,_,_,_,_,_,he⟩ := mixedEnvelopes
  filter_upwards [he] with β hβ
  obtain ⟨hR,hε,hr,hp,ht⟩ := hβ
  refine ⟨hR, ?_⟩
  intro n Θ₁ Θ₂ M
  exact ⟨canonicalCompletion_ne_top_of_coefficientsFinite K hK β hR M
    (fun P _ => canonicalCoefficients_ne_top_of_envelopes K hK β c C D (ε β) C₀
      hR hε hr hp ht P), canonicalCompletion_pos K hK β hR M⟩

/-- The source's thin/fat scalar displays and minimum fat size hold
simultaneously for all canonical patterns, with absolute constants
chosen before the slope set, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_numericalBounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
        ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
          ∀ (n Θ₁ Θ₂ : ℕ+) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          ((honeycombTorus n Θ₁ Θ₂).induce
            (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
          let a := canonicalCoefficients K hK β hR P
          a.1 = a.2.1 + a.2.2 ∧
            a.2.1 ≤ ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
            a.2.2 ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
            (a.2.2 ≠ 0 → historyBudget β ≤ P.card) := by
  obtain ⟨c,C,D,C₀,ε,hc,hC,_,_,_,he⟩ := mixedEnvelopes
  refine ⟨c,C,hc,hC,?_⟩
  intro K hK
  filter_upwards [he] with β hβ
  obtain ⟨hR,hε,hr,hp,ht⟩ := hβ
  exact ⟨hR, fun _ _ _ P hP => canonicalCoefficients_bounds_of_envelopes K hK
    β c C D (ε β) C₀ hR hε hr hp ht P hP⟩

end
end TiltedIsing.Impl.RG
