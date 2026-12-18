-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatRootedCount

/-! # The rooted canonical fat count with the source entropy correction

§4.1.1 [`sec:canonical-extension`]. The planar/periodic union is counted
without lift or reference multiplicities. Its factor two is absorbed by
a vanishing increase of the entropy rate using the common minimum size.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Quantitative transfer of the two source entropy bounds. -/
theorem canonicalFatEntropy_of_envelopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β c C D ε : ℝ) (C₀ : ℕ) (hβ : 0 < β) (hD : 0 ≤ D)
    (hR : 2 ≤ historyRadius β) (hε : 0 < ε) (hr : 0 < historyRadius β / 2)
    (hp : MixedPlanarConclusions β c C C₀ ε hR hε hr)
    (ht : MixedTorusConclusions β c C D C₀ ε hR hε hr)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ)) (r : HexVertex) (s : ℕ+) :
    let S := rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)) s
    S.Finite ∧ (S.ncard : ℝ) ≤
      Real.exp ((ε + 1/Real.sqrt β + (3*D)/(n : ℕ)) * (s : ℕ)) := by
  let q := quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r)
  let S := rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ q s
  obtain ⟨hf,hcount⟩ := rootedCanonicalFatPatterns_count_le K hK hn β hR r s
    (hp.2.2 r s).1 (ht.2.2 n Θ₁ Θ₂ q s).1
  refine ⟨hf,?_⟩
  change (S.ncard : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · obtain ⟨Q,P,hcard,hPQ,hroot,hconn,hfat⟩ := hne
    have hbudget := (canonicalCoefficients_bounds_of_envelopes K hK β c C D ε C₀
      hR hε hr hp ht P hconn).2.2.2 hfat
    have hsize : Real.sqrt β ≤ (s : ℕ) := by
      have hceil : Real.sqrt β ≤ historyBudget β := Nat.le_ceil _
      rw [hcard] at hbudget
      exact hceil.trans hbudget
    have hnpos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    have hsyspos := flatTorusSystole_pos n Θ₁ Θ₂
    have hsystole := flatTorusSystole_ge_third n Θ₁ Θ₂
    have hcor : D / flatTorusSystole n Θ₁ Θ₂ ≤ (3*D)/(n : ℕ) := by
      apply (div_le_div_iff₀ hsyspos hnpos).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsystole hD]
    have hcorr : 0 ≤ (3*D)/(n : ℕ) := by positivity
    have hs0 : (0 : ℝ) ≤ (s : ℕ) := Nat.cast_nonneg _
    have hthin : Real.exp (ε*(s : ℕ)) ≤ Real.exp ((ε+(3*D)/(n : ℕ))*(s : ℕ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hperiodic : Real.exp ((ε+D/flatTorusSystole n Θ₁ Θ₂)*(s : ℕ)) ≤
        Real.exp ((ε+(3*D)/(n : ℕ))*(s : ℕ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith :
        ε+D/flatTorusSystole n Θ₁ Θ₂ ≤ ε+(3*D)/(n : ℕ)) hs0)
    have hb : (S.ncard : ℝ) ≤ 2*Real.exp ((ε+(3*D)/(n : ℕ))*(s : ℕ)) := by
      have hc : (S.ncard : ℝ) ≤ (rootedMixedFatPatterns β hR r s).ncard +
          (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ q s).ncard := by exact_mod_cast hcount
      exact hc.trans ((add_le_add ((hp.2.2 r s).2.trans hthin)
        ((ht.2.2 n Θ₁ Θ₂ q s).2.trans hperiodic)).trans_eq (by ring))
    have hsqpos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hunit : 1 ≤ (1/Real.sqrt β)*(s : ℕ) := by
      have hh : (1 : ℝ) ≤ (s : ℕ)/Real.sqrt β := (le_div_iff₀ hsqpos).mpr (by simpa using hsize)
      simpa only [div_eq_mul_inv,one_mul,mul_comm] using hh
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have hh := Real.add_one_le_exp (1 : ℝ)
      norm_num at hh
      exact hh
    calc
      (S.ncard : ℝ) ≤ 2*Real.exp ((ε+(3*D)/(n : ℕ))*(s : ℕ)) := hb
      _ ≤ Real.exp 1*Real.exp ((ε+(3*D)/(n : ℕ))*(s : ℕ)) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp (1+(ε+(3*D)/(n : ℕ))*(s : ℕ)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp only [he,Set.ncard_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- The canonical rooted fat entropy bound, with the source correction
C/n and a vanishing common entropy rate, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_fatRootedCount :
    ∃ (C : ℝ) (ε : ℝ → ℝ), 0 < C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
        ∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ root s).Finite ∧
        ((rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((ε β+C/(n : ℕ))*(s : ℕ)) := by
  obtain ⟨c,C,D,C₀,ε,hc,hC,hD,hC₀,hlim,he⟩ := mixedEnvelopes
  let ε' := fun β => ε β+1/Real.sqrt β
  have hlim' : Tendsto ε' atTop (𝓝 0) := by
    have hh : Tendsto (fun β : ℝ => 1/Real.sqrt β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    simpa only [ε',add_zero] using hlim.add hh
  refine ⟨3*D,ε',by positivity,hlim',?_⟩
  intro K hK
  filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with β hβ hβpos
  obtain ⟨hR,hε,hr,hp,ht⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ hn root s
  let a := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) root
  let r := sortingRotateHex (sortingRotateHex a)
  have hroot : quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r) = root := by
    rw [show sortingRotateHex r = a from sortingRotateHex_cube a]
    exact quotientHexRepresentative_spec _ _
  have h := canonicalFatEntropy_of_envelopes K hK β c C D (ε β) C₀ hβpos hD.le
    hR hε hr hp ht (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) hn r s
  simpa only [hroot,ε'] using h

end
end TiltedIsing.Impl.RG

/-!
## Canonical rooted fat entropy

```lean
theorem canonicalCompletion_fatRootedCount :
    ∃ (C : ℝ) (ε : ℝ → ℝ), 0 < C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
        ∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ root s).Finite ∧
        ((rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((ε β+C/(n : ℕ))*(s : ℕ))
```

* Source rooted fat count, §4.1.1 [`sec:canonical-extension`]: `rootedCanonicalFatPatterns`
  counts final unordered torus patterns, with compatible references and
  decompositions existential rather than extra labels.
* Every root and positive size: the final `root`, `s` quantifiers.
* Constant scope: `C > 0` and the common vanishing function `ε` precede
  every slope set, inverse temperature, period, root and size.
* Source large-volume convention at §4.1.1 [`sec:canonical-extension`]: the explicit absolute bound
  `1000 ≤ (n : ℕ)`, also used in the choice-independence proof.
* Large inverse temperature and valid scales: the eventual quantifier
  and the existential proof `hR` of the common history-radius regime.
* Claimed exponential correction: `exp ((ε β+C/n)*s)`, with `C=3D`
  from the periodic bound and the proved absolute systole bound `n/3`.
* Enlarged entropy still vanishes: `Tendsto ε atTop (𝓝 0)`. In the proof
  it is the mixed-envelope rate plus `1/sqrt β`. The minimum fat size
  is at least `ceil(sqrt β)`, so this absorbs the union's factor two.
* Both small and large canonical branches are included: the former
  projects one planar rooted family, the latter lies in the periodic
  rooted family. Projection cannot increase the number of final patterns.

-/
