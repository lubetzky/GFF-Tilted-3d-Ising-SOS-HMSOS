-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedSupportCount

import Mathlib.Tactic

/-!
# The supports of the fat allocation are fat, for the HMSOS family

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]; Definition 4.4 [`def:rg-witness`]. A pattern with nonzero fat allocation is the union of
a six-class witness `W`, fat-labelled patterns of nonzero fat coefficient, and a thin remainder of
thin mass below `δ|U|`. Witnesses are `(ε_rec, R/2)`-fat (`overlap_fat_shape` of the six-class
record) and fat-labelled patterns are `(ε_β, R/2)`-fat (`torus_fat_shape`); both radii are
`historyRadius β / 2`. `rgMarkedUnion_isFat` gives fatness `(64(ε_β + ε_rec) + 32 δ, R/2)`.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

theorem hmsosRg_fatSupports_isFat
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (P : RGTorusPattern T)
    (hne : rgMarkedFatPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
      ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
      (hmsosRgSixClassWitnessFamily K hK β T hT) x s δ P.1 ≠ 0) :
    rgIsFatTorusPattern T P
      ⟨64 * ((hmsosRgAdmissible K hK).epsilon β + hmsosRgSixClassRecordEpsilon K hK β) +
        32 * δ, by
          have h1 := (hmsosRgAdmissible K hK).epsilon_pos β hβ
          have h2 := hmsosRgSixClassRecordEpsilon_pos K hK β hβ
          positivity⟩
      ⟨historyRadius β / 2, hmsosRgSixClassRecordRadius_pos K hK β hβ⟩ := by
  classical
  let D := hmsosRgAdmissible K hK
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have h1 := D.epsilon_pos β hβ
  have h2 := hmsosRgSixClassRecordEpsilon_pos K hK β hβ
  obtain ⟨W, C, G, hWm, hWx, hWs, hWU, hCfam, hGC, hGmass, hGt, hFf⟩ :=
    rgMarkedFatPart_ne_zero _ _ _ x s δ P.1 hne
  have hCsz := rgMarkedOverlapFamily_size_le hCfam
  have hCszN : ∑ Q ∈ C, rgTorusPatternSize Q ≤ P.1.card := by exact_mod_cast hCsz
  have hWsz : rgTorusPatternSize W ≤ P.1.card := Finset.card_le_card hWU
  have hFC : C \ G ∪ G = C := Finset.sdiff_union_of_subset hGC
  have hU : P.1 = W.1 ∪ ((C \ G) ∪ G).biUnion (fun Q => Q.1) := by
    rw [hFC]
    exact hCfam.2.2.2.symm
  have hsize : rgTorusPatternSize W + ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ 2 * P.1.card := by
    have : ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ ∑ Q ∈ C, rgTorusPatternSize Q :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  have hmono : ∀ Q : RGTorusPattern T, ∀ (ε : {x : ℝ // 0 < x}),
      ε.1 ≤ 64 * (D.epsilon β + hmsosRgSixClassRecordEpsilon K hK β) + 32 * δ →
      rgIsFatTorusPattern T Q ε ⟨historyRadius β / 2, hmsosRgSixClassRecordRadius_pos K hK β hβ⟩ →
      rgIsFatTorusPattern T Q
        ⟨64 * (D.epsilon β + hmsosRgSixClassRecordEpsilon K hK β) + 32 * δ, by positivity⟩
        ⟨historyRadius β / 2, hmsosRgSixClassRecordRadius_pos K hK β hβ⟩ := by
    intro Q ε hε hf
    exact rgIsFatTorusPattern_mono_epsilon T Q ε _ _ hε hf
  have hfat : ∀ Q ∈ insert W (C \ G),
      rgIsFatTorusPattern T Q ⟨D.epsilon β + hmsosRgSixClassRecordEpsilon K hK β, by positivity⟩
        ⟨historyRadius β / 2, hmsosRgSixClassRecordRadius_pos K hK β hβ⟩ := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQF
    · have hf := (hmsosRgMarkedWitnessBounds_sixClass K hK).overlap_fat_shape β hβ () hξ T hT Q hWm
        (by simpa [hmsosRgMarkedWitnessBounds_sixClass] using hWm)
      exact rgIsFatTorusPattern_mono_epsilon T Q _ _ _ (by simp [hmsosRgMarkedWitnessBounds_sixClass]; linarith) hf
    · have hcf := hFf Q hQF
      have hfatQ := D.torus_fat_envelope_support β hβ () hξ T hT Q hcf
      have hf := D.torus_fat_shape β hβ () hξ T hT Q hfatQ
      exact rgIsFatTorusPattern_mono_epsilon T Q _ _ _ (by simp; linarith) hf
  have key := rgMarkedUnion_isFat P W (C \ G) G δ hδ
    ⟨D.epsilon β + hmsosRgSixClassRecordEpsilon K hK β, by positivity⟩
    ⟨historyRadius β / 2, hmsosRgSixClassRecordRadius_pos K hK β hβ⟩ hU hsize
    (by exact_mod_cast hGmass.le) hfat
  exact key

end
end TiltedIsing.Impl.RG
end
