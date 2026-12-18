-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeComponents

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A history is determined by its two actual defect families. The intermediate reference is
included to type the inner family; both surfaces then follow from the patch identities. -/
theorem sosGrouping_history_ext
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (houter : h.outerDefects = k.outerDefects)
    (hinter : h.intermediate = k.intermediate)
    (hinner : HEq h.innerDefects k.innerDefects) : h = k := by
  rcases h with ⟨F, hF, sF, H, pH, mH, cH, tH, K, hK, sK, S, pS, mS, cS, tS⟩
  rcases k with ⟨F', hF', sF', H', pH', mH', cH', tH', K', hK', sK',
    S', pS', mS', cS', tS'⟩
  dsimp only at houter hinter hinner
  subst F'
  cases hinter
  have hK' : K = K' := eq_of_heq hinner
  subst K'
  have hS' : S = S' := cS.trans cS'.symm
  cases hS'
  rfl

/-- Patch equality is insensitive to separation proof data and respects equality of the
actual finite defect family. -/
theorem sosGrouping_axisPatch_congr {i : Fin 3} {H : Cube → Bool}
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i H))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
    (hFG : F = G) :
    combineAxisDefectFamily n Θ₁ Θ₂ i H F hF =
      combineAxisDefectFamily n Θ₁ Θ₂ i H G hG := by
  cases hFG
  rfl

/-- Canonical independent-component labels attached to one source history. -/
def sosGrouping_canonicalComponents (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ := ⟨h, C⟩

/-- The canonical components have disjoint reference footprints. -/
theorem sosGrouping_canonicalComponents_disjoint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ∀ C ∈ (Finset.univ : Finset (historyOverlapGraph h).ConnectedComponent),
      ∀ D ∈ (Finset.univ : Finset (historyOverlapGraph h).ConnectedComponent), C ≠ D →
        Disjoint (sosIndependentHistoryComponentFootprint (sosGrouping_canonicalComponents h C))
          (sosIndependentHistoryComponentFootprint (sosGrouping_canonicalComponents h D)) := by
  intro C _ D _ hne
  exact historyFootprint_disjoint h C D hne

/-- Recombining all canonical component outer families recovers the original outer family
exactly (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_canonicalOuterFamily
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosIndependentOuterFamily Finset.univ (sosGrouping_canonicalComponents h) =
      h.outerDefects := by
  ext d
  change (d ∈ Finset.univ.biUnion (fun C : (historyOverlapGraph h).ConnectedComponent =>
    sosSelectedOuterSubfamily h (fun D => D = C))) ↔ d ∈ h.outerDefects
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, hd⟩
    exact (Finset.mem_filter.mp hd).1
  · intro hd
    exact ⟨(historyOverlapGraph h).connectedComponentMk (Sum.inl ⟨d, hd⟩),
      Finset.mem_filter.mpr ⟨hd, ⟨hd, rfl⟩⟩⟩

/-- The intermediate in the canonical insertion is the original intermediate surface. -/
theorem sosGrouping_canonicalIntermediate
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosIndependentIntermediate Finset.univ (sosGrouping_canonicalComponents h)
      (sosGrouping_canonicalComponents_disjoint h) = h.intermediate := by
  unfold sosIndependentIntermediate
  exact (sosGrouping_axisPatch_congr _ _ _ _ (sosGrouping_canonicalOuterFamily h)).trans
    h.intermediateIsPatch.symm

end TiltedIsing.Impl.Sos

end
