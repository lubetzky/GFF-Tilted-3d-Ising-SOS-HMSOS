-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

/-! # Translated source columns on the actual sampler cutoff -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Translate an edge and retain its label. -/
def item5TranslateSource (u : Pt) (e : CoefficientRgEdge) : CoefficientRgEdge :=
  item5SourceAt (anchor e + u) e.2

private theorem item5TranslateSource_anchor (u : Pt) (e : CoefficientRgEdge) :
    anchor (item5TranslateSource u e) = anchor e + u := item5SourceAt_anchor _ _

namespace Item5SourceTrimAddress

/-- The actual positive trim probes commute with a simultaneous translation
of their source word and fields. The column weight is unchanged and
the selected input query follows the translation. -/
theorem probe_translate (D : KernelChart) (k : ℕ) (e : PosWord) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (u : Pt) (i : Item5SourceTrimAddress) :
    let p := probe D k e n a x i
    probe D k (item5TranslateSource u e.1, e.2.map (item5TranslateSource u)) n a
      (fun l => x l + u) i = ⟨p.slot.translateSources u, p.weight⟩ := by
  classical
  dsimp only
  rcases i with _ | ⟨π, i⟩
  · rfl
  · by_cases hn : n = 2
    · subst n
      rcases i with _ | ⟨v, b, c, w⟩
      · rfl
      · simp only [probe, dite_true, Fin.cast_refl, bilinearProbe,
          Item5RemainderSlot.translateSources, Function.comp_apply, List.map_cons, List.map_nil,
          item5TranslateSource_anchor, add_sub_add_right_eq_sub, ← add_assoc]
        rfl
    · have hp : probe D k e n a x (.inr (π, i)) = ⟨⟨e.1 :: e.2, n, a, x⟩, 0⟩ := by
        simp only [probe, hn, dite_false]
      rw [hp, probe, dite_eq_right hn]
      rfl

/-- The source trim selects the same relative columns at every anchor. -/
theorem window_translate (Z : Item5SamplingWindow) (e : PosWord) (n : ℕ) (u : Pt) :
    window Z (item5TranslateSource u e.1, e.2.map (item5TranslateSource u)) n = window Z e n := by
  classical
  simp only [window, List.map_eq_nil_iff]

end Item5SourceTrimAddress

end TiltedIsing.Impl.RG.Packet3
