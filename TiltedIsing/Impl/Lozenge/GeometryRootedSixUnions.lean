-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryProposition

/-! # Rooting the six-union translation-orbit family

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: rooting at a specified triangle costs at most 2s.
The counted objects are actual unordered lozenge patterns; the
presentation and translating vector are witnesses, not pattern labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A representative presentation of an already counted orbit. -/
def sixUnionOrbitRepresentative {R δ κ : ℝ} {s : ℕ}
    (q : sixUnionPatternOrbits R δ κ s) : SixUnionPresentation R δ κ s := q.property.choose

/-- The representative belongs to the same translation orbit. -/
theorem sixUnionOrbitRepresentative_orbit {R δ κ : ℝ} {s : ℕ}
    (q : sixUnionPatternOrbits R δ κ s) :
    Quotient.mk lozengePatternTranslationSetoid
      (sixUnionUnorderedPattern (sixUnionOrbitRepresentative q).tiles) = q.val :=
  q.property.choose_spec

/-- The geometric six-union family rooted at one elementary triangle
(the proof of Proposition 3.12 [`prop:mixed-envelopes`]), with duplicate presentations removed. -/
def rootedSixUnionPatterns (R δ κ : ℝ) (s : ℕ) (root : HexVertex) :
    Set (Finset (Sym2 HexVertex)) :=
  {P | root ∈ lozengePatternSupport P ∧ ∃ p : SixUnionPresentation R δ κ s,
    sixUnionUnorderedPattern p.tiles = P}

/-- Forgetting the root yields one of the source translation orbits. -/
def rootedSixUnionOrbit {R δ κ : ℝ} {s : ℕ} {root : HexVertex}
    (P : rootedSixUnionPatterns R δ κ s root) : sixUnionPatternOrbits R δ κ s :=
  ⟨Quotient.mk _ P.val, by
    obtain ⟨p,hp⟩ := P.property.2
    exact ⟨p,congrArg (Quotient.mk _) hp⟩⟩

/-- Translate a rooted pattern to the chosen orbit representative. -/
theorem rootedSixUnion_has_translation {R δ κ : ℝ} {s : ℕ} {root : HexVertex}
    (P : rootedSixUnionPatterns R δ κ s root) :
    ∃ d : HexCoord, translateLozengePattern 1 d P.val =
      sixUnionUnorderedPattern (sixUnionOrbitRepresentative (rootedSixUnionOrbit P)).tiles := by
  exact Quotient.exact (s := lozengePatternTranslationSetoid)
    (sixUnionOrbitRepresentative_orbit (rootedSixUnionOrbit P)).symm

/-- Rooted patterns are encoded by their orbit and the image of the
specified root in its representative. -/
def rootedSixUnionCode {R δ κ : ℝ} {s : ℕ} {root : HexVertex}
    (P : rootedSixUnionPatterns R δ κ s root) :
    Σ q : sixUnionPatternOrbits R δ κ s, ↥(triangleSupport (sixUnionOrbitRepresentative q).tiles) :=
  ⟨rootedSixUnionOrbit P,
    ⟨gridTriangleTranslate 1 (rootedSixUnion_has_translation P).choose root, by
      have ht := rootedSixUnion_has_translation P
      have hx : gridTriangleTranslate 1 ht.choose root ∈
          lozengePatternSupport (translateLozengePattern 1 ht.choose P.val) := by
        rw [lozengePatternSupport_translate]
        exact (mem_translateTriangleSupport 1 ht.choose _ root).mpr P.property.1
      simpa only [ht.choose_spec, sixUnionUnorderedPattern_support] using hx⟩⟩

/-- Equal codes recover both the translation and the complete pattern. -/
theorem rootedSixUnionCode_injective {R δ κ : ℝ} {s : ℕ} {root : HexVertex} :
    Function.Injective (rootedSixUnionCode (R := R) (δ := δ) (κ := κ) (s := s) (root := root)) := by
  intro P Q he
  have hq : rootedSixUnionOrbit P = rootedSixUnionOrbit Q := congrArg Sigma.fst he
  have hv : gridTriangleTranslate 1 (rootedSixUnion_has_translation P).choose root =
      gridTriangleTranslate 1 (rootedSixUnion_has_translation Q).choose root :=
    congrArg (fun c => (c.2 : HexVertex)) he
  have hd : (rootedSixUnion_has_translation P).choose =
      (rootedSixUnion_has_translation Q).choose := by
    apply Prod.ext
    · have hh := congrArg (fun v : HexVertex => v.1.1) hv
      simpa [gridTriangleTranslate] using add_left_cancel hh
    · have hh := congrArg (fun v : HexVertex => v.1.2) hv
      simpa [gridTriangleTranslate] using add_left_cancel hh
  apply Subtype.ext
  have htP := (rootedSixUnion_has_translation P).choose_spec
  have htQ := (rootedSixUnion_has_translation Q).choose_spec
  have ht : translateLozengePattern 1 (rootedSixUnion_has_translation P).choose P.val =
      translateLozengePattern 1 (rootedSixUnion_has_translation Q).choose Q.val :=
    htP.trans ((congrArg (fun q => sixUnionUnorderedPattern (sixUnionOrbitRepresentative q).tiles) hq).trans htQ.symm)
  have hh := congrArg (translateLozengePattern 1 (-(rootedSixUnion_has_translation Q).choose))
    ht
  simpa only [hd, translateLozengePattern_add, neg_add_cancel, translateLozengePattern_zero] using hh

/-- The factor 2s in the proof of Proposition 3.12 [`prop:mixed-envelopes`], with finite actual pattern
families on both sides. -/
theorem rootedSixUnionPatterns_card_le {R δ κ : ℝ} {s : ℕ} (root : HexVertex)
    (hf : Finite (sixUnionPatternOrbits R δ κ s)) :
    (rootedSixUnionPatterns R δ κ s root).Finite ∧
      (rootedSixUnionPatterns R δ κ s root).ncard ≤
        2 * s * Nat.card (sixUnionPatternOrbits R δ κ s) := by
  letI := hf
  letI := Fintype.ofFinite (sixUnionPatternOrbits R δ κ s)
  have hi := rootedSixUnionCode_injective (R := R) (δ := δ) (κ := κ) (s := s) (root := root)
  have hfin : Finite (rootedSixUnionPatterns R δ κ s root) := Finite.of_injective _ hi
  refine ⟨Set.toFinite _,?_⟩
  have hc := Nat.card_le_card_of_injective _ hi
  have hb : Nat.card (Σ q : sixUnionPatternOrbits R δ κ s,
      ↥(triangleSupport (sixUnionOrbitRepresentative q).tiles)) ≤
      2 * s * Nat.card (sixUnionPatternOrbits R δ κ s) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
    calc
      _ ≤ ∑ _q : sixUnionPatternOrbits R δ κ s, 2 * s := by
        apply Finset.sum_le_sum
        intro q _
        simpa only [Fintype.card_coe, (sixUnionOrbitRepresentative q).size_eq] using
          card_triangleSupport_le (sixUnionOrbitRepresentative q).tiles
      _ = _ := by simp [Nat.mul_comm]
  exact hc.trans hb

end
end TiltedIsing.Impl.Lozenge
