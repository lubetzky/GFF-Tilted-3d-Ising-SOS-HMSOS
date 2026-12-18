-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVCanonicalFieldReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusFourierTestMap
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import Mathlib.Tactic

/-! # Selected generator rows of the canonical UV projection -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

private theorem fieldIndex_cases {d : ℕ} (i : Fin (2*d)) :
    ∃ (black : Bool) (j : Fin d), i = referenceUV_fieldGeneratorIndex black j := by
  by_cases hi : i.val < d
  · exact ⟨true, ⟨i.val, hi⟩, Fin.ext rfl⟩
  · refine ⟨false, ⟨i.val-d, by omega⟩, Fin.ext ?_⟩
    change i.val = d + (i.val-d)
    omega

private theorem fieldIndex_eq {d : ℕ} (black white : Bool) (i j : Fin d) :
    referenceUV_fieldGeneratorIndex black i = referenceUV_fieldGeneratorIndex white j ↔
      black = white ∧ i = j := by
  cases black <;> cases white <;> simp [referenceUV_fieldGeneratorIndex, Fin.ext_iff] <;> omega

private theorem fieldIndex_single {d : ℕ} (black : Bool) (i : Fin d) :
    (Pi.single (referenceUV_fieldGeneratorIndex black i) 1 : GeneratorSpace d) =
      if black then blackVector i else whiteVector i := by
  cases black <;> rfl

/-- A selected physical retained row is a single canonical coordinate
with the signed inverse field factor. This row identifies the label
before forming its contribution to the exterior minor. -/
theorem packet9UV_canonicalFieldReadout_row
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M) (black : Bool) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let hT := mul_pos hs hL
    let c := packet7InitialRadius D
    let b := gmt20NativeUVRadius ((M : ℤ)+k+1)
    let d := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let J := ((phiGen.comp (gmt20NativeUVExternalGen d)).comp
      (packet7C3SignedFieldProjection e a)).comp (packet7C3FourierMask keep)
    let R := (packet7C3UVRetainedGenerator b c L).comp (phiEmbedGen.comp J)
    ∀ (j : IRPair b L) (hj : j.1.val ∈ irModes c L) i,
      R (Pi.single i 1) (phiIdx (irEquiv c L (⟨j.1.val, hj⟩, j.2)) (!black)) =
        if i = referenceUV_fieldGeneratorIndex black (e (irEquiv b L j))
        then (if black then -a⁻¹ else a⁻¹) else 0 := by
  classical
  intro s T hT c b d E e a keep J R j hj i
  obtain ⟨colour, mode, rfl⟩ := fieldIndex_cases i
  rw [fieldIndex_single]
  obtain ⟨hIn, hOut⟩ := packet9UV_canonicalFieldReadout D hL k hs hk top M hM colour
  change (∀ j' : IRPair b L, R (if colour then blackVector (e (irEquiv b L j'))
      else whiteVector (e (irEquiv b L j'))) =
    if hp : j'.1.val ∈ irModes c L then (if colour then -a⁻¹ else a⁻¹) •
      Pi.single (phiIdx (irEquiv c L (⟨j'.1.val, hp⟩, j'.2)) (!colour)) 1 else 0) at hIn
  change ∀ i ∉ Set.range e, R (if colour then blackVector i else whiteVector i) = 0 at hOut
  by_cases hm : mode ∈ Set.range e
  · obtain ⟨i', rfl⟩ := hm
    obtain ⟨j', rfl⟩ := (irEquiv b L).surjective i'
    rw [hIn]
    simp only [fieldIndex_eq, e.injective.eq_iff, (irEquiv b L).injective.eq_iff]
    by_cases hp : j'.1.val ∈ irModes c L
    · rw [dite_eq_left hp]
      have hh :
          phiIdx (irEquiv c L (⟨j.1.val, hj⟩, j.2)) (!black) =
            phiIdx (irEquiv c L (⟨j'.1.val, hp⟩, j'.2)) (!colour) ↔
            colour = black ∧ j' = j := by
        rw [phiIdx_inj, (irEquiv c L).injective.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hmode, hw⟩, hb⟩
          refine ⟨by cases colour <;> cases black <;> simp_all, Prod.ext (Subtype.ext ?_) hw.symm⟩
          exact (congrArg Subtype.val hmode).symm
        · rintro ⟨rfl, rfl⟩
          simp
      simp only [Pi.smul_apply, Pi.single_apply, hh]
      by_cases h : colour = black ∧ j' = j
      · simp [h, h.1]
      · simp [h]
    · rw [dite_eq_right hp, Pi.zero_apply, if_neg]
      rintro ⟨_, rfl⟩
      exact hp hj
  · rw [hOut mode hm, Pi.zero_apply, if_neg]
    intro he
    exact hm ⟨_, (fieldIndex_eq _ _ _ _ |>.mp he).2.symm⟩

end TiltedIsing.Impl.RG.Weak51
