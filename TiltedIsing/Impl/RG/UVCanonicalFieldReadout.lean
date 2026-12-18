-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import all TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import TiltedIsing.Impl.RG.UVCanonicalTaylor
import Mathlib.Tactic

/-! # Generator entries of the physical retained UV readout -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The signed physical projection of a canonical generator has one
retained entry when its mode survives and vanishes off the retained
modes. The black colour uses the inverse field factor with a minus sign. -/
theorem packet9UV_canonicalFieldReadout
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
    let v i := if black then blackVector i else whiteVector i
    (∀ j : IRPair b L, R (v (e (irEquiv b L j))) =
      if hj : j.1.val ∈ irModes c L then
        (if black then -a⁻¹ else a⁻¹) •
          Pi.single (phiIdx (irEquiv c L (⟨j.1.val, hj⟩, j.2)) (!black)) 1
      else 0) ∧
      ∀ i ∉ Set.range e, R (v i) = 0 := by
  classical
  intro s T hT c b d E e a keep J R v
  have hdecode (j : IRPair b L) :
      referenceDensityTorusDecode T hT (M+1) (e (irEquiv b L j)) =
        packet7C3_uvMode_topEmbedding s L hs hL k hk M j := by
    simp only [e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
      referenceDensityTorusDecode, E]
  constructor
  · intro j
    have hm : keep (e (irEquiv b L j)) ↔ nativeUVC3TopCutoff T top M j.1.val ≠ 0 := by
      simp only [keep, hdecode, packet7C3_uvMode_topEmbedding]
      rfl
    simp only [R, J, LinearMap.comp_apply, v, fourierMask_colour]
    by_cases hj : j.1.val ∈ irModes c L
    · have hj' : j.1.val ∈ irModes (2*s) L := by
        have hs' : 2*s = c := by dsimp [s, c]; ring
        rwa [hs']
      have hk' := packet7C3Retained_topCutoff_eq_one s L hs hL top M hM j.1.val hj'
      simp only [dite_eq_left hj, ite_eq_left (hm.mpr (by rw [hk']; exact one_ne_zero)),
        signedProjection_embedded_colour, map_smul, nativeUVExternalGen_colour,
        embed_phiGen_single_phi, packet7C3UVRetainedGenerator, nativeUVRestrictGen_phi,
        dite_eq_left hj]
    · rw [dite_eq_right hj]
      by_cases hactive : keep (e (irEquiv b L j))
      · simp only [ite_eq_left hactive, signedProjection_embedded_colour, map_smul, nativeUVExternalGen_colour,
          embed_phiGen_single_phi, packet7C3UVRetainedGenerator, nativeUVRestrictGen_phi,
          dite_eq_right hj, smul_zero]
      · simp only [ite_eq_right hactive, map_zero]
  · intro i hi
    simp only [R, J, LinearMap.comp_apply, v, fourierMask_colour]
    by_cases hactive : keep i
    · simp only [ite_eq_left hactive, signedProjection_colour_zero e a black i hi, map_zero]
    · simp only [ite_eq_right hactive, map_zero]

end TiltedIsing.Impl.RG.Weak51
