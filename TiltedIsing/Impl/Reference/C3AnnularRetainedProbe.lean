-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularTopMask
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import all TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import all TiltedIsing.Impl.RG.O4ReferenceR1Candidate
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity

/-! # Fixed retained position probes for the transported C.3 cutoffs -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The position probe in the fixed retained fields after the inverse
signed field conversion. The phase is in the transported period `T`. -/
@[expose] noncomputable def packet7C3RetainedPositionProbe (c L T : ℝ) (a : ℂ)
    (β : Bool × Bool) (x : ℝ × ℝ) : Gen (irDim c L) :=
  ∑ j : IRPair c L,
    (if decide (j.2 = 1) = β.1 then
      ((T : ℂ)^2)⁻¹ * Complex.exp
        (referenceDensityTorusRawFourierPhase T j.1.val (if β.2 then x else -x))
      else 0) •
    ((if β.2 then -a⁻¹ else a⁻¹) • Pi.single (phiIdx (irEquiv c L j) (!β.2)) 1)

/-- The scale-zero restriction on generators underlying the native exterior projection. -/
noncomputable def packet7C3UVRetainedGenerator (b c L : ℝ) :
    Gen (irDim b L) →ₗ[ℂ] Gen (irDim c L) :=
  nativeUVRestrictGen b c L

/-- The generator restriction induces the actual native exterior projection. -/
theorem packet7C3UVRetainedGenerator_map (b c L : ℝ) :
    ExteriorAlgebra.map (packet7C3UVRetainedGenerator b c L) =
      gmt20NativeRestrictModes b c L := by rfl

private theorem signedProjection_embedded_colour {m n : ℕ} (e : Fin m ↪ Fin n)
    (a : ℂ) (black : Bool) (i : Fin m) :
    packet7C3SignedFieldProjection e a (if black then blackVector (e i) else whiteVector (e i)) =
      (if black then -a⁻¹ else a⁻¹) • (if black then blackVector i else whiteVector i) := by
  cases black <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, packet7C3SignedFieldProjection,
      firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white,
      e.injective.eq_iff, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]

private theorem signedProjection_colour_zero {m n : ℕ} (e : Fin m ↪ Fin n)
    (a : ℂ) (black : Bool) (j : Fin n) (hj : j ∉ Set.range e) :
    packet7C3SignedFieldProjection e a (if black then blackVector j else whiteVector j) = 0 := by
  have h (i : Fin m) : e i ≠ j := fun hi => hj ⟨i,hi⟩
  cases black <;>
    simp [packet7C3SignedFieldProjection, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, h]

private theorem fourierMask_colour {n : ℕ} (keep : Fin n → Prop) [DecidablePred keep]
    (black : Bool) (j : Fin n) :
    packet7C3FourierMask keep (if black then blackVector j else whiteVector j) =
      if keep j then (if black then blackVector j else whiteVector j) else 0 := by
  by_cases hj : keep j <;> cases black <;>
    simp [packet7C3FourierMask, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, hj]

private theorem embed_phiGen_single_phi {m : ℕ} (i : Fin m) (p : Bool) :
    phiEmbedGen (phiGen (Pi.single (phiIdx i p) 1 : Gen m)) = Pi.single (phiIdx i p) 1 := by
  rw [phiGen_single]
  apply phiEmbedGen_phiPart
  have hi := i.isLt
  cases p <;> simp [phiIdx]; omega

/-- The actual masked signed projection in the C.3 cumulant gives a
position probe independent of the upper cutoff, once the retained modes
lie inside its plateau. Both the native and canonical mode labels are
kept until after the restriction. -/
theorem packet7C3MaskedPositionProbe_eq_retained
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (β : Bool × Bool) (x : ℝ × ℝ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius ((M : ℤ)+k+1)
    let c := packet7InitialRadius G
    let m := irDim b L
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans
        (referenceDensityTorusFieldModeEquiv T hT (M+1)).toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let J := ((phiGen.comp (gmt20NativeUVExternalGen m)).comp
      (packet7C3SignedFieldProjection e a)).comp (packet7C3FourierMask keep)
    irModes c L ⊆ irModes b L →
    (∀ n ∈ irModes c L, nativeUVC3TopCutoff T top M n ≠ 0) →
    packet7C3UVRetainedGenerator b c L (phiEmbedGen (J (referenceUV_positionFieldVector
      T hT (M+1) β.1 β.2 x))) = packet7C3RetainedPositionProbe c L T a β x := by
  classical
  intro s P T hT b c m e a keep J hsub hkeep
  let v (j : Fin (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1)))) :=
    if β.2 then blackVector j else whiteVector j
  let σ : ℂ := if β.2 then -a⁻¹ else a⁻¹
  let R := (packet7C3UVRetainedGenerator b c L).comp (phiEmbedGen.comp J)
  let p j := referenceUV_positionProbe T hT (M+1) β.1 (if β.2 then x else -x) j
  let f j := p j • R (v j)
  let inc : IRPair c L ↪ IRPair b L :=
    ⟨fun j => (⟨j.1.val, hsub j.1.property⟩, j.2),
      fun j j' h => Prod.ext (Subtype.ext (congrArg (fun u : IRPair b L => u.1.val) h))
        (congrArg (fun u : IRPair b L => u.2) h)⟩
  let I := inc.trans ((irEquiv b L).toEmbedding.trans e)
  have hdecode (j : IRPair b L) :
      referenceDensityTorusDecode T hT (M+1) (e (irEquiv b L j)) =
        packet7C3_uvMode_topEmbedding s L hs hL k hk M j := by
    simp only [e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
      referenceDensityTorusDecode]
  have hfield (j : IRPair b L) :
      R (v (e (irEquiv b L j))) =
        if hj : j.1.val ∈ irModes c L then
          σ • Pi.single (phiIdx (irEquiv c L (⟨j.1.val, hj⟩, j.2)) (!β.2)) 1 else 0 := by
    have hm : keep (e (irEquiv b L j)) ↔ nativeUVC3TopCutoff T top M j.1.val ≠ 0 := by
      simp only [keep, hdecode, packet7C3_uvMode_topEmbedding]
      rfl
    simp only [R, J, LinearMap.comp_apply, v, fourierMask_colour]
    by_cases hj : j.1.val ∈ irModes c L
    · simp only [dite_eq_left hj, ite_eq_left (hm.mpr (hkeep _ hj)), signedProjection_embedded_colour,
        map_smul, nativeUVExternalGen_colour, embed_phiGen_single_phi, packet7C3UVRetainedGenerator,
        nativeUVRestrictGen_phi,
        dite_eq_left hj, σ]
    · rw [dite_eq_right hj]
      by_cases hactive : keep (e (irEquiv b L j))
      · simp only [ite_eq_left hactive, signedProjection_embedded_colour, map_smul, nativeUVExternalGen_colour,
          embed_phiGen_single_phi, packet7C3UVRetainedGenerator, nativeUVRestrictGen_phi,
          dite_eq_right hj, smul_zero]
      · simp only [ite_eq_right hactive, map_zero]
  have hout (j) (hj : j ∉ Set.range e) : R (v j) = 0 := by
    simp only [R, J, LinearMap.comp_apply, v, fourierMask_colour]
    by_cases hactive : keep j
    · simp only [ite_eq_left hactive, signedProjection_colour_zero e a β.2 j hj, map_zero]
    · simp only [ite_eq_right hactive, map_zero]
  have hin (j : IRPair c L) : f (I j) =
      (if decide (j.2 = 1) = β.1 then ((T : ℂ)^2)⁻¹ *
        Complex.exp (referenceDensityTorusRawFourierPhase T j.1.val (if β.2 then x else -x))
        else 0) • (σ • Pi.single (phiIdx (irEquiv c L j) (!β.2)) 1) := by
    have hj : (inc j).1.val ∈ irModes c L := j.1.property
    change p (e (irEquiv b L (inc j))) • R (v (e (irEquiv b L (inc j)))) = _
    rw [hfield, dite_eq_left hj]
    simp only [p, referenceUV_positionProbe, hdecode, packet7C3_uvMode_topEmbedding, inc]
    rfl
  simp only [referenceUV_positionFieldVector, map_sum, map_smul]
  change (∑ j, f j) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map I)) (f := f)]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => hin j
  · intro j _ hj
    by_cases he : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := he
      let u := (irEquiv b L).symm i
      have hi : (irEquiv b L) u = i := Equiv.apply_symm_apply _ _
      have hu : u.1.val ∉ irModes c L := by
        intro h
        apply hj
        let j₀ : IRPair c L := (⟨u.1.val,h⟩,u.2)
        exact Finset.mem_map.mpr ⟨j₀, Finset.mem_univ _, congrArg e hi⟩
      rw [← hi]
      simp only [f, hfield, dite_eq_right hu, smul_zero]
    · simp only [f, hout j he, smul_zero]

/-- All scale-zero modes are on the plateau of the transported top
cutoff for `1 ≤ M` at the retained radius `2*s`. -/
theorem packet7C3Retained_topCutoff_eq_one
    (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (top : NativeUVC3TopDilation)
    (M : ℕ) (hM : 1 ≤ M) (n : ℤ × ℤ) (hn : n ∈ irModes (2*s) L) :
    nativeUVC3TopCutoff (s*L) top M n = 1 := by
  rw [nativeUVC3_irModes_dilate s L hs hL] at hn
  have hr := (Finset.mem_filter.mp hn).2
  have hp : (2 : ℝ) ≤ 2^M := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hM
  unfold nativeUVC3TopCutoff
  apply GMT17Native.chartProfile.eq_one
  rw [zpow_neg, zpow_natCast, mul_assoc]
  change (top : ℝ) * ((2^M : ℝ)⁻¹ * planeNorm (adaptedMode (s*L) n)) ≤ 1
  have hd : (2^M : ℝ)⁻¹ * planeNorm (adaptedMode (s*L) n) ≤ 1 :=
    (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using hr.le.trans hp)
  exact (mul_le_of_le_one_left
    (mul_nonneg (by positivity) (planeNorm_nonneg _)) top.property.2).trans hd

end TiltedIsing.Impl.Reference
