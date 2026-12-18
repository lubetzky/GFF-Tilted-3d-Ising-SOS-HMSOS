-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderRecords
public import TiltedIsing.Impl.Transfer.InterfaceDecoderAnchor

/-! # Pointwise finite-volume agreement of the decoder (reference, `H`, `S`)

Lemma 6.15 [`lem:physical-reconstruction`] (the decoding is assumed to return the same data in all
sufficiently large volumes that contain the specified patch and defect list) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
(the proof of Theorem 6.3 [`thm:interface-gff-complete`]: "This finite decoding again agrees on all sufficiently large tori").  For a pair `(M, X)` of a physical tiling and a complete history over its reference, whose
plane matching has orientation `2` over the origin (the horizontal-face event `A_3(o)`), the decoder
`interfaceDecode` applied to the encoded configuration `interfaceJointEncode U beta M X` reproduces
the face-rooted history `interfacePalmHistory (M, X)` on the cubes `c` over a diagonal site `s` at which
every visible group meeting `s` is planar (the datum at `s` is not the exceptional value):

* the reference field agrees at every cube, unconditionally
  (`interfaceDecode_reference_agree`);
* the middle field `H` and the sorting field `S` agree at every cube over a planar site
  (`interfaceDecode_middle_agree`, `interfaceDecode_sorting_agree`).

The only inputs are the anchor conversion (`InterfaceDecoderAnchor.lean`), the covariance of the
reference cube under the translation by the anchor, and the lower-stage recovery lemma
(`InterfaceDecoderRecords.lean`).  The interface field `I` (third stage) is not treated here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)

/-- The base datum field of the encoder is the black orientation field of the plane matching. -/
theorem interfaceJointBaseField_eq (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    interfaceJointBaseField M =
      fun x => (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex x) := rfl

/-- The reference surface of `M` is the translate by the anchor `a = kk + 1` of the decoded
reference of its base field. -/
theorem interfaceReferenceSurface_eq_decRef (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    (interfaceReferenceSurface M).1 = physicalInterfaceCubeTranslate
      (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1, diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1,
        diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1) (interfaceDecRef (interfaceJointBaseField M)) := by
  rw [interfaceReferenceSurface_eq_matchingSurface]
  funext c
  simp only [physicalInterfaceCubeTranslate, interfaceJointBaseField_eq,
    interfaceDecRef_blackOrientationField]
  congr 1
  ext <;> simp [Prod.sub_def, Prod.add_def] <;> ring

/-- **Covariance of the reference cube under the anchor translation**: the reference cube of the
reference surface of `M` over the site `s` is the decoded reference cube translated by the anchor. -/
theorem referenceCube_interfaceReferenceSurface (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (s : ℤ × ℤ) :
    referenceCube (interfaceReferenceSurface M).1 s =
      interfaceDecRefCube (interfaceJointBaseField M) s +
        (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1, diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1,
          diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1) := by
  set a := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1 with ha
  have hne : (referenceOccupiedParams (interfaceDecRef (interfaceJointBaseField M)) s).Nonempty := by
    rw [referenceOccupiedParams_interfaceDecRef]
    exact ⟨interfaceDecHeight (interfaceJointBaseField M) s - 1, by simp⟩
  have hbdd : BddAbove (referenceOccupiedParams (interfaceDecRef (interfaceJointBaseField M)) s) := by
    rw [referenceOccupiedParams_interfaceDecRef]
    exact ⟨interfaceDecHeight (interfaceJointBaseField M) s, fun k hk => by
      simp only [Set.mem_setOf_eq] at hk; omega⟩
  have h := referenceCube_cubeTranslate (interfaceDecRef (interfaceJointBaseField M)) (a, a, a) s
    hne hbdd
  have hdp : diagProj ((a, a, a) : Cube) = (0, 0) := by simp [diagProj]
  rw [hdp] at h
  simp only [Prod.mk_zero_zero, add_zero] at h
  rw [interfaceReferenceSurface_eq_decRef, h, referenceCube_interfaceDecRef]

/-- The offset of a cube from the reference cube over its site is the same in the torus frame and
in the plane frame of the decoder. -/
theorem interfaceDec_offset_eq (c : Cube) :
    c + (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1, diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1,
        diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1) -
      referenceCube (interfaceReferenceSurface M).1 (diagProj c) =
    c - interfaceDecRefCube (interfaceJointBaseField M) (diagProj c) := by
  rw [referenceCube_interfaceReferenceSurface]
  abel

theorem xor_decide_ne (u v : Bool) [Decidable (u ≠ v)] : xor v (decide (u ≠ v)) = u := by
  cases u <;> cases v <;> simp

theorem diagProj_add_anchor (c : Cube) (a : ℤ) : diagProj (c + (a, a, a)) = diagProj c := by
  simp [diagProj]

/-- The field of the face-rooted history at a cube is the field of the pair at the cube translated by
the anchor. -/
theorem interfacePalmHistory_field_eq (p : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M)
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ p.1.1).val (blackVertex 0) = 2) (c : Cube) :
    (interfacePalmHistory p).middle c = p.2.lower.intermediate
        (c + (diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1,
          diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1,
          diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1)) ∧
    (interfacePalmHistory p).sorting c = p.2.lower.finalSurface
        (c + (diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1,
          diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1,
          diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1)) := by
  rw [interfacePalmHistory_eq_of_root p hroot]
  have e : ∀ a : ℤ, c - (-a, -a, -a) = c + (a, a, a) := by
    intro a; ext <;> simp [Prod.sub_def, Prod.add_def]
  refine ⟨?_, ?_⟩
  · change p.2.lower.intermediate _ = _
    rw [e]
  · change p.2.lower.finalSurface _ = _
    rw [e]

/-- **The reference agrees at every cube.** -/
theorem interfaceDecode_reference_agree
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2) (c : Cube) :
    (interfaceDecode (interfaceJointEncode U β M X)).reference c =
      (interfacePalmHistory ⟨M, X⟩).reference c := by
  rw [interfacePalmHistory_reference_eq ⟨M, X⟩ hroot c]
  change interfaceDecRef (interfaceJointBaseField M) c = _
  rw [interfaceJointBaseField_eq, interfaceDecRef_blackOrientationField]

/-- **The middle field `H` agrees at every cube over a planar site.** -/
theorem interfaceDecode_middle_agree
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2) (c : Cube)
    (hs : InterfaceDatumPlanar U β M X (diagProj c)) :
    (interfaceDecode (interfaceJointEncode U β M X)).middle c =
      (interfacePalmHistory ⟨M, X⟩).middle c := by
  set a := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1 with ha
  have hP : (interfacePalmHistory ⟨M, X⟩).middle c = X.lower.intermediate (c + (a, a, a)) :=
    (interfacePalmHistory_field_eq ⟨M, X⟩ hroot c).1
  rw [hP]
  have hc' : diagProj (c + (a, a, a)) = diagProj c := diagProj_add_anchor c a
  have key := interfaceDatum_firstStage_iff U β M X (diagProj c) hs (c + (a, a, a)) hc'
  have hoff := interfaceDec_offset_eq M c
  have hfirst : InterfaceDecFirst (interfaceJointEncode U β M X) c ↔
      X.lower.intermediate (c + (a, a, a)) ≠ (interfaceReferenceSurface M).1 (c + (a, a, a)) := by
    refine Iff.trans ?_ key
    unfold InterfaceDecFirst
    change (∃ g ∈ interfaceDecGroups (interfaceJointEncode U β M X).1 (diagProj c),
        c - interfaceDecRefCube (interfaceJointBaseField M) (diagProj c) ∈ g.firstStageChanges) ↔
      (∃ g ∈ interfaceDecGroups (interfaceJointEncode U β M X).1 (diagProj c),
        c + (a, a, a) - referenceCube (interfaceReferenceSurface M).1 (diagProj c) ∈
          g.firstStageChanges)
    rw [hoff]
  have href : interfaceDecRef (interfaceJointBaseField M) c =
      (interfaceReferenceSurface M).1 (c + (a, a, a)) := by
    rw [interfaceReferenceSurface_eq_decRef]
    simp only [physicalInterfaceCubeTranslate, ← ha, add_sub_cancel_right]
  change xor (interfaceDecRef (interfaceJointBaseField M) c)
    (decide (InterfaceDecFirst (interfaceJointEncode U β M X) c)) = _
  rw [href, decide_eq_decide.mpr hfirst]
  exact xor_decide_ne _ _

/-- **The sorting field `S` agrees at every cube over a planar site.** -/
theorem interfaceDecode_sorting_agree
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2) (c : Cube)
    (hs : InterfaceDatumPlanar U β M X (diagProj c)) :
    (interfaceDecode (interfaceJointEncode U β M X)).sorting c =
      (interfacePalmHistory ⟨M, X⟩).sorting c := by
  set a := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1 with ha
  have hP : (interfacePalmHistory ⟨M, X⟩).sorting c = X.lower.finalSurface (c + (a, a, a)) :=
    (interfacePalmHistory_field_eq ⟨M, X⟩ hroot c).2
  rw [hP]
  have hc' : diagProj (c + (a, a, a)) = diagProj c := diagProj_add_anchor c a
  have key := interfaceDatum_secondStage_iff U β M X (diagProj c) hs (c + (a, a, a)) hc'
  have hoff := interfaceDec_offset_eq M c
  have hsecond : InterfaceDecSecond (interfaceJointEncode U β M X) c ↔
      X.lower.finalSurface (c + (a, a, a)) ≠ X.lower.intermediate (c + (a, a, a)) := by
    refine Iff.trans ?_ key
    unfold InterfaceDecSecond
    change (∃ g ∈ interfaceDecGroups (interfaceJointEncode U β M X).1 (diagProj c),
        c - interfaceDecRefCube (interfaceJointBaseField M) (diagProj c) ∈ g.secondStageChanges) ↔
      (∃ g ∈ interfaceDecGroups (interfaceJointEncode U β M X).1 (diagProj c),
        c + (a, a, a) - referenceCube (interfaceReferenceSurface M).1 (diagProj c) ∈
          g.secondStageChanges)
    rw [hoff]
  have hmid : (interfaceDecode (interfaceJointEncode U β M X)).middle c =
      X.lower.intermediate (c + (a, a, a)) := by
    rw [interfaceDecode_middle_agree U β M X hroot c hs]
    exact (interfacePalmHistory_field_eq ⟨M, X⟩ hroot c).1
  change xor ((interfaceDecode (interfaceJointEncode U β M X)).middle c)
    (decide (InterfaceDecSecond (interfaceJointEncode U β M X) c)) = _
  rw [hmid, decide_eq_decide.mpr hsecond]
  exact xor_decide_ne _ _

/-! ## Statement

Source: Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
Lean: `interfaceDecode_reference_agree`, `interfaceDecode_middle_agree`, `interfaceDecode_sorting_agree`.
Quantifiers: all of `U`, `beta`, `n Theta_1 Theta_2`, the pair `(M, X)`, the cube `c`.  Premises: the plane
matching of `M` has orientation `2` over the origin (the horizontal-face event, the encoded
configuration lies in `interfaceJointHorizontalFace`); for the middle and sorting fields,
`InterfaceDatumPlanar U beta M X (diagProj c)`.  Conclusion: the field of `interfaceDecode (interfaceJointEncode U beta M X)`
at `c` equals the same field of the face-rooted history `interfacePalmHistory (M, X)`.  Constants: none.
NOT covered: the interface field `I` (third stage). -/

end

end TiltedIsing.Impl.Transfer

end
