-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePalmIdentity
public import TiltedIsing.Impl.Transfer.InterfaceHorizontalFaceEvent

/-! # The face-rooted history of a pair is the unrooted reading translated by the anchor

Proposition 6.19 [`prop:physical-interface-law`] (the diagonal history law conditioned on a horizontal reference
face gives the physical joint law of `(I, S, H, phi)`, "rooted by `phi(0) = 0`") and Lemma 6.15 [`lem:physical-reconstruction`]
(the decoding map).  The Palm history `interfacePalmHistory (M, X)` of the Palm identity
(`Transfer/InterfacePalmIdentity.lean`) is defined through the common-root section of the sampling
correspondence, with a junk constant off the horizontal-face event.  This file proves that on the
event it is the unrooted reading `interfaceHistoryRead X = (I, S, H, phi_M)` of the pair translated
by the anchor `(-a, -a, -a)`, where `a` is any integer with `H_M(a, a) = a` (`H_M` the volume-window
lift of the tiling `M`): `interfacePalmHistory_eq_translate`.  In particular the junk branch is not
used on the event, and the Palm history is a deterministic cubic translate of the history of the pair.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The three-stage Tetris history of an interface: `(I, T₃ I, T₂ T₃ I, T₁ T₂ T₃ I)` in the source's
numbering, i.e. `(I, S, H, phi)` (`tetris 2`, `tetris 1`, `tetris 0`). -/
def interfaceTetrisHistory (I : Cube → Bool) : InterfacePhysicalHistory :=
  ⟨I, tetris 2 I, tetris 1 (tetris 2 I), tetris 0 (tetris 1 (tetris 2 I))⟩

/-- Cubic translation of every field of a physical history, `field' c = field (c - v)`. -/
def interfaceHistoryTranslateCube (v : Cube) (h : InterfacePhysicalHistory) :
    InterfacePhysicalHistory :=
  ⟨physicalInterfaceCubeTranslate v h.interface, physicalInterfaceCubeTranslate v h.sorting,
    physicalInterfaceCubeTranslate v h.middle, physicalInterfaceCubeTranslate v h.reference⟩

/-- The history of a pair (tiling `M`, complete history `X` over its reference) is the Tetris history
of its interface (`T₃ I = S`, `T₂ S = H`, `T₁ H = phi`). -/
theorem interfaceHistoryRead_eq_tetrisHistory {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (X : InterfaceHistoryOf M) :
    interfaceHistoryRead X = interfaceTetrisHistory X.interface := by
  unfold interfaceHistoryRead interfaceTetrisHistory
  rw [X.verticalTetris, X.lower.innerTetris, X.lower.outerTetris]

/-- Tetris maps commute with cubic translations on the periodic configurations. -/
theorem interfaceTetris_cubeTranslate {K : ℕ} (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K) (v : Cube) (i : Fin 3) :
    tetris i (physicalInterfaceCubeTranslate v σ) =
      physicalInterfaceCubeTranslate v (tetris i σ) := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K σ hσ i
  funext c
  have ht := tetris_translate i σ hends (-v) c
  change tetris i (fun x => σ (x + -v)) c = tetris i σ (c + -v) at ht
  change tetris i (fun x => σ (x - v)) c = tetris i σ (c - v)
  convert ht using 1 <;> congr 1 <;> ext <;>
    simp [Prod.sub_def, Prod.add_def, sub_eq_add_neg]

/-- The Tetris history of a translated interface is the translated Tetris history. -/
theorem interfaceTetrisHistory_cubeTranslate (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    interfaceTetrisHistory (physicalInterfaceCubeTranslateAction v I).1 =
      interfaceHistoryTranslateCube v (interfaceTetrisHistory I.1) := by
  obtain ⟨K, hK, _⟩ := I.2
  have h2 : tetris 2 I.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have h1 : tetris 1 (tetris 2 I.1) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ K _ h2 1
  unfold interfaceTetrisHistory interfaceHistoryTranslateCube
  simp only [physicalInterfaceCubeTranslateAction_val]
  rw [interfaceTetris_cubeTranslate I.1 hK v 2, interfaceTetris_cubeTranslate _ h2 v 1,
    interfaceTetris_cubeTranslate _ h1 v 0]

/-- The vertical action on interfaces is the cubic translation by `(0, 0, k)`. -/
theorem physicalInterfaceVerticalAction_val_eq (k : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    (physicalInterfaceVerticalAction k I).1 = physicalInterfaceCubeTranslate (0, 0, k) I.1 := by
  rw [physicalInterfaceVerticalAction_val]
  funext c
  simp [interfaceVerticalTranslate, physicalInterfaceCubeTranslate, Prod.sub_def, sub_eq_add_neg]

/-- The rerooting shift at the origin is a vertical cubic translation by minus the reference column
height at the origin. -/
theorem interfacePhysicalHistoryShift_zero (h : InterfacePhysicalHistory) :
    interfacePhysicalHistoryShift 0 h =
      interfaceHistoryTranslateCube (0, 0, -TiltedIsing.columnHeight h.reference 0) h := by
  unfold interfacePhysicalHistoryShift interfaceHistoryTranslateCube
  have key : ∀ (k : ℤ) (f : Cube → Bool),
      interfaceHistoryRerootField k (interfaceHistoryTranslateField 0 f) =
        physicalInterfaceCubeTranslate (0, 0, -k) f := by
    intro k f
    funext c
    simp [interfaceHistoryRerootField, interfaceHistoryTranslateField, physicalInterfaceCubeTranslate,
      Prod.sub_def]
  simp only [key]

/-- The third-stage final height of the root of a face-rooted interface. -/
theorem physicalSosFinalHeight_rootOf (I' : UnboundedBubbleFreeInterface n Θ₁ Θ₂)
    (h : physicalSosFinalHeight (physicalInterfaceThirdStageHeight I') 0 = 0) :
    physicalSosFinalHeight (physicalInterfaceThirdStageHeight (physicalInterfaceRootOf I').1) 0 =
      - physicalInterfaceRootHeight I' := by
  have hroot : physicalInterfaceThirdStageHeight (physicalInterfaceRootOf I').1 =
      physicalHmsosTranslate (0, 0, -physicalInterfaceRootHeight I')
        (physicalInterfaceThirdStageHeight I') :=
    physicalInterfaceThirdStageHeight_vertical I' _
  rw [hroot]
  have := physicalSosFinal_translate
    (⟨physicalInterfaceThirdStageHeight I', physicalInterfaceThirdStageHeight_periodic I'⟩ :
      PhysicalSosHeightClass n Θ₁ Θ₂) (0, 0, -physicalInterfaceRootHeight I')
  rw [show physicalSosFinalHeight (physicalHmsosTranslate (0, 0, -physicalInterfaceRootHeight I')
      (physicalInterfaceThirdStageHeight I')) =
    physicalHmsosTranslate (0, 0, -physicalInterfaceRootHeight I')
      (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I')) from this]
  simp only [physicalHmsosTranslate]
  have h0 : physicalSosFinalHeight (physicalInterfaceThirdStageHeight I') (0, 0) = 0 := h
  simp [h0]

/-- The common-root history of the root of a face-rooted interface has the interface itself as its
event interface. -/
theorem commonRootEventInterface_rootOf (I' : UnboundedBubbleFreeInterface n Θ₁ Θ₂)
    (h : physicalSosFinalHeight (physicalInterfaceThirdStageHeight I') 0 = 0) :
    physicalInterfaceCommonRootEventInterface
        (physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
          (physicalInterfaceRootOf I')) = I' := by
  unfold physicalInterfaceCommonRootEventInterface
  rw [commonRoot_fst_eq (physicalInterfaceRootOf I'), commonRoot_palm_eq (physicalInterfaceRootOf I')]
  rw [physicalSosFinalHeight_rootOf I' h, neg_neg]
  change physicalInterfaceVerticalAction (physicalInterfaceRootHeight I')
    (physicalInterfaceVerticalAction (-physicalInterfaceRootHeight I') I') = I'
  rw [physicalInterfaceVerticalAction_comp, add_neg_cancel, physicalInterfaceVerticalAction_zero]

/-- The reference column height at the origin of a rooted interface is its final SOS height. -/
theorem columnHeight_image_eq_final (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    TiltedIsing.columnHeight I.image (0, 0) =
      physicalSosFinalHeight (physicalInterfaceThirdStageHeight I) (0, 0) := by
  have hh : ∀ (h : ℤ × ℤ → ℤ) (x : ℤ × ℤ), TiltedIsing.columnHeight (sosSpin h) x = h x := by
    intro h x
    rw [← charge_column_eq_columnHeight]
    exact charge_graphColumn (h x)
  rw [physicalInterfaceImage_eq_sosSpin_final I]
  exact hh _ _

/-- **The Palm history of a face-rooted diagonal history** (the rooted physical history of the
sampling correspondence): if `a` satisfies `H_M(a, a) = a` for the volume-window lift of the matching
of `D`, the face-rooted history of `D` is the Tetris history of the translate `τ_{(-a,-a,-a)} I_D` of
its interface. -/
theorem interfaceDiagPalmHistory_eq (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) (a : ℤ)
    (ha : diagonalTilingVolumeLift n Θ₁ Θ₂ D.1.1 D.1.2 (a, a) = a) :
    interfaceDiagPalmHistory D =
      interfaceTetrisHistory (physicalInterfaceCubeTranslateAction (-a, -a, -a) D.2.2.1).1 := by
  obtain ⟨J, rfl⟩ := (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).surjective D
  set D := physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂ J with hD
  have hrep : D.2.2.1 = J.1 := rfl
  let I' : UnboundedBubbleFreeInterface n Θ₁ Θ₂ := physicalInterfaceDiagonalAction (-a) J.1
  have hI' : I' = physicalInterfaceCubeTranslateAction (-a, -a, -a) D.2.2.1 := by
    rw [hrep]; rfl
  have hface : physicalSosFinalHeight (physicalInterfaceThirdStageHeight I') 0 = 0 := by
    have := (faceRooted_translate_iff J (-a)).2 (by simpa using ha)
    exact this
  let R := physicalInterfaceRootOf I'
  let P0 := physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) R
  have hev : physicalInterfaceCommonRootEventInterface P0 = I' :=
    commonRootEventInterface_rootOf I' hface
  have hsec : physicalInterfaceDiagonalCommonRootSection P0 = D := by
    unfold physicalInterfaceDiagonalCommonRootSection
    rw [hev]
    have : (physicalInterfaceDiagonalStripOrbitEquiv n Θ₁ Θ₂).symm (Quotient.mk _ I') = J := by
      rw [Equiv.symm_apply_eq]
      exact (Quotient.sound ⟨-a, rfl⟩ :
        (Quotient.mk _ J.1 : PhysicalInterfaceDiagonalOrbit n Θ₁ Θ₂) = Quotient.mk _ I').symm
    rw [this]
  have hE : physicalInterfaceDiagonalHorizontalFaceEvent D := by
    rw [← hsec]; exact physicalInterfaceDiagonalCommonRootSection_event P0
  have hsymm : (physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm ⟨D, hE⟩ = P0 := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext hsec.symm
  unfold interfaceDiagPalmHistory
  simp only [hE, ↓reduceDIte]
  rw [hsymm]
  unfold interfaceCommonRootPhysicalHistory
  have hPR : (physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P0 = R :=
    Equiv.symm_apply_apply _ _
  rw [hPR, ← hI']
  -- R = vertical translate of I'; its history is the translated history of I'
  have hR : interfacePhysicalHistoryOfRoot R =
      interfaceHistoryTranslateCube (0, 0, -physicalInterfaceRootHeight I')
        (interfaceTetrisHistory I'.1) := by
    have := interfaceTetrisHistory_cubeTranslate I' (0, 0, -physicalInterfaceRootHeight I')
    rw [← this]
    unfold interfacePhysicalHistoryOfRoot interfaceTetrisHistory
    have hv : R.1.1 = (physicalInterfaceCubeTranslateAction (0, 0, -physicalInterfaceRootHeight I')
        I').1 := by
      change (physicalInterfaceVerticalAction (-physicalInterfaceRootHeight I') I').1 = _
      rw [physicalInterfaceVerticalAction_val_eq, physicalInterfaceCubeTranslateAction_val]
    rw [hv]
  rw [hR, interfacePhysicalHistoryShift_zero]
  -- the reference column height at the origin of the rerooted history is `- rootHeight`
  have hk : TiltedIsing.columnHeight
      (interfaceHistoryTranslateCube (0, 0, -physicalInterfaceRootHeight I')
        (interfaceTetrisHistory I'.1)).reference 0 = - physicalInterfaceRootHeight I' := by
    have h1 : (interfaceHistoryTranslateCube (0, 0, -physicalInterfaceRootHeight I')
        (interfaceTetrisHistory I'.1)).reference = R.1.image := by
      rw [← hR]; rfl
    rw [h1]
    have h3 := columnHeight_image_eq_final R.1
    have h4 := physicalSosFinalHeight_rootOf I' hface
    have h5 : physicalSosFinalHeight (physicalInterfaceThirdStageHeight R.1) (0, 0) =
        - physicalInterfaceRootHeight I' := h4
    change TiltedIsing.columnHeight R.1.image (0, 0) = _
    rw [h3, h5]
  rw [hk]
  unfold interfaceHistoryTranslateCube
  have key : ∀ f : Cube → Bool, physicalInterfaceCubeTranslate (0, 0, -(-physicalInterfaceRootHeight I'))
      (physicalInterfaceCubeTranslate (0, 0, -physicalInterfaceRootHeight I') f) = f := by
    intro f
    rw [physicalInterfaceCubeTranslate_add]
    have : ((0 : ℤ), (0 : ℤ), -(-physicalInterfaceRootHeight I')) +
        ((0 : ℤ), (0 : ℤ), -physicalInterfaceRootHeight I') = (0, 0, 0) := by
      ext <;> simp
    rw [this]
    funext c
    change f (c - (0, 0, 0)) = f c
    rw [show c - (0, 0, 0) = c by ext <;> simp [Prod.sub_def]]
  simp only [key]

/-- **Uniqueness of the anchor**: at most one integer `a` has `H_M(a, a) = a` (the reference height at
the origin grows strictly along the diagonal lift, `physicalSosFinal_diagonal_strictMono`). -/
theorem interfaceAnchor_unique (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) (a b : ℤ)
    (ha : diagonalTilingVolumeLift n Θ₁ Θ₂ D.1.1 D.1.2 (a, a) = a)
    (hb : diagonalTilingVolumeLift n Θ₁ Θ₂ D.1.1 D.1.2 (b, b) = b) : a = b := by
  obtain ⟨J, rfl⟩ := (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).surjective D
  let S : PhysicalSosHeightClass n Θ₁ Θ₂ :=
    ⟨physicalInterfaceThirdStageHeight J.1, physicalInterfaceThirdStageHeight_periodic J.1⟩
  have key : ∀ k : ℤ, physicalSosFinalHeight (physicalInterfaceThirdStageHeight
      (physicalInterfaceDiagonalAction k J.1)) 0 =
        physicalSosFinalHeight (physicalHmsosTranslate (k, k, k) S.1) 0 := by
    intro k
    simp only [physicalInterfaceDiagonalAction, physicalInterfaceThirdStageHeight_cubeTranslate]
    rfl
  have hfa := (faceRooted_translate_iff J (-a)).2 (by simpa using ha)
  have hfb := (faceRooted_translate_iff J (-b)).2 (by simpa using hb)
  rw [key] at hfa hfb
  have := (physicalSosFinal_diagonal_strictMono S).injective (hfa.trans hfb.symm)
  omega

/-- **The Palm history of a pair is the unrooted reading translated by the anchor**
(Proposition 6.19 [`prop:physical-interface-law`]; the decoding map Lemma 6.15 [`lem:physical-reconstruction`]): for a pair `(M, X)` of a
physical tiling and a complete history over its reference, and an integer `a` with `H_M(a, a) = a`
(`H_M` the volume-window lift of `M`; such an `a` exists, and is unique by
`interfaceAnchor_unique`, exactly on the horizontal-face event, `horizontalFaceEvent_iff`), the
face-rooted history `interfacePalmHistory (M, X)` is the unrooted reading `(I, S, H, phi_M)` of the
pair, every field translated by `(-a, -a, -a)`. -/
theorem interfacePalmHistory_eq_translate
    (p : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) (a : ℤ)
    (ha : diagonalTilingVolumeLift n Θ₁ Θ₂ p.1.1 p.1.2 (a, a) = a) :
    interfacePalmHistory p =
      interfaceHistoryTranslateCube (-a, -a, -a) (interfaceHistoryRead p.2) := by
  have hD : (interfacePairEquiv n Θ₁ Θ₂ p).2.2.1 = ⟨p.2.interface, p.2.interfaceAdmissible⟩ := rfl
  unfold interfacePalmHistory
  rw [interfaceDiagPalmHistory_eq (interfacePairEquiv n Θ₁ Θ₂ p) a ha, hD,
    interfaceTetrisHistory_cubeTranslate, interfaceHistoryRead_eq_tetrisHistory]

/-! ## Statement

Source: Proposition 6.19 [`prop:physical-interface-law`] (the diagonal history law conditioned on a
horizontal reference face; the face-rooted history `(I, S, H, phi)` rooted by `phi(0) = 0`), and the
decoding map, Lemma 6.15 [`lem:physical-reconstruction`].
Lean: `interfaceDiagPalmHistory_eq` (diagonal carrier) and `interfacePalmHistory_eq_translate` (pairs):
for every pair `p = (M, X)` and every integer `a` with `H_M(a,a) = a` (`H_M` = `diagonalTilingVolumeLift`
of `M`, the volume-window lift; the horizontal face of the reference over the diagonal site `(a, a)`),
`interfacePalmHistory p = interfaceHistoryTranslateCube (-a,-a,-a) (interfaceHistoryRead X)`, i.e. the
four fields `(I, S, H, phi_M)` of the pair, each `f` replaced by `c ↦ f (c + (a,a,a))`.  Quantifiers:
all parameters free (`n Θ₁ Θ₂`, `p`, `a`); no perturbation, no `β`, no `hn`; constants: none.
Premises: the single hypothesis `H_M(a,a) = a`, which is the horizontal-face event itself
(`horizontalFaceEvent_iff`, `interfaceJointHorizontalFace_iff_event`) and determines `a` uniquely
(`interfaceAnchor_unique`).  So on the event `interfacePalmHistory` equals an explicit cubic translate
and the junk branch of its definition is unused. -/

end

end TiltedIsing.Impl.Transfer

end
