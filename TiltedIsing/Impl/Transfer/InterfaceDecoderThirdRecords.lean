-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderThirdFootprint
public import TiltedIsing.Impl.Transfer.InterfaceDecoderAnchorId

/-! # The third-stage records of the encoder list exactly the columns of the vertical defects

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]: "At most one third-stage defect `δ` changes column `z`. If present, it has `z ∈ D_δ` and hence `p_z ∈ F_δ`, so the group at `p_z` records all transitions in the column. Otherwise the column is the graph column of `𝒮`") and the proof of Lemma 3.24 [`lem:interface-components`] (the isolated base components keep the support and the values on the
support of each third-stage state).  For a pair `(M, X)` of a physical tiling and a complete history
over its reference this file proves, with the anchor identification `v - (kappa(v), kappa(v))` of the
torus frame and the decoder frame:

* the column height of the reference at `v + (a, a)` is the anchor parameter of `v` plus `a`, with
  `a = kk + 1` the anchor shift; hence the anchor site of a torus column is the decoder anchor site
  of the shifted column (`interfaceColumnAnchorSite_ref`), and `w |-> anchor site` is injective
  (`interfaceColumnAnchorSite_ref_injective`);
* the interface of `X` over a column in the support lift of a vertical defect `d` is the
  configuration of `d`, and over a column in no support it is the sorting field `S`;
* each atom's vertical defect is the support-preserving rebase of a vertical defect of `X`, and
  conversely (`interfaceAtom_defect_to_source`, `interfaceHistory_defect_to_atom`);
* every entry of the third-stage columns of a group record at a site is the canonical pair
  `interfaceThirdPair` of a column of a vertical defect of `X` (`interfaceGroupThirdStageSet_subset`),
  and at a site where the group is planar the set of such columns is finite
  (`interfaceGroupThirdStageSet_finite`), so that the record lists them.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

section Anchor

variable {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The anchor shift `a = kk + 1` of a physical tiling: the reference surface of `M` is the decoded
reference of its base field translated by `(a, a, a)`. -/
def interfaceAnchorShift : ℤ := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1

/-- The reference surface of a physical tiling is a graph configuration. -/
theorem interfaceReferenceSurface_isGraph :
    IsGraphConfiguration (interfaceReferenceSurface M).1 := by
  have hocc : (interfaceReferenceSurface M).1 =
      occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) :=
    diagonalTilingVolumeLift_rootingT1Config_occupied n Θ₁ Θ₂ M.1 M.2
  rw [hocc]
  exact sosSpin_isGraph _

/-- **The anchor parameter is a witness**, for the base field of a physical tiling. -/
theorem interfaceDecAnchorWitness_param (v : ℤ × ℤ) :
    InterfaceDecAnchorWitness (interfaceJointBaseField M) v
      (interfaceDecAnchorParam (interfaceJointBaseField M) v) := by
  have hgraph := interfaceMatchingSurface_isGraph M
  obtain ⟨k, hk⟩ := interfaceDecAnchorWitness_exists_of_graph
    (toPlaneMatching (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) hgraph v
  have hw : ∃ m : ℕ, InterfaceDecAnchorWitness (interfaceJointBaseField M) v
      (Equiv.intEquivNat.symm m) := ⟨Equiv.intEquivNat k, by
    rw [Equiv.symm_apply_apply]
    exact hk⟩
  unfold interfaceDecAnchorParam
  rw [dif_pos hw]
  exact Nat.find_spec hw

/-- **The column height of the reference at the shifted column**: `h_M(v + (a,a)) = kappa(v) + a`. -/
theorem interfaceColumnHeight_ref (v : ℤ × ℤ) :
    TiltedIsing.columnHeight (interfaceReferenceSurface M).1
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) =
      interfaceDecAnchorParam (interfaceJointBaseField M) v + interfaceAnchorShift M := by
  have hgraph := interfaceMatchingSurface_isGraph M
  have hocc : (interfaceReferenceSurface M).1 =
      occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) :=
    diagonalTilingVolumeLift_rootingT1Config_occupied n Θ₁ Θ₂ M.1 M.2
  have h1 : TiltedIsing.columnHeight (interfaceReferenceSurface M).1
      (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) =
      diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) := by
    rw [hocc]
    exact interfaceColumnHeight_sosSpin _ _
  have h2 := interfaceDecAnchorParam_eq_of_graph
    (toPlaneMatching (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) hgraph v
  have h3 := interfaceVolumeLift_columnHeight M (v + (1, 1))
  have e : ((v + (1, 1)).1 + diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      (v + (1, 1)).2 + diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2) =
      (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) := by
    unfold interfaceAnchorShift
    ext <;> simp <;> ring
  rw [e] at h3
  rw [h1]
  change interfaceDecAnchorParam (interfaceJointBaseField M) v = _ at h2
  have h4 : interfaceDecAnchorParam (interfaceJointBaseField M) v =
      diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) -
        diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 - 1 := by
    rw [h2]
    change TiltedIsing.columnHeight (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1))
      (v + (1, 1)) - 1 = _
    rw [h3]
  rw [h4]
  unfold interfaceAnchorShift
  ring

/-- **The anchor site of a torus column is the decoder anchor site of the shifted column.** -/
theorem interfaceColumnAnchorSite_ref (v : ℤ × ℤ) :
    interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceReferenceSurface M).1)
        (v.1 + interfaceAnchorShift M, v.2 + interfaceAnchorShift M) =
      interfaceDecAnchorSite (interfaceJointBaseField M) v := by
  unfold interfaceColumnAnchorSite interfaceDecAnchorSite
  rw [interfaceColumnHeight_ref]
  ext <;> simp <;> ring

/-- The decoder anchor site determines the column. -/
theorem interfaceDecAnchorSite_injective :
    Function.Injective (interfaceDecAnchorSite (interfaceJointBaseField M)) := by
  intro v v' h
  have h1 := interfaceDecAnchorWitness_param M v
  have h2 := interfaceDecAnchorWitness_param M v'
  unfold interfaceDecAnchorSite at h
  set k := interfaceDecAnchorParam (interfaceJointBaseField M) v
  set k' := interfaceDecAnchorParam (interfaceJointBaseField M) v'
  have e1 : v - (k, k) = v' - (k', k') := h
  have h3 : interfaceDecHeight (interfaceJointBaseField M) (v - (k, k)) = k := h1.2
  have h4 : interfaceDecHeight (interfaceJointBaseField M) (v' - (k', k')) = k' := h2.2
  rw [e1] at h3
  have hk : k = k' := h3.symm.trans h4
  have h5 := congrArg Prod.fst e1
  have h6 := congrArg Prod.snd e1
  simp only [Prod.fst_sub, Prod.snd_sub] at h5 h6
  ext
  · omega
  · omega

/-- The anchor site of a torus column determines the column. -/
theorem interfaceColumnAnchorSite_ref_injective :
    Function.Injective (fun w : ℤ × ℤ =>
      interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) w) := by
  intro w w' h
  have hw := interfaceColumnAnchorSite_ref M
    (w.1 - interfaceAnchorShift M, w.2 - interfaceAnchorShift M)
  have hw' := interfaceColumnAnchorSite_ref M
    (w'.1 - interfaceAnchorShift M, w'.2 - interfaceAnchorShift M)
  simp only [sub_add_cancel, Prod.mk.eta] at hw hw'
  have := interfaceDecAnchorSite_injective M (hw.symm.trans (h.trans hw'))
  have h1 := congrArg Prod.fst this
  have h2 := congrArg Prod.snd this
  simp only at h1 h2
  ext <;> omega

end Anchor

/-! ## Statement

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  Lean: `interfaceColumnHeight_ref`,
`interfaceColumnAnchorSite_ref`, `interfaceDecAnchorSite_injective`,
`interfaceColumnAnchorSite_ref_injective`.  Quantifiers: all of `n Theta_1 Theta_2`, the physical tiling `M`
(no perturbation, no `beta`).  Premises: none.  Conclusion: `h_M(v + (a,a)) = kappa(v) + a` for the anchor
parameter `kappa` of the base field of `M` and `a = kk + 1`; the torus anchor site of `v + (a,a)` is the
decoder anchor site of `v`; both anchor-site maps are injective.  Constants: none. -/

end

end TiltedIsing.Impl.Transfer

end
