-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformScaledLift
import all TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContactSigns
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- A coherent lift agrees with the plane reanchoring below a Steiner
length threshold independent of the number of retained positions.
The additive allowance is the tolerance in the choice of lift. -/
theorem wardCoherentLift_eq_reanchor_of_steinerLength
    {I : Type*} [Fintype I] (pin : I) (T ε : ℝ) [Fact (0 < T)]
    (hε : 0 ≤ ε) (x u : I → ℝ × ℝ) :
    let ℓ := referenceUV_steinerLength (Finset.univ.image x)
    2*(ℓ+ε)^2 < T →
    u pin = 0 →
    (∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i) →
    referenceUV_steinerLength (Finset.univ.image u) ≤
      referenceUV_steinerLength (Finset.univ.image (referenceUV_relativeTorusPositions T pin x)) + ε →
    u = referenceUV_reanchor pin x ∧
      ∀ i, referenceUV_liftImageIndex T (x i - x pin) (u i) = 0 := by
  classical
  intro ℓ hSmall hPin hQuot hLift
  let q (z : ℝ × ℝ) := referenceUV_toSquareTorus T (z - x pin)
  let X := Finset.univ.image x
  have hq (z w : ℝ × ℝ) : dist (q z) (q w) ≤ dist z w := by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [q]
    rw [← referencePlanar_toSquareTorus_sub, sub_sub_sub_cancel_right]
    exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
  have hImage : Finset.univ.image (referenceUV_relativeTorusPositions T pin x) = X.image q := by
    simp only [X, Finset.image_image, Function.comp_def, q]
    rfl
  have hQuotLength : referenceUV_steinerLength (X.image q) ≤ ℓ := by
    letI : Nonempty {z // z ∈ X} := ⟨⟨x pin, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    obtain ⟨H, _, hH⟩ := (SimpleGraph.connected_top (V := {z // z ∈ X})).exists_isTree_le
    have hNe : (referenceUV_steinerCosts X).Nonempty := ⟨_, X, le_rfl, H, hH, rfl⟩
    change _ ≤ referenceUV_steinerLength X
    unfold referenceUV_steinerLength
    apply le_csInf hNe
    rintro _ ⟨Y, hXY, V, hV, rfl⟩
    obtain ⟨U, hU, hCost⟩ := steinerTreeCost_image_le q hq Y hV
    exact (csInf_le (steinerCosts_bddBelow _) ⟨Y.image q, Finset.image_subset_image hXY, U, hU, rfl⟩).trans hCost
  have hLengthU : referenceUV_steinerLength (Finset.univ.image u) ≤ ℓ+ε :=
    hLift.trans (by rw [hImage]; exact add_le_add_left hQuotLength _)
  have hZero (i : I) : referenceUV_liftImageIndex T (x i - x pin) (u i) = 0 := by
    let k := referenceUV_liftImageIndex T (x i - x pin) (u i)
    by_contra hk
    have he : u i = x i - x pin + referenceUV_imageDisplacement T k :=
      referenceUV_add_image_of_quotient_eq T _ _ (hQuot i)
    have hU := referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem u (Finset.mem_univ i))
      (Finset.mem_image_of_mem u (Finset.mem_univ pin))
    have hXi := referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem x (Finset.mem_univ i))
      (Finset.mem_image_of_mem x (Finset.mem_univ pin))
    rw [hPin, dist_zero_right] at hU
    rw [dist_eq_norm] at hXi
    have hUb : ‖u i‖ ≤ (ℓ+ε)^2 := (Real.sq_sqrt (norm_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hU.trans hLengthU) 2)
    have hXb : ‖x i - x pin‖ ≤ (ℓ+ε)^2 := (Real.sq_sqrt (norm_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hXi.trans (le_add_of_nonneg_right hε)) 2)
    have hk' : referenceUV_imageDisplacement T k = u i - (x i - x pin) := by rw [he]; abel
    apply (not_le_of_gt hSmall)
    calc
      T ≤ ‖referenceUV_imageDisplacement T k‖ := period_le_norm_nonzero_image T Fact.out k hk
      _ ≤ ‖u i‖ + ‖x i - x pin‖ := by rw [hk']; exact norm_sub_le _ _
      _ ≤ 2*(ℓ+ε)^2 := by linarith
  refine ⟨?_, ?_⟩
  · funext i
    have he := referenceUV_add_image_of_quotient_eq T _ _ (hQuot i)
    rwa [hZero i, show referenceUV_imageDisplacement T 0 = 0 by
      ext <;> simp [referenceUV_imageDisplacement], add_zero] at he
  · exact hZero

/-- The first Taylor lift can change a position or its sign only above
a scaled Steiner length threshold of order the square root of the period. -/
theorem wardScaledCoherentLift_steinerLength_le_of_change
    {f m : ℕ} (pin : Fin f ⊕ Fin m) (T R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)]
    (hR : 0 < R) (x u : (Fin f ⊕ Fin m) → ℝ × ℝ) (hPin : u pin = 0)
    (hQuot : ∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i)
    (hLength : referenceUV_steinerLength (Finset.univ.image (R • u)) ≤
      referenceUV_steinerLength (Finset.univ.image
        (referenceUV_relativeTorusPositions (R*T) pin (R • x))) + 1)
    (hChange : u ≠ referenceUV_reanchor pin x ∨
      referenceUV_liftSign (fun i => referenceUV_liftImageIndex T (x i - x pin) (u i)) ≠ 1) :
    Real.sqrt (R*T/2) - 1 ≤ referenceUV_steinerLength (Finset.univ.image (R • x)) := by
  by_contra! hSmall
  let ℓ := referenceUV_steinerLength (Finset.univ.image (R • x))
  change ℓ < Real.sqrt (R*T/2) - 1 at hSmall
  have hThreshold : 2*(ℓ+1)^2 < R*T := by
    have hlt : ℓ+1 < Real.sqrt (R*T/2) := by linarith only [hSmall]
    have hℓ : 0 ≤ ℓ := referenceUV_steinerLength_nonneg _
      ⟨(R • x) pin, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hScale : 0 < R*T := Fact.out
    have hs := pow_lt_pow_left₀ hlt (show 0 ≤ ℓ+1 by positivity) (by norm_num : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt (show 0 ≤ R*T/2 by positivity)] at hs
    linarith
  let n (i : Fin f ⊕ Fin m) := referenceUV_liftImageIndex T (x i - x pin) (u i)
  have hShift (i : Fin f ⊕ Fin m) : u i = x i - x pin + referenceUV_imageDisplacement T (n i) :=
    referenceUV_add_image_of_quotient_eq T _ _ (hQuot i)
  have hQuot' (i : Fin f ⊕ Fin m) : referenceUV_toSquareTorus (R*T) ((R • u) i) =
      referenceUV_relativeTorusPositions (R*T) pin (R • x) i := by
    have hImage : R • referenceUV_imageDisplacement T (n i) =
        referenceUV_imageDisplacement (R*T) (n i) := by
      apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_assoc]
    change referenceUV_toSquareTorus (R*T) (R • u i) =
      referenceUV_toSquareTorus (R*T) (R • x i - R • x pin)
    rw [hShift i, smul_add, hImage, referenceUV_toSquareTorus_add_image, smul_sub]
  obtain ⟨hPlane, _⟩ := wardCoherentLift_eq_reanchor_of_steinerLength pin (R*T) 1 (by norm_num)
    (R • x) (R • u) hThreshold (by simp [hPin]) hQuot' hLength
  have hEq : u = referenceUV_reanchor pin x := by
    funext i
    have hi : R • u i = R • (x i-x pin) := by
      simpa only [Pi.smul_apply, referenceUV_reanchor, smul_sub] using congrFun hPlane i
    simpa [referenceUV_reanchor, smul_smul, hR.ne'] using congrArg (fun z : ℝ × ℝ => R⁻¹ • z) hi
  rw [hEq] at hChange
  simpa [referenceUV_reanchor, referenceUV_liftImageIndex, referenceUV_liftSign,
    referenceDensityTorusImageSign] using hChange

end TiltedIsing.Impl.RG.Weak51.WardMerger
