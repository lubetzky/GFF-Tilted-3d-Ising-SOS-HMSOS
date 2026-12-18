-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePrincipalTerm
import Mathlib.Tactic

/-! # The planar BBF summand vanishes at a colour mismatch (item (e3)(iv), planar side)

In the matching of the torus BBF summands of a projected canonical tuple with the planar
BBF summands of its lifts (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), one sums over the bijections `σ` of the
external slots with the output legs. When some external slot `j` has the colour of the
leg `σ j` it is attached to, the torus term vanishes
(`torusFirstStep_externalImages_prod_eq_zero_of_colour`: the external line of a slot
connects only to outputs of the opposite colour). Here the planar summand of the lifted
patches is shown to vanish in the same case, so that both sides of the comparison drop the
colour-mismatched bijections.

The proof reads the vanishing off step (e2): by
`torusFirstStep_projectedSummand_planarLift_legs`, `factor · (fast · ext · planar)` is
the leg sign times the unit phases times the planar summand; the left-hand side has the
vanishing torus external factor `ext`, the leg sign squares to one
(`monomialCoord_image_sq`, with injective torus labels chosen for the purpose), and the
phases have modulus one.

* `torusFirstTreesPlanarOutputSign_norm`: the planar output sign has modulus one.
* `torusFirstStep_planarSummand_eq_zero_of_colour`: the generic form (any occurrence
  family, slot maps and output shifts satisfying the window-label identification of (e2)).
* `torusFirstStep_planarSummand_eq_zero_of_colour_row`: the form of
  `torusFirstStep_principalTerm_eq` (one BBF summand of a canonical tuple, one bijection
  `σ` of the external slots with the legs of a row, one output lift).

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The planar output sign has modulus one. -/
theorem torusFirstTreesPlanarOutputSign_norm {d : ℕ} (k : Fin (2 * d)) :
    ‖torusFirstTreesPlanarOutputSign k‖ = 1 := by
  unfold torusFirstTreesPlanarOutputSign
  split_ifs <;> simp

/-- An algebraic step: if `A · (F · 0 · P) = s₁ s₂ (G Y)` with `s₁² = s₂² = 1` and
`‖G‖ = 1`, then `Y = 0`. -/
theorem torusFirstStep_eq_zero_of_mul_zero_eq {A F E P s₁ s₂ G Y : ℂ}
    (H : A * (F * E * P) = s₁ * s₂ * (G * Y)) (hE : E = 0) (h₁ : s₁ ^ 2 = 1)
    (h₂ : s₂ ^ 2 = 1) (hG : ‖G‖ = 1) : Y = 0 := by
  subst hE
  have h0 : s₁ * s₂ * (G * Y) = 0 := by rw [← H]; ring
  have hs₁ : s₁ ≠ 0 := by rintro rfl; norm_num at h₁
  have hs₂ : s₂ ≠ 0 := by rintro rfl; norm_num at h₂
  have hG0 : G ≠ 0 := by rintro rfl; simp at hG
  simpa [hs₁, hs₂, hG0] using h0

/-- **The planar summand vanishes at a colour mismatch (generic form).** In the setting
of `torusFirstStep_projectedSummand_planarLift_legs` (input lifts `Z`, output shifts `δ`,
output representatives `o`, injective window labels `genW` with the window-label
identification `hk`), if some external slot `j₀` has the colour flag of its output
representative, the planar BBF summand of the lifted patches at the labels `genW ∘ σ`
is zero. -/
theorem torusFirstStep_planarSummand_eq_zero_of_colour {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {q t : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length)
    (σ : Equiv.Perm (Fin t)) (o : Fin t → HexVertex)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (genW : Fin t → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (δ : Fin t → rgPeriodLattice T.basis)
    (hk : ∀ j, firstTreeWindowOutput sites dW (genW (σ j)) =
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2))
    (j₀ : Fin t) (hmis : (slot j₀).2 = (o j₀).2) :
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let Sz v := (Sc v).translate (Z v).val
    let CW : Matrix (Fin q) (Fin q) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance Sz D.cutoff (rowIx i) (colIx j)
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j)) (Finset.univ.image genW)
      S h (fun j => genW (σ j)) = 0 := by
  intro Sc Sz CW eW
  let genT : Fin t → Fin (2 * t) := Fin.castLE (by omega)
  have hgenT : Function.Injective genT := Fin.castLE_injective _
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let γ : Fin S.toList.length → torusFirstStepModePeriodLattice T := fun l =>
    torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)
  let β : Fin t → torusFirstStepModePeriodLattice T := fun j =>
    torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)
  have H := torusFirstStep_projectedSummand_planarLift_legs F T hT L M D hprofile y hy0 hy1 hy2
    (d := t) p hi hsmall a rowIx colIx slot S h genT σ o sites dW genW hgenW Z δ hk γ β
    (fun _ => rfl) (fun _ => rfl)
  have hext := torusFirstStep_externalImages_prod_eq_zero_of_colour T L M D y
    (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) p hi 0 slot o β j₀ hmis
  have h₁ := monomialCoord_image_sq genT hgenT
  have h₂ := monomialCoord_image_sq genW hgenW
  refine torusFirstStep_eq_zero_of_mul_zero_eq H hext h₁ h₂ ?_
  simp only [norm_mul, norm_prod, norm_inv, torusFirstStepOrientationCharacter_norm,
    torusFirstStepProjectedColumnPhase_norm, torusFirstStepProjectedExternalPhase_norm,
    torusFirstTreesPlanarOutputSign_norm, inv_one, Finset.prod_const_one, mul_one]

/-- **The planar summand vanishes at a colour mismatch (row form).** In the setting of
`torusFirstStep_principalTerm_eq` (one BBF summand of a canonical tuple, a bijection `σ`
of its external slots with the legs of the row `q`, an output lift `x`, window labels
`genW` of the lifted colour-reversed outputs), if some external slot has the colour of
the leg it is attached to, the planar BBF summand of the lifted patches at the labels
`genW ∘ σ` is zero. -/
theorem torusFirstStep_planarSummand_eq_zero_of_colour_row
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {qn t : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (qn + qn + t))
    (rowIx colIx : Fin qn → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory qn S.toList.length)
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (x : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, x)) i,
          !q.1 i))
    (σ : Fin t ≃ Fin (m + 2)) (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (hmis : ∃ j, (slot j).2 = q.1 (σ j)) :
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let Sz v := (Sc v).translate (Z v).val
    let CW : Matrix (Fin qn) (Fin qn) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance Sz D.cutoff (rowIx i) (colIx j)
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
      (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j)) = 0 := by
  intro Sc Sz CW eW
  obtain ⟨j₀, hj₀⟩ := hmis
  let δ (j : Fin t) := Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j)
  let o (j : Fin t) := torusFirstStepLegRep T m q (σ j)
  have hk' : ∀ j, firstTreeWindowOutput sites dW ((genW ∘ σ) ((Equiv.refl _) j)) =
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2) := by
    intro j
    simp only [Function.comp_apply, Equiv.refl_apply, torusFirstStepImageOutputOccurrence, o, δ]
    rw [torusFirstStepLegRep_add_shift, hk (σ j)]
    rfl
  have H := torusFirstStep_planarSummand_eq_zero_of_colour F T hT L M D hprofile y hy0 hy1 hy2
    p hi hsmall a rowIx colIx slot S h (Equiv.refl _) o sites dW (genW ∘ σ)
    (hgenW.comp σ.injective) Z δ hk' j₀ hj₀
  exact H

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstTreesPlanarOutputSign_norm` — `‖torusFirstTreesPlanarOutputSign k‖ = 1`.
  No premises.
* `torusFirstStep_eq_zero_of_mul_zero_eq` — algebra over `ℂ`:
  `A(F·0·P) = s₁s₂(GY)`, `s₁² = s₂² = 1`, `‖G‖ = 1` ⇒ `Y = 0`.
* `torusFirstStep_planarSummand_eq_zero_of_colour` — item (e3)(iv), planar side, generic
  form. Lean: in the setting of `torusFirstStep_projectedSummand_planarLift_legs`
  (premises `hprofile`, unit twists `y`, `hi`, `hsmall` below `n/(18C)`, injective window
  labels `genW`, the window-label identification `hk` of the shifted outputs), and a slot
  `j₀` with `(slot j₀).2 = (o j₀).2`:
  `torusFirstStepBBFCoordinateSummand a CW (eW ∘ slot) (image genW) S h (genW ∘ σ) = 0`,
  where `CW`, `eW` are the planar covariance and external convolution vectors of the
  patches translated by the input lifts `Z`. Proof: (e2) with the torus labels
  `Fin.castLE` (injective, so the leg sign squares to one), the torus external factor
  vanishes (`torusFirstStep_externalImages_prod_eq_zero_of_colour`), all phases have
  modulus one. No constants.
* `torusFirstStep_planarSummand_eq_zero_of_colour_row` — the same in the form of
  `torusFirstStep_principalTerm_eq`: output representatives `torusFirstStepLegRep ∘ σ`,
  shifts `(0, x) ∘ σ`, window labels `genW` of the lifted colour-reversed outputs (`hk`),
  and a slot `j` with `(slot j).2 = q.1 (σ j)` (the slot has the colour of its leg).
  Conclusion: the planar summand on `image (genW ∘ σ)` at the labels `genW ∘ σ` is zero.
-/
