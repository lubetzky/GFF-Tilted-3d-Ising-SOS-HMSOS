-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOccurrenceCentering
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Centering a marked bilinear in a complete Wick datum -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators InnerProductSpace

private theorem occurrenceInBlock_eq_none {q N : ℕ} (e : Fin q ↪ Fin N)
    (i : Fin N) (h : ∀ j, e j ≠ i) : sourceRGOccurrenceInBlock e i = none := by
  unfold sourceRGOccurrenceInBlock
  exact dite_eq_right (fun ⟨j, hj⟩ => h j hj)

/-- The contracted black block in the complete Wick ordering. -/
abbrev sourceBlackBlock (q n : ℕ) : Fin q ↪ Fin (q + q + n) :=
  (Fin.castAddEmb q).trans (Fin.castAddEmb n)

/-- The contracted white block in the complete Wick ordering. -/
abbrev sourceWhiteBlock (q n : ℕ) : Fin q ↪ Fin (q + q + n) :=
  (Fin.natAddEmb q).trans (Fin.castAddEmb n)

/-- The retained block in the complete Wick ordering. -/
abbrev sourceRetainedBlock (q n : ℕ) : Fin n ↪ Fin (q + q + n) :=
  Fin.natAddEmb (q + q)

/-- The Fourier phase angle of the displacement of the retained legs of the
marked bilinear. The black and white marked legs have opposite signs
(Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGMarkedRetainedAngle {q n : ℕ}
    (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i j : Fin (q + q + n))
    (x : ℤ × ℤ) (k : Fin n → ℂ) : ℝ :=
  (sourceRGOccurrenceInBlock (sourceRetainedBlock q n) i).elim 0
      (fun l => inner ℝ (k l) (jetShellSite (y i).2 - jetShellSite x)) -
    (sourceRGOccurrenceInBlock (sourceRetainedBlock q n) j).elim 0
      (fun l => inner ℝ (k l) (jetShellSite (y j).2 - jetShellSite x))

/-- The relative retained phase pays one external momentum times the
displacement of each retained marked leg. A contracted leg contributes zero
to this bound (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem norm_sourceRGMarkedRetainedPhase_sub_one_le {q n : ℕ}
    (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i j : Fin (q + q + n))
    (x : ℤ × ℤ) (k : Fin n → ℂ) :
    ‖Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle y i j x k : ℂ)) - 1‖ ≤
      (sourceRGOccurrenceInBlock (sourceRetainedBlock q n) i).elim 0
          (fun l => ‖k l‖ * ‖jetShellSite (y i).2 - jetShellSite x‖) +
        (sourceRGOccurrenceInBlock (sourceRetainedBlock q n) j).elim 0
          (fun l => ‖k l‖ * ‖jetShellSite (y j).2 - jetShellSite x‖) := by
  unfold sourceRGMarkedRetainedAngle
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_sub_le _ _).trans ?_)
  apply add_le_add
  · cases sourceRGOccurrenceInBlock (sourceRetainedBlock q n) i with
    | none => simp
    | some l => exact norm_inner_le_norm _ _
  · cases sourceRGOccurrenceInBlock (sourceRetainedBlock q n) j with
    | none => simp
    | some l => exact norm_inner_le_norm _ _

/-- The centered budget estimates the cumulants of the actual complete
occurrence arrays. The centered cumulant uses the covariance of the updated
internal word, and the original signed weights and occurrence family remain
in both terms (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_renormalizedVertexCumulant_centered_completeWord_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ t c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ t c₁ cΓ) (hG : G.HasDisplacementBound R)
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ u, Even (a.words u).length)
    (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i j : Fin (q + q + n))
    (hi : ∀ l, sourceWhiteBlock q n l ≠ i) (hj : ∀ l, sourceBlackBlock q n l ≠ j)
    (x : ℤ × ℤ) (k : Fin n → ℂ) (hR : 0 ≤ R) :
    let y₁ := Function.update y i ((y i).1, x)
    let y₂ := Function.update y₁ j ((y₁ j).1, x)
    let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle y i j x k : ℂ))
    let C (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepCovariance g.value (fun l => z (Fin.castAdd n l))
    ‖phase * renormalizedVertexCumulant a (C y) - renormalizedVertexCumulant a (C y₂)‖ ≤
      renormalizedExternalExtractionCost n *
        ∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
          ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
            sourceShellHistoryCenteredBudget G (y ∘ sourceBlackBlock q n)
              (y ∘ sourceWhiteBlock q n) h (sourceRGOccurrenceInBlock (sourceBlackBlock q n) i)
              (sourceRGOccurrenceInBlock (sourceWhiteBlock q n) j) x phase R := by
  intro y₁ y₂ phase C
  have hb := sourceRGCenterPair_comp_block (sourceBlackBlock q n) y i j x
  have hw := sourceRGCenterPair_comp_block (sourceWhiteBlock q n) y i j x
  dsimp only at hb hw
  rw [occurrenceInBlock_eq_none _ _ hj] at hb
  rw [occurrenceInBlock_eq_none _ _ hi] at hw
  change y₂ ∘ sourceBlackBlock q n = _ at hb
  change y₂ ∘ sourceWhiteBlock q n = _ at hw
  have hC (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      C z = fun a b => g.value ((z ∘ sourceBlackBlock q n) a)
        ((z ∘ sourceWhiteBlock q n) b) := rfl
  rw [hC y, hC y₂, hb, hw]
  exact norm_renormalizedVertexCumulant_centered_bilinear_le G hG a heven
    (y ∘ sourceBlackBlock q n) (y ∘ sourceWhiteBlock q n)
    (sourceRGOccurrenceInBlock (sourceBlackBlock q n) i)
    (sourceRGOccurrenceInBlock (sourceWhiteBlock q n) j) x phase hR

end TiltedIsing.Impl.RG
