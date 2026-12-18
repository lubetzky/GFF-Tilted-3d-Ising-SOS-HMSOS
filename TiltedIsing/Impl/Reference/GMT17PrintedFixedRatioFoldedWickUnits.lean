-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedPhaseRouting
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickJacobian
import Mathlib.Tactic

/-! # Field units and loop determinants on the original matching -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG

/-- Convert a white occurrence by the inverse line factor and inverse
loop Jacobian. Black occurrences carry weight one in this convention. -/
@[expose] noncomputable def foldedTaylorWickLegFactor
    (J : ℂ) (line : Fin 2 → (ℝ × ℝ) → ℂ) (α : Fin 4) (p : ℝ × ℝ) : ℂ :=
  if α.val % 2 = 1 then (J * line (infraredLabelFlavor α) p)⁻¹ else 1

/-- The Jacobian of each independent loop, the original line weights
and the converted child factors leave one common Jacobian and the
retained field factors. The formula holds with unequal chirality
factors and with a momentum-dependent white-site phase in the line
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorWickLegFactor_prod
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (t : Fin q → ℝ × ℝ)
    (J : ℂ) (hJ : J ≠ 0) (line : Fin 2 → (ℝ × ℝ) → ℂ) (hline : ∀ e, line (w e) (t e) ≠ 0) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let L := {e : Fin q // e ∉ Set.range G.parentLine}
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    J ^ Fintype.card L * (∏ e, line (w e) (t e)) *
      (∏ v, J * ∏ i, foldedTaylorWickLegFactor J line (b ((A.words v).get i)) (ℓ ((A.words v).get i))) =
      J * ∏ i, foldedTaylorWickLegFactor J line (α i) (u i) := by
  classical
  intro G L b ℓ
  let F (i : Fin (q + q + n)) := foldedTaylorWickLegFactor J line (b i) (ℓ i)
  have hprod : (∏ v, ∏ i, F ((A.words v).get i)) = ∏ i, F i := by
    rw [← A.wordSlotsEquiv.prod_comp F, Fintype.prod_sigma]
    rfl
  have hb (v : Fin 2) (p : ℝ × ℝ) : foldedTaylorWickLegFactor J line (jetBlackLabel v) p = 1 := by
    fin_cases v <;> rfl
  have hw (v : Fin 2) (p : ℝ × ℝ) : foldedTaylorWickLegFactor J line (jetWhiteLabel v) p =
      (J * line v p)⁻¹ := by
    fin_cases v <;> rfl
  have hpair (e : Fin q) : line (w e) (t e) * (J * line (w e) (t e))⁻¹ = J⁻¹ := by
    field_simp [hline e]
  have hcount : Fintype.card L + r = q + 1 := by
    have h := Fintype.card_congr G.treeLoopEquiv
    rw [Fintype.card_sum, Fintype.card_fin] at h
    have hv : Fintype.card {v : Fin r // v ≠ G.root} = r - 1 := by
      rw [Fintype.card_subtype_compl (· = G.root), Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hv] at h
    have hr : 0 < r := Fin.pos G.root
    change r - 1 + Fintype.card L = q at h
    omega
  change _ * (∏ v, J * ∏ i, F ((A.words v).get i)) = _
  rw [Finset.prod_mul_distrib, hprod]
  simp only [F, b, ℓ, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply, hb, hw, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  let R := ∏ i, foldedTaylorWickLegFactor J line (α i) (u i)
  let X := ∏ e, line (w e) (t e)
  let Y := ∏ e, (J * line (w e) (t e))⁻¹
  change J ^ Fintype.card L * X * (J ^ r * (Y * R)) = J * R
  have hLines : X * Y = J⁻¹ ^ q := by
    rw [← Finset.prod_mul_distrib]
    simp only [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ = (J ^ (Fintype.card L + r) * (X * Y)) * R := by rw [pow_add]; ring
    _ = J * R := by
      rw [hcount, hLines, inv_pow, pow_succ', mul_assoc J (J ^ q),
        mul_inv_cancel₀ (pow_ne_zero q hJ), mul_one]

end TiltedIsing.Impl.Reference.GMT17Printed
