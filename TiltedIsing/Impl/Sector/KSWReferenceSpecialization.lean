-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.KSWTheorem1
public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceSymbol

/-! # Applying the KSW Theorem 1 to fixed reference symbols -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter Asymptotics Matrix
open scoped Topology

open TiltedIsing.Impl.RG

noncomputable section

private theorem reference_comp_chart (H : Hessian) :
    freeSectorReferenceSymbol H ∘ torusChart =
      fun x => freeSectorReferenceAngular H ((2 * Real.pi) • x) := by
  funext x
  unfold torusChart freeSectorReferenceAngular phase
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  congr 3 <;> push_cast <;> ring

private theorem reference_positiveNode {H : Hessian} (hH : H.PosDef) :
    positiveNode (freeSectorReferenceSymbol H) (1, 1) H := by
  refine ⟨by simp [unitTorus], ?_, ?_, hH.diag_pos, hH.diag_pos, hH.det_pos, ?_⟩
  · exact (freeSectorReferenceSymbol_eq_zero_iff hH (1, 1) (by simp) (by simp)).2 rfl
  · simpa only [star_trivial] using hH.isHermitian.apply 1 0
  · convert freeSectorReferenceAngular_isBigO H using 2
    rename_i x
    simp only [one_mul, phase, freeSectorReferenceAngular, quadratic, Pi.smul_apply,
      smul_eq_mul]
    congr 3 <;> push_cast <;> ring

private theorem nearestReferenceNode (E : PeriodMatrix) (χ : TorusPoint) :
    nearestNode E χ (fun _ : Fin 1 => (1, 1)) = nodeDistance χ := by
  classical
  have he : nodeRatio E χ (1, 1) = χ := by
    obtain ⟨z, w⟩ := χ
    simp [nodeRatio, periods]
  simp [nearestNode, he, Finset.inf'_const]

/-- Statement — KSW Theorem 1, pp. 975–976, (7)–(9). The one-node
reference symbol and its Hessian are fixed before the shape bound and
the constants. A positive Euclidean distance from its identity-node
character is the only restriction on the twist beyond torus membership. -/
theorem referenceLogProduct_of_Theorem1Statement (hksw : Theorem1Statement)
    (H : Hessian) (hH : H.PosDef) (C : ℝ) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) →
        ∀ χ : TorusPoint, unitTorus χ → 0 < nodeDistance χ →
          |Real.log (∏ p ∈ characterGrid E χ, freeSectorReferenceSymbol H p) -
            (2 * (E.det : ℝ) * bulk (freeSectorReferenceSymbol H) +
              2 * Real.log (xi χ (shape (transformed E H))))| ≤
            A / (Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * nodeDistance χ) := by
  let P := freeSectorReferenceSymbol H
  have ha : AnalyticOnNhd ℝ (P ∘ torusChart) Set.univ := by
    rw [show P = freeSectorReferenceSymbol H from rfl, reference_comp_chart]
    intro x _
    have hh := freeSectorReferenceAngular_analytic H ((2 * Real.pi) • x) (Set.mem_univ _)
    have hlin : AnalyticAt ℝ (fun x : I2 → ℝ => (2 * Real.pi) • x) x :=
      (analyticAt_id (𝕜 := ℝ) (z := x)).const_smul (c := 2 * Real.pi)
    exact hh.comp hlin
  have hp (p : TorusPoint) (ht : unitTorus p) :
      0 ≤ P p ∧ (P p = 0 ↔ p ∈ Set.range (fun _ : Fin 1 => (1, 1))) := by
    refine ⟨freeSectorReferenceSymbol_nonneg hH p, ?_⟩
    simpa only [Set.range_const, Set.mem_singleton_iff] using
      freeSectorReferenceSymbol_eq_zero_iff hH p ht.1 ht.2
  obtain ⟨A, D, hA, hD, h⟩ :=
    hksw P 0 (fun _ => (1, 1)) (fun _ => H) ha
      (by
        intro i j _
        exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))
      hp (fun _ => reference_positiveNode hH) C
  refine ⟨A, D, hA, hD, fun E hE hED χ hχ hr => ?_⟩
  have hn : 0 < nearestNode E χ (fun _ : Fin 1 => (1, 1)) := by
    rwa [nearestReferenceNode]
  simpa [P, Fin.sum_univ_one, nearestReferenceNode, nodeRatio, periods] using
    h E hE hED χ hχ hn

/-- A finite set of fixed reference symbols shares the error constant and the
determinant threshold in the specialized estimate. Positive definiteness is
required for every member of the finite set. -/
theorem finiteReferenceLogProducts_of_Theorem1Statement (hksw : Theorem1Statement)
    (F : Finset Hessian) (hF : ∀ H ∈ F, H.PosDef) (C : ℝ) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ H ∈ F, ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) →
        ∀ χ : TorusPoint, unitTorus χ → 0 < nodeDistance χ →
          |Real.log (∏ p ∈ characterGrid E χ, freeSectorReferenceSymbol H p) -
            (2 * (E.det : ℝ) * bulk (freeSectorReferenceSymbol H) +
              2 * Real.log (xi χ (shape (transformed E H))))| ≤
            A / (Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * nodeDistance χ) := by
  classical
  have hs (H : ↥F) := referenceLogProduct_of_Theorem1Statement hksw H (hF H H.2) C
  choose A D hA hD hest using hs
  let A' := 1 + ∑ H : ↥F, A H
  let D' := 1 + ∑ H : ↥F, D H
  have sumA : 0 ≤ ∑ H : ↥F, A H := Finset.sum_nonneg fun H _ => (hA H).le
  have sumD : 0 ≤ ∑ H : ↥F, D H := Finset.sum_nonneg fun H _ => (hD H).le
  have hA' : 0 < A' := by change 0 < 1 + ∑ H : ↥F, A H; linarith only [sumA]
  have hD' : 0 < D' := by change 0 < 1 + ∑ H : ↥F, D H; linarith only [sumD]
  refine ⟨A', D', hA', hD', ?_⟩
  intro H hH E hE hED χ hχ hr
  let M : ↥F := ⟨H, hH⟩
  have hAM : A M ≤ A' :=
    (Finset.single_le_sum (fun J _ => (hA J).le) (Finset.mem_univ M)).trans (by change (∑ H : ↥F, A H) ≤ _; exact le_add_of_nonneg_left zero_le_one)
  have hDM : D M ≤ D' :=
    (Finset.single_le_sum (fun J _ => (hD J).le) (Finset.mem_univ M)).trans (by change (∑ H : ↥F, D H) ≤ _; exact le_add_of_nonneg_left zero_le_one)
  exact (hest M E hE (hDM.trans hED) χ hχ hr).trans (div_le_div_of_nonneg_right hAM (by positivity))

end

end TiltedIsing.KSWDraft

end
