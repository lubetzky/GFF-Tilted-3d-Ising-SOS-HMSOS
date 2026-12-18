-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedRawTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairRawTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairTopSupport
import Mathlib.Tactic

/-! # Tested chart coefficient of a contour with two fast blocks -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

/-- The low form of the two raw chart contractions is the jointly
summable tested row at any two positive fast valences. The final test
contributes one external factorial in addition to the two directed
ordering factors for the fast blocks. -/
theorem printedPreparedContour_nestedFast_lowForm_jointTsum (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) {p₀ p₁ d : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hVal : p₀ + p₀ + (p₁ + p₁ + 2 * (d + 1)) = 2 * (e.degree + 1))
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let M := p₁ + p₁ + N
    let O := printedPreparedTopOutput D a
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let φ := preparedParentCellProbe D q
    let c₀ := pairNormalization p₀ / (p₀.factorial : ℂ)^2
    let c₁ := pairNormalization p₁ / (p₁.factorial : ℂ)^2
    (∑ j : PrintedPreparedUnaryValences (p₀ + p₀ + M - 2) M,
      ∑ i : PrintedPreparedUnaryValences (M - 2) N,
        (JetKernel.oneStepCanonicalSelf g₁ i.val (O.term (.inr (.inl (j.val, e))))).lowForm (2 * d) φ) =
      printedPreparedFibreFactor N * (c₁ * c₀) *
        ∑' p : (Fin N → JetLeg × Position) ×
          ((Fin (p₀ + p₀) → JetLeg × Position) × (Fin (p₁ + p₁) → JetLeg × Position)),
          (printedPreparedUnaryDirectedRow (m := p₀) g₀ (printedPreparedBareTerm a e)
              (Fin.append p.2.2 p.1) p.2.1 *
            (if PrintedPreparedBareOrdered (m := p₁) (Fin.append p.2.2 p.1)
              then (jetKernelOneStepCovariance g₁.value p.2.2).det else 0)) *
          ∏ i, φ.jetValue i (p.1 i).1 (p.1 i).2 := by
  classical
  intro N M O g₀ s g₁ φ c₀ c₁
  let J := PrintedPreparedUnaryValences (p₀ + p₀ + M - 2) M
  let I := PrintedPreparedUnaryValences (M - 2) N
  let X := Fin N → JetLeg × Position
  let Y := (Fin (p₀ + p₀) → JetLeg × Position) × (Fin (p₁ + p₁) → JetLeg × Position)
  let B := printedPreparedBareTerm a e
  let K (j : J) : JetKernel chartCellFermi := JetKernel.oneStepCanonicalSelf g₀ j.val B
  let V (j : J) (i : I) : JetKernel chartCellFermi := JetKernel.oneStepCanonicalSelf g₁ i.val (K j)
  let A (v : X) := ∏ i, φ.jetValue i (v i).1 (v i).2
  let F (v : X) (u : Y) :=
    printedPreparedUnaryDirectedRow (m := p₀) g₀ B (Fin.append u.2 v) u.1 *
      (if PrintedPreparedBareOrdered (m := p₁) (Fin.append u.2 v)
        then (jetKernelOneStepCovariance g₁.value u.2).det else 0)
  let T (p : X × Y) := F p.1 p.2 * A p.1
  have hN : 2 ≤ N := by dsimp only [N]; omega
  have hEven : Even N := ⟨d + 1, by dsimp only [N]; omega⟩
  have hM : 2 ≤ M := by dsimp only [M]; omega
  have hφ : φ.SummableFirst := preparedParentCellProbe_summableFirst D (by decide) q
  have hB : ∀ (j : Fin (p₀ + p₀ + M)) (x : Position),
      {u : Fin (p₀ + p₀ + M) → JetLeg × Position |
        (u j).2 = x ∧ B.value _ (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite :=
    printedPreparedBareTerm_finite_fixedSlot_at a e (p₀ + p₀ + M) hVal
  have hV (j : J) (i : I) : {u : X |
      (u 0).2 = 0 ∧ (V j i).value N (fun k => (u k).1) (fun k => (u k).2) ≠ 0}.Finite :=
    printedPreparedUnaryValences_finite_fixedSlot hp₁ hN g₁ i (K j)
      (printedPreparedUnaryValences_finite_fixedSlot hp₀ hM g₀ j B hB) 0 0
  change (∑ j : J, ∑ i : I, (V j i).lowForm (2 * d) φ) =
    printedPreparedFibreFactor N * (c₁ * c₀) * ∑' p, T p
  have hs : Summable T := printedPreparedContour_nestedFast_jointTest_summable D a w z hz e hVal q
  refine (sum_lowForms_eq_joint_of_pinned φ hφ V hV).trans ?_
  rw [mul_assoc (printedPreparedFibreFactor N)]
  apply congrArg (printedPreparedFibreFactor N * ·)
  have hRow (v : X) :
      (∑ j : J, ∑ i : I, (V j i).value N (fun l => (v l).1) (fun l => (v l).2)) =
        (c₁ * c₀) * ∑' u, F v u :=
    printedPreparedContour_nestedFast_value_joint hp₀ hp₁ hN hEven g₀ g₁ a e hVal v
  have hOnly (v : X) :
      (∑ j : J, ∑ i : I, (V j i).value N (fun l => (v l).1) (fun l => (v l).2)) * A v =
        (c₁ * c₀) * ∑' u : Y, T (v, u) := by
    rw [hRow, mul_assoc, ← tsum_mul_right]
  change (∑' v : X, (∑ j : J, ∑ i : I, (V j i).value N
    (fun l => (v l).1) (fun l => (v l).2)) * A v) = _
  rw [tsum_congr hOnly, tsum_mul_left]
  exact congrArg ((c₁ * c₀) * ·) (hs.tsum_prod' hs.prod_factor).symm

end TiltedIsing.Impl.Reference.GMT17Printed
