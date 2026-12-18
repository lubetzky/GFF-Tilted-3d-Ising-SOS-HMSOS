-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedOrder
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrbit
import Mathlib.Tactic

/-! # The nested directed determinant formula on the printed contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem contourUnaryWeight_translate {m d : ℕ}
    (L : Position → Position → ℂ) (hL : ∀ t x y, L (x + t) (y + t) = L x y)
    (x : Fin (2 * (m + 1)) → Position) (t : Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m)) :
    printedPreparedContourUnaryWeight L (fun i => x i + t) R =
      printedPreparedContourUnaryWeight L x R := by
  unfold printedPreparedContourUnaryWeight
  simp only [hL]

/-- The printed mixed contour at any fixed intermediate degree with two
nonempty fast complements has the nested directed determinant series.
Each fast block uses its own ordering factor. The retained-order
factorial and the single field divisor act at the intermediate degree.
The final packet sees the original sites surviving both complements. -/
theorem preparedInheritedContour_nestedFast_hasSum_directed (D : InfraredShellData)
    (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) {m d p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (h₀ : p + p + 2 * (m + 1) = 2 * (e.degree + 1))
    (h₁ : q + q + 2 * (d + 1) = 2 * (m + 1))
    (Q : Probe 2 (2 * (d + 1))) :
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let M := contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))
    HasSum (fun t : Position =>
      (rescaleEven z m * e.activity a * printedPreparedFibreFactor (2 * (m + 1))) *
        printedPreparedContourOrderedFastSum h₀ (fun x y => planeTopPhysicalLine (x - y))
          (fun i => e.sites i + t) (fun y =>
            printedPreparedContourOrderedFastSum h₁ (printedPreparedContourLine 1 z) y
              (printedPreparedMixedPacket Q)))
      (∑ γ : Fin (2 * (d + 1)) → Fin 4,
        torusPairing (preparedParentChargeProbe Q γ) (M.symbol d γ)) := by
  intro P M
  let L₀ (x y : Position) := planeTopPhysicalLine (x - y)
  let L₁ := printedPreparedContourLine 1 z
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let h := preparedParentCellFiniteHistory s
  have hskew₀ (x y : Position) : L₀ x y = -L₀ y x := by
    unfold L₀
    rw [← neg_sub, planeTopPhysicalLine_neg]
  have hsame₀ (x y : Position) (he : chartSiteParity x = chartSiteParity y) : L₀ x y = 0 :=
    topLine_zero_of_equal_parity x y he
  have hskew₁ : ∀ x y, L₁ x y = -L₁ y x := contourLine_skew 1 z hz
  have hsame₁ : ∀ x y, chartSiteParity x = chartSiteParity y → L₁ x y = 0 :=
    contourLine_sameParity D h z rfl hz
  have htrans₀ (t x y : Position) : L₀ (x + t) (y + t) = L₀ x y := by
    simp only [L₀, add_sub_add_right_eq_sub]
  have htrans₁ : ∀ t x y, L₁ (x + t) (y + t) = L₁ x y := contourLine_translate 1 z
  refine (preparedInheritedContour_nestedFast_hasSum_ordered D a z hz e m d Q).congr_fun fun t => ?_
  let I := Fin (2 * (m + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
  let J := Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m)
  let X (R : I) (i : Fin (2 * (m + 1))) := e.sites (R i).2
  let G := printedPreparedMixedPacket Q
  let c := rescaleEven z m * e.activity a
  symm
  change (c * printedPreparedFibreFactor (2 * (m + 1))) *
    (∑ R : I, ∑ S : J, (printedPreparedBareUnaryFastWeight e m R *
      printedPreparedContourMixedInnerWeight z (X R) S) * G (fun i => X R (S i).2 + t)) =
    (c * printedPreparedFibreFactor (2 * (m + 1))) * printedPreparedContourOrderedFastSum h₀ L₀ (fun i => e.sites i + t)
      (fun y => printedPreparedContourOrderedFastSum h₁ L₁ y G)
  rw [printedPreparedContour_nestedFastSum_eq_selection L₀ L₁ hskew₀ hsame₀ hskew₁ hsame₁ hp hq]
  apply congrArg ((c * printedPreparedFibreFactor (2 * (m + 1))) * ·)
  simp only [X, contourUnaryWeight_translate L₀ htrans₀, contourUnaryWeight_translate L₁ htrans₁] <;> rfl

/-- The printed action at the fixed intermediate degree as one signed
sum on the original word, ready to compare with the chart row. -/
theorem preparedInheritedContour_nestedFast_hasSum_oneOrder (D : InfraredShellData)
    (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) {m d p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (h₀ : p + p + 2 * (m + 1) = 2 * (e.degree + 1))
    (h₁ : q + q + 2 * (d + 1) = 2 * (m + 1))
    (Q : Probe 2 (2 * (d + 1))) :
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let M := contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))
    let c := (pairNormalization p / (p.factorial : ℂ)^2) *
      (pairNormalization q / (q.factorial : ℂ)^2)
    HasSum (fun t : Position =>
      (rescaleEven z m * e.activity a * c) *
        ∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), (Equiv.Perm.sign σ : ℂ) *
          printedPreparedContourTwoFastBlocks h₀ h₁ (fun x y => planeTopPhysicalLine (x - y))
            (printedPreparedContourLine 1 z) (fun i => e.sites (σ i) + t)
            (printedPreparedMixedPacket Q))
      (∑ γ : Fin (2 * (d + 1)) → Fin 4,
        torusPairing (preparedParentChargeProbe Q γ) (M.symbol d γ)) := by
  intro P M c
  refine (preparedInheritedContour_nestedFast_hasSum_directed D a w z hz e hp hq h₀ h₁ Q).congr_fun ?_
  intro t
  symm
  have he := printedPreparedContour_nestedFastSum_eq_single_order h₀ h₁
    (fun x y => planeTopPhysicalLine (x - y)) (printedPreparedContourLine 1 z)
    (fun i => e.sites i + t) (printedPreparedMixedPacket Q)
  simpa only [c, mul_assoc, Function.comp_def] using congrArg ((rescaleEven z m * e.activity a) * ·) he

end TiltedIsing.Impl.Reference.GMT17Printed
