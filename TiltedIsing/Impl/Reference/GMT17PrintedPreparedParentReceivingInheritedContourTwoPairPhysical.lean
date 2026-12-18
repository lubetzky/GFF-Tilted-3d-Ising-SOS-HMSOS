-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAnchorRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAnchorRows
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedFastLine
import Mathlib.Tactic

/-! # Two directed physical pairs on the original mixed contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- A physical pair in the order of the two chart covariance blocks. -/
@[expose] noncomputable def printedPreparedDirectedPhysicalPair
    (L : Position → Position → ℂ) (x : Fin 2 → Position) : ℂ :=
  if chartSiteParity (x 0) = 0 ∧ chartSiteParity (x 1) = 1 then L (x 0) (x 1) else 0

/-- Both fast charge sums can be evaluated on the original physical sites
of the two adjoining shells. The final low form has just the outgoing
packet factorial. -/
theorem printedPreparedContour_mixedTwoPair_lowForm_physical (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let M := 2 + (2 + N)
    let hn : M = 2 * (e.degree + 1) := by dsimp [M, N]; omega
    let O := printedPreparedTopOutput D a
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let F (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) (t : Position) :=
      let x (i : Fin M) := t + e.sites (σ (Fin.cast hn i))
      printedPreparedDirectedPhysicalPair (fun x y => planeTopPhysicalLine (x - y))
        (fun i => x (Fin.castAdd (2 + N) i)) *
      printedPreparedDirectedPhysicalPair (printedPreparedContourLine 1 z)
        (fun i => x (Fin.natAdd 2 (Fin.castAdd N i))) *
      printedPreparedMixedPacket q (fun i => x (Fin.natAdd 2 (Fin.natAdd 2 i)))
    (∀ σ, Summable (F σ)) ∧
      (∑ j : PrintedPreparedBareUnarySector e (d + 1), ∑ i : PrintedPreparedContourReceivingOnePair d,
        (JetKernel.oneStepCanonicalSelf g₁ i.val (O.term (.inr (.inl (j.val, e))))).lowForm (2 * d)
          (preparedParentCellProbe D q)) =
        printedPreparedFibreFactor N * (e.activity a * ∑' t, ∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t) := by
  classical
  intro N M hn O s g₁ F
  let c := e.activity a
  let g₀ : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let g : JetKernelOneStepPairingData chartCellFermi := g₁
  let h₁ := preparedParentCellFiniteHistory s
  let n := 2 * (e.degree + 1)
  let X (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin M) := t + e.sites (σ (Fin.cast hn i))
  let X₀ (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin 2) := X σ t (Fin.castAdd (2 + N) i)
  let X₁ (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin 2) := X σ t (Fin.natAdd 2 (Fin.castAdd N i))
  let XR (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin N) := X σ t (Fin.natAdd 2 (Fin.natAdd 2 i))
  let A (b₀ b₁ : Fin 2 → Fin 4) (σ : Equiv.Perm (Fin n)) (t : Position) :=
    printedPreparedMixedPairWeight D (fun _ : Fin 1 => (0, 0)) b₀ (X₀ σ t) *
      printedPreparedMixedPairWeight D h₁ b₁ (X₁ σ t) * printedPreparedMixedPacket q (XR σ t)
  have ha (b₀ b₁ : Fin 2 → Fin 4) :=
    printedPreparedMixedContourRow_tsum_anchor D a w z hz e d hd q b₀ b₁
  have hs (b₀ b₁ : Fin 2 → Fin 4) (σ : Equiv.Perm (Fin n)) : Summable (A b₀ b₁ σ) :=
    (ha b₀ b₁).1 σ
  have h₀ (x : Fin 2 → Position) :
      (∑ b : Fin 2 → Fin 4, printedPreparedMixedPairWeight D (fun _ : Fin 1 => (0, 0)) b x) =
        printedPreparedDirectedPhysicalPair (fun x y => planeTopPhysicalLine (x - y)) x :=
    (mixedContour_pairWeight_sum D (fun _ : Fin 1 => (0, 0)) x).trans
      (printedPreparedBare_topDirectedLine_eq D (x 0) (x 1))
  have hz' : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have h₁sum (x : Fin 2 → Position) :
      (∑ b : Fin 2 → Fin 4, printedPreparedMixedPairWeight D h₁ b x) =
        printedPreparedDirectedPhysicalPair (printedPreparedContourLine 1 z) x :=
    (mixedContour_pairWeight_sum D h₁ x).trans
      (printedPreparedBare_directedFastLine_eq D h₁ z rfl hz' (x 0) (x 1))
  have hPoint (σ : Equiv.Perm (Fin n)) (t : Position) :
      (∑ b₀ : Fin 2 → Fin 4, ∑ b₁ : Fin 2 → Fin 4, A b₀ b₁ σ t) = F σ t := by
    simp only [A, ← Finset.sum_mul, ← Finset.mul_sum, h₁sum, h₀]
    rfl
  have hF (σ : Equiv.Perm (Fin n)) : Summable (F σ) :=
    (summable_sum (s := Finset.univ) (fun b₀ _ =>
      summable_sum (s := Finset.univ) (fun b₁ _ => hs b₀ b₁ σ))).congr (hPoint σ)
  refine ⟨hF, ?_⟩
  have H := printedPreparedContour_mixedTwoPair_lowForm_packed D a w z hz e d hd q
  refine H.2.trans (congrArg (printedPreparedFibreFactor N * ·) ?_)
  rw [printedPreparedMixedContourRow_tsum_colors g₀ g D a e q H.1]
  have hA (b₀ b₁ : Fin 2 → Fin 4) :
      (∑' x : Fin M → Position, printedPreparedMixedContourRow g₀ g D a e q
        (fun i => ((Fin.append b₀ (Fin.append b₁ q.color) i, JetMultiIndex.zero), x i))) =
          c * ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, A b₀ b₁ σ t := (ha b₀ b₁).2
  refine (Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₁ _ => hA b₀ b₁))).trans ?_
  simp only [← Finset.mul_sum]
  apply congrArg (c * ·)
  have hComm (σ : Equiv.Perm (Fin n)) :
      (∑ b₀ : Fin 2 → Fin 4, ∑ b₁ : Fin 2 → Fin 4, ∑' t, A b₀ b₁ σ t) =
        ∑' t, F σ t := by
    rw [← tsum_congr (hPoint σ),
      Summable.tsum_finsetSum (fun b₀ _ => summable_sum (s := Finset.univ) (fun b₁ _ => hs b₀ b₁ σ))]
    exact Finset.sum_congr rfl (fun b₀ _ =>
      (Summable.tsum_finsetSum (fun b₁ _ => hs b₀ b₁ σ)).symm)
  let T (b₀ b₁ : Fin 2 → Fin 4) (σ : Equiv.Perm (Fin n)) :=
    (Equiv.Perm.sign σ : ℂ) * ∑' t, A b₀ b₁ σ t
  calc
    (∑ b₀, ∑ b₁, ∑ σ, T b₀ b₁ σ) = ∑ b₀, ∑ σ, ∑ b₁, T b₀ b₁ σ :=
      Finset.sum_congr rfl (fun b₀ _ => Finset.sum_comm)
    _ = ∑ σ, ∑ b₀, ∑ b₁, T b₀ b₁ σ := Finset.sum_comm
    _ = ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, F σ t := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [T, ← Finset.mul_sum, hComm]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun σ _ => (hF σ).mul_left (Equiv.Perm.sign σ : ℂ))]
      simp only [tsum_mul_left]
      rfl

end TiltedIsing.Impl.Reference.GMT17Printed
