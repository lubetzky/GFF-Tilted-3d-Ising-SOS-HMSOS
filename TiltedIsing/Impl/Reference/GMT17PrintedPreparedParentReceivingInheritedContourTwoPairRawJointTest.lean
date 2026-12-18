-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairRawTest
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOrdered
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Joint absolute summability of the tested mixed contour row -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem mixedPair_covariance_bound (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) :
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
      (∀ u : Fin 2 → JetLeg × Position, ‖(jetKernelOneStepCovariance (q := 1) g₀.value u).det‖ ≤ B₀) ∧
      (∀ u : Fin 2 → JetLeg × Position, ‖(jetKernelOneStepCovariance (q := 1) g₁.value u).det‖ ≤ B₁) := by
  intro g₀ s g₁
  obtain ⟨κ₀, c₁₀, cΓ₀, _, _, _, S₀⟩ := chartTwoStartUnit_productTopShellControl D
  obtain ⟨S₀⟩ := S₀ 0
  let h := preparedParentCellFiniteHistory s
  have hr : KernelChart.z h = (z : ℂ) := rfl
  have hguard : ‖KernelChart.z h‖ ≤ 1 / 2 := by
    rw [hr, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  obtain ⟨c₁, cΓ, cap, _, _, hcap, H⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨S⟩ := H (κ := 0) le_rfl hcap.le (show 1 ≤ 1 by rfl) h hguard
  let ζ : ℂ := 1 + KernelChart.z h
  have hζ : ζ ≠ 0 := one_add_ne_zero_of_small hguard
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  have ht := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [(chartTwoStartUnitCandidate D).rescale_oldUnitPair h hζ] at ht
  simp only [zero_mul] at ht
  let G : JetKernelTreeShellControl g₁ 0 (infraredScale D 1) (2 * c₁) (2 * cΓ) := ht
  obtain ⟨A₀, _, h₀, _⟩ := contourShell_pinnedMajorant g₀ S₀ a e
  obtain ⟨A₁, _, h₁, _⟩ := contourShell_pinnedMajorant g₁ G a e
  refine ⟨A₀^2, A₁^2, sq_nonneg _, sq_nonneg _, ?_, ?_⟩
  · intro u
    rw [Matrix.det_fin_one]
    exact h₀ _ _
  · intro u
    rw [Matrix.det_fin_one]
    exact h₁ _ _

/-- The two internal pairs and the full retained tuple can be summed
together in the tested mixed contour. Both determinant factors and
both masks stay on the packed original word. -/
theorem printedPreparedContour_mixedTwoPair_jointTest_summable (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let φ := preparedParentCellProbe D q
    let u := Fin 2 → JetLeg × Position
    Summable (fun p : (Fin N → JetLeg × Position) × (u × u) =>
      (printedPreparedUnaryDirectedRow (m := 1) g₀ (printedPreparedBareTerm a e)
        (Fin.append p.2.2 p.1) p.2.1 *
        (if PrintedPreparedBareOrdered (m := 1) (Fin.append p.2.2 p.1)
          then (jetKernelOneStepCovariance (q := 1) g₁.value p.2.2).det else 0)) *
      ∏ i, φ.jetValue i (p.1 i).1 (p.1 i).2) := by
  classical
  intro N g₀ s g₁ φ U
  obtain ⟨B₀, B₁, hB₀, hB₁, h₀, h₁⟩ := mixedPair_covariance_bound D a w z hz e
  let X := JetLeg × Position
  let M := 2 + N
  let L := 2 + M
  let V := Fin N → X
  let slot (i : Fin N) := Fin.natAdd 2 (Fin.natAdd 2 i)
  let mid (v : Fin L → X) (i : Fin M) := v (Fin.natAdd 2 i)
  let fast₀ (v : Fin L → X) (i : Fin 2) := v (Fin.castAdd M i)
  let fast₁ (v : Fin L → X) (i : Fin 2) := mid v (Fin.castAdd N i)
  let W₀ (v : Fin L → X) :=
    if PrintedPreparedBareOrdered (m := 1) v
    then (jetKernelOneStepCovariance (q := 1) g₀.value (fast₀ v)).det else 0
  let W₁ (v : Fin L → X) :=
    if PrintedPreparedBareOrdered (m := 1) (mid v)
    then (jetKernelOneStepCovariance (q := 1) g₁.value (fast₁ v)).det else 0
  have hW₀ (v : Fin L → X) : ‖W₀ v‖ ≤ B₀ := by
    unfold W₀
    split_ifs
    · exact h₀ _
    · simpa only [norm_zero] using hB₀
  have hW₁ (v : Fin L → X) : ‖W₁ v‖ ≤ B₁ := by
    unfold W₁
    split_ifs
    · exact h₁ _
    · simpa only [norm_zero] using hB₁
  have hW (v : Fin L → X) : ‖W₀ v * W₁ v‖ ≤ B₀ * B₁ := by
    rw [norm_mul]
    exact mul_le_mul (hW₀ v) (hW₁ v) (norm_nonneg _) hB₀
  have hVal : L = 2 * (e.degree + 1) := by dsimp [L, M, N]; omega
  have hφ : φ.SummableFirst := preparedParentCellProbe_summableFirst D (by decide) q
  have hs := printedPreparedBare_jointPacket_summable_of_bound a e hVal slot φ hφ
    (fun v => W₀ v * W₁ v) (B₀ * B₁) (mul_nonneg hB₀ hB₁) hW
  let E : V × (U × U) ≃ (Fin L → X) :=
    (Equiv.prodComm V (U × U)).trans ((Equiv.prodAssoc U U V).trans
      ((Equiv.prodCongr (Equiv.refl U) (Fin.appendEquiv 2 N)).trans (Fin.appendEquiv 2 M)))
  refine ((hs.comp_injective E.injective).congr fun p => ?_).of_norm
  let t := Fin.append p.2.2 p.1
  let v := Fin.append p.2.1 t
  have hE : E p = v := rfl
  have hmid : mid v = t := by funext i; exact Fin.append_right p.2.1 t i
  have hf₀ : fast₀ v = p.2.1 := by funext i; exact Fin.append_left p.2.1 t i
  have hf₁ : fast₁ v = p.2.2 := by simp only [fast₁, hmid, t, Fin.append_left]
  have hslot (i : Fin N) : v (slot i) = p.1 i := by
    change mid v (Fin.natAdd 2 i) = p.1 i
    rw [hmid]
    exact Fin.append_right p.2.2 p.1 i
  change ‖(printedPreparedBareTerm a e).value L (fun j => (E p j).1) (fun j => (E p j).2) *
    (W₀ (E p) * W₁ (E p)) *
    ∏ i, φ.jetValue i (E p (slot i)).1 (E p (slot i)).2‖ = _
  rw [hE]
  simp only [hslot, W₀, W₁, hmid, hf₀, hf₁]
  let B := (printedPreparedBareTerm a e).value L (fun j => (v j).1) (fun j => (v j).2)
  let C₀ := (jetKernelOneStepCovariance (q := 1) g₀.value p.2.1).det
  let C₁ := if PrintedPreparedBareOrdered (m := 1) t
    then (jetKernelOneStepCovariance (q := 1) g₁.value p.2.2).det else 0
  let P := ∏ i, φ.jetValue i (p.1 i).1 (p.1 i).2
  change ‖B * ((if PrintedPreparedBareOrdered (m := 1) v then C₀ else 0) * C₁) * P‖ =
    ‖(if PrintedPreparedBareOrdered (m := 1) v then B * C₀ else 0) * C₁ * P‖
  split_ifs <;> simp only [mul_assoc, mul_zero, zero_mul]

/-- The actual mixed readout is the single joint tested sum, with the
outgoing chart packet factorial. -/
theorem printedPreparedContour_mixedTwoPair_lowForm_jointTsum (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let O := printedPreparedTopOutput D a
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let φ := preparedParentCellProbe D q
    (∑ j : PrintedPreparedBareUnarySector e (d + 1), ∑ i : PrintedPreparedContourReceivingOnePair d,
      (JetKernel.oneStepCanonicalSelf g₁ i.val (O.term (.inr (.inl (j.val, e))))).lowForm (2 * d) φ) =
      printedPreparedFibreFactor N * ∑' p : (Fin N → JetLeg × Position) ×
          ((Fin 2 → JetLeg × Position) × (Fin 2 → JetLeg × Position)),
        (printedPreparedUnaryDirectedRow (m := 1) g₀ (printedPreparedBareTerm a e)
            (Fin.append p.2.2 p.1) p.2.1 *
          (if PrintedPreparedBareOrdered (m := 1) (Fin.append p.2.2 p.1)
            then (jetKernelOneStepCovariance (q := 1) g₁.value p.2.2).det else 0)) *
        ∏ i, φ.jetValue i (p.1 i).1 (p.1 i).2 := by
  intro N O g₀ s g₁ φ
  let V := Fin N → JetLeg × Position
  let U := Fin 2 → JetLeg × Position
  let Q (v : V) := ∏ i, φ.jetValue i (v i).1 (v i).2
  let F (v : V) (u : U × U) :=
    printedPreparedUnaryDirectedRow (m := 1) g₀ (printedPreparedBareTerm a e)
      (Fin.append u.2 v) u.1 *
    (if PrintedPreparedBareOrdered (m := 1) (Fin.append u.2 v)
      then (jetKernelOneStepCovariance (q := 1) g₁.value u.2).det else 0)
  let T (p : V × (U × U)) := F p.1 p.2 * Q p.1
  have hs : Summable T := printedPreparedContour_mixedTwoPair_jointTest_summable D a w z hz e d hd q
  have h := printedPreparedContour_mixedTwoPair_lowForm_joint D a w z e d hd q
  refine h.trans (congrArg (printedPreparedFibreFactor N * ·) ?_)
  change (∑' v : V, (∑' u : U × U, F v u) * Q v) = ∑' p, T p
  simp_rw [← tsum_mul_right]
  exact (hs.tsum_prod' hs.prod_factor).symm

end TiltedIsing.Impl.Reference.GMT17Printed
