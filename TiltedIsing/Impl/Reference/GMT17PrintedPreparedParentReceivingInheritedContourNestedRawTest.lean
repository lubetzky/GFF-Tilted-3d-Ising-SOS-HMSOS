-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedRaw
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairRawTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairRawTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOrdered
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareAnchor
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Joint absolute summability of the two tested fast blocks -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem nestedContour_covariance_bound (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) (p₀ p₁ : ℕ) :
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
      (∀ u : Fin (p₀ + p₀) → JetLeg × Position, ‖(jetKernelOneStepCovariance (q := p₀) g₀.value u).det‖ ≤ B₀) ∧
      (∀ u : Fin (p₁ + p₁) → JetLeg × Position, ‖(jetKernelOneStepCovariance (q := p₁) g₁.value u).det‖ ≤ B₁) := by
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
  obtain ⟨A₀, hA₀, h₀, _⟩ := contourShell_pinnedMajorant g₀ S₀ a e
  obtain ⟨A₁, hA₁, h₁, _⟩ := contourShell_pinnedMajorant g₁ G a e
  let B₀ := (Fintype.card (Equiv.Perm (Fin p₀)) : ℝ) * (A₀ ^ 2)^p₀
  let B₁ := (Fintype.card (Equiv.Perm (Fin p₁)) : ℝ) * (A₁ ^ 2)^p₁
  refine ⟨B₀, B₁, by dsimp only [B₀]; positivity, by dsimp only [B₁]; positivity, ?_, ?_⟩
  · intro u
    exact bareMatrix_det_norm_le _ (A₀ ^ 2) (fun i j => h₀ _ _)
  · intro u
    exact bareMatrix_det_norm_le _ (A₁ ^ 2) (fun i j => h₁ _ _)

/-- The two internal fast blocks and the full retained tuple can be summed
together in the tested mixed contour. Both determinant factors and
both masks stay on the packed original word. -/
theorem printedPreparedContour_nestedFast_jointTest_summable (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) {p₀ p₁ d : ℕ}
    (hVal : p₀ + p₀ + (p₁ + p₁ + 2 * (d + 1)) = 2 * (e.degree + 1))
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let φ := preparedParentCellProbe D q
    let u₀ := Fin (p₀ + p₀) → JetLeg × Position
    let u₁ := Fin (p₁ + p₁) → JetLeg × Position
    Summable (fun p : (Fin N → JetLeg × Position) × (u₀ × u₁) =>
      (printedPreparedUnaryDirectedRow (m := p₀) g₀ (printedPreparedBareTerm a e)
        (Fin.append p.2.2 p.1) p.2.1 *
        (if PrintedPreparedBareOrdered (m := p₁) (Fin.append p.2.2 p.1)
          then (jetKernelOneStepCovariance (q := p₁) g₁.value p.2.2).det else 0)) *
      ∏ i, φ.jetValue i (p.1 i).1 (p.1 i).2) := by
  classical
  intro N g₀ s g₁ φ U₀ U₁
  obtain ⟨B₀, B₁, hB₀, hB₁, h₀, h₁⟩ := nestedContour_covariance_bound D a w z hz e p₀ p₁
  let X := JetLeg × Position
  let M := p₁ + p₁ + N
  let L := p₀ + p₀ + M
  let V := Fin N → X
  let slot (i : Fin N) := Fin.natAdd (p₀ + p₀) (Fin.natAdd (p₁ + p₁) i)
  let mid (v : Fin L → X) (i : Fin M) := v (Fin.natAdd (p₀ + p₀) i)
  let fast₀ (v : Fin L → X) (i : Fin (p₀ + p₀)) := v (Fin.castAdd M i)
  let fast₁ (v : Fin L → X) (i : Fin (p₁ + p₁)) := mid v (Fin.castAdd N i)
  let W₀ (v : Fin L → X) :=
    if PrintedPreparedBareOrdered (m := p₀) v
    then (jetKernelOneStepCovariance (q := p₀) g₀.value (fast₀ v)).det else 0
  let W₁ (v : Fin L → X) :=
    if PrintedPreparedBareOrdered (m := p₁) (mid v)
    then (jetKernelOneStepCovariance (q := p₁) g₁.value (fast₁ v)).det else 0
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
  have hφ : φ.SummableFirst := preparedParentCellProbe_summableFirst D (by decide) q
  have hs := printedPreparedBare_jointPacket_summable_of_bound a e hVal slot φ hφ
    (fun v => W₀ v * W₁ v) (B₀ * B₁) (mul_nonneg hB₀ hB₁) hW
  let E : V × (U₀ × U₁) ≃ (Fin L → X) :=
    (Equiv.prodComm V (U₀ × U₁)).trans ((Equiv.prodAssoc U₀ U₁ V).trans
      ((Equiv.prodCongr (Equiv.refl U₀) (Fin.appendEquiv (p₁ + p₁) N)).trans (Fin.appendEquiv (p₀ + p₀) M)))
  refine ((hs.comp_injective E.injective).congr fun p => ?_).of_norm
  let t := Fin.append p.2.2 p.1
  let v := Fin.append p.2.1 t
  have hE : E p = v := rfl
  have hmid : mid v = t := by funext i; exact Fin.append_right p.2.1 t i
  have hf₀ : fast₀ v = p.2.1 := by funext i; exact Fin.append_left p.2.1 t i
  have hf₁ : fast₁ v = p.2.2 := by simp only [fast₁, hmid, t, Fin.append_left]
  have hslot (i : Fin N) : v (slot i) = p.1 i := by
    change mid v (Fin.natAdd (p₁ + p₁) i) = p.1 i
    rw [hmid]
    exact Fin.append_right p.2.2 p.1 i
  change ‖(printedPreparedBareTerm a e).value L (fun j => (E p j).1) (fun j => (E p j).2) *
    (W₀ (E p) * W₁ (E p)) *
    ∏ i, φ.jetValue i (E p (slot i)).1 (E p (slot i)).2‖ = _
  rw [hE]
  simp only [hslot, W₀, W₁, hmid, hf₀, hf₁]
  let B := (printedPreparedBareTerm a e).value L (fun j => (v j).1) (fun j => (v j).2)
  let C₀ := (jetKernelOneStepCovariance (q := p₀) g₀.value p.2.1).det
  let C₁ := if PrintedPreparedBareOrdered (m := p₁) t
    then (jetKernelOneStepCovariance (q := p₁) g₁.value p.2.2).det else 0
  let P := ∏ i, φ.jetValue i (p.1 i).1 (p.1 i).2
  change ‖B * ((if PrintedPreparedBareOrdered (m := p₀) v then C₀ else 0) * C₁) * P‖ =
    ‖(if PrintedPreparedBareOrdered (m := p₀) v then B * C₀ else 0) * C₁ * P‖
  split_ifs <;> simp only [mul_assoc, mul_zero, zero_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
