-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnSum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfRemainderPairing
import Mathlib.Tactic

/-! # Replacement of the running marked field in the outgoing branch -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The normalized positive branching series gives the same adapted
outgoing tests when the marked field is replaced by a full incoming
representative. The joint active mass permits summation of the signed
identities for the individual Wick data (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosSampledOneSourceBranchRemainder_pairing_of_fullLowPairing
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j)) (ζ : ℂ)
    (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (U W : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (hW : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖W i.1 i.2.1 i.2.2‖)
    (hPair : ∀ n, 2 ≤ n → Even n → ∀ φ : JetLowFamily Real.pi n,
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l)) :
    let g := sourceRGPairing D shells j
    let s := infraredScale D.shell j
    let C (Y : SourceRGRawKernel) := sourceRGRawActiveOutgoingBranchKernel g ζ V.value Y
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let mass (Y : SourceRGRawKernel) := Summable (fun z : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum =>
      w z.1 * ‖C Y z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖)
    mass U → mass W →
    HmsosSampledSourceCenteredPairingAt D (j + 1)
      (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U))
      (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value W)) := by
  intro g s C w mass hMU hMW
  have hs₀ : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let A := SourceRGRawActiveOutgoingDatum
  have hrows (Y : SourceRGRawKernel) (hY : mass Y) (a : A) :=
    sourceRGRawOutgoingRows_summable_of_weightedMass hκ hρ hs₀ (C Y a) (hY.prod_symm.prod_factor a)
  have hTest (a : A) : HmsosSampledSourceCenteredPairingAt D (j + 1) (C U a) (C W a) := by
    apply hmsosSampledSourceCenteredPairingAt_of_fullLowPairing D (j + 1) _ _
      (hrows U hMU a) (hrows W hMW a)
    intro k R φ hR hφ
    let d := a.val.2.1
    let root := a.val.2.2
    by_cases he : 2 * k + 2 = d.external
    · have h (m : ℕ) (hm : m = d.external) (ψ : JetLowFamily R m)
          (hψ : ∀ l b, ∀ᵐ q ∂(ψ l b).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
          (∑ α, ∑' x, C U a m α x * ∏ l, ψ.jetValue l (α l) (x l)) =
            ∑ α, ∑' x, C W a m α x * ∏ l, ψ.jetValue l (α l) (x l) := by
        subst m
        have heq := hmsosSampledOneSourceColorContraction_tested_eq_of_discMass
          D shells j hρ hs H d root V hV U W hU hW
          (hPair (d.degree root + 2) (by omega) (d.even root)) hR ψ hψ
        dsimp only at heq
        simp only [C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize, mul_assoc,
          tsum_mul_left, ← Finset.mul_sum]
        exact congrArg (ζ⁻¹ ^ (d.external / 2) * ·)
          (congrArg (((a.val.1 + 2).factorial : ℂ)⁻¹ * ·) heq)
      exact h (2 * k + 2) he φ hφ
    · have hz (Y : SourceRGRawKernel) (α : Fin (2 * k + 2) → JetLeg) x :
          sourceRGRawColorContraction g (a.val.1 + 2) a.val.2.1
            (Function.update (fun _ => V.value) a.val.2.2 Y) (2 * k + 2) α x = 0 := dite_eq_right he
      simp only [C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize, hz,
        mul_zero, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hMass (Y : SourceRGRawKernel) (hY : mass Y)
      (k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)) (α : Fin (2 * k + 2) → JetLeg) :=
    sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ hρ hs₀
      (fun (i : SourceRGRawSourceIndex) a => C Y a (2 * i.1 + 2) i.2.1 i.2.2) hY k φ α
  have hSum := hmsosSampledSourceCenteredPairingAt_tsum_of_jointRows D (j + 1) (C U) (C W) hTest
    (fun k _ φ _ _ α => ⟨(hMass U hMU k φ α).1, (hMass W hMW k φ α).1⟩)
  intro k R φ hR hφ ψ
  let B (Y : SourceRGRawKernel) := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value Y)
  have hraw (Y : SourceRGRawKernel) (hY : mass Y) (α : Fin (2 * k + 2) → JetLeg) :
      Summable (fun x => B Y (2 * k + 2) α x * ψ α x) ∧
      (∑' x, B Y (2 * k + 2) α x * ψ α x) =
        ∑' a : A, ∑' x, C Y a (2 * k + 2) α x * ψ α x := by
    obtain ⟨b, hb, htest⟩ := sourceRGRawOutgoingLowTest_bounded φ α
    exact hmsosSampledOneSourceOutgoingBranching_test_eq_of_activeMass
      g ζ hκ hρ hs₀ V.value Y k α (ψ α) hb htest
      (fun h => by simp [ψ, sourceRGRawOutgoingLowTest, h]) hY
  obtain ⟨_, heq⟩ := hSum k φ hR hφ
  refine ⟨fun α => ⟨(hraw U hMU α).1, (hraw W hMW α).1⟩, ?_⟩
  calc
    _ = ∑ α, ∑' x, (∑' a : A, C U a (2 * k + 2) α x) * ψ α x :=
      Finset.sum_congr rfl fun α _ => (hraw U hMU α).2.trans (hMass U hMU k φ α).2.symm
    _ = ∑ α, ∑' x, (∑' a : A, C W a (2 * k + 2) α x) * ψ α x := heq
    _ = _ := Finset.sum_congr rfl fun α _ => (hMass W hMW k φ α).2.trans (hraw W hMW α).2.symm

end TiltedIsing.Impl.RG
