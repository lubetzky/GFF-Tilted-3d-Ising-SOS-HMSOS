-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfRemainderAction
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import Mathlib.Tactic

/-! # Pairings of the outgoing single-child remainder -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The positive single-child contraction at the successor scale. -/
@[expose] noncomputable def sourceRGRawNormalizedSelf
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (U : SourceRGRawKernel) : SourceRGRawKernel :=
  sourceRGRawNormalize ζ (fun n α x => ∑' z : JetKernelOneStepCanonicalSelfIndex,
    sourceRGRawColorContraction g 1 z.datum (fun _ => U) n α x)

/-- The single-child remainder preserves the exterior identities of
the marked field. -/
theorem sourceRGRawNormalizedSelf_exteriorField
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (U : SourceRGRawKernel) (hU : SourceRGRawExteriorField U) :
    SourceRGRawExteriorField (sourceRGRawNormalizedSelf g ζ U) := by
  have hf : SourceRGRawExteriorField (fun n α x => ∑' z : JetKernelOneStepCanonicalSelfIndex,
      sourceRGRawColorContraction g 1 z.datum (fun _ => U) n α x) :=
    sourceRGRawExteriorField.tsum fun z =>
      sourceRGRawColorContraction_exteriorField_of_slots g z.datum _ (fun _ => hU)
  refine ⟨?_, ?_⟩
  · intro n α x π
    simp only [sourceRGRawNormalizedSelf, sourceRGRawNormalize, hf.1 n α x π]
    ring
  · intro n α x h
    simp only [sourceRGRawNormalizedSelf, sourceRGRawNormalize, hf.2 n α x h, mul_zero]

private theorem sourceRGRawNormalizedSelf_datumMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 < κ) (hρ : 0 < ρ) (ζ : ℂ)
    (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let C (z : JetKernelOneStepCanonicalSelfIndex) :=
      sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum (fun _ => U))
    Summable (fun q : SourceRGRawSourceIndex × JetKernelOneStepCanonicalSelfIndex =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) q.1 *
        ‖C q.2 (2 * q.1.1 + 2) q.1.2.1 q.1.2.2‖) := by
  intro C
  obtain ⟨hF, hP, -⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  have hD := ((hP.comp_injective (show Function.Injective (fun f : ℕ => f + 2) from
    fun _ _ h => Nat.add_right_cancel h)).mul_left s)
  have hD' : Summable (fun f : ℕ =>
      s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
        ∑' y, sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0 U y) :=
    hD.congr fun f => by
      let F (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
      let P (n : ℕ) := ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) * ∑' y, F n y
      conv_rhs => rw [mul_assoc]
      change s * (if 2 ≤ f + 2 then P (f + 2 - 2) else 0) = s * P f
      rw [ite_eq_left (by omega : 2 ≤ f + 2), Nat.add_sub_cancel]
  obtain ⟨B, -, hseries⟩ := sourceRGRawSelfRemainderSeries_le_of_degreeMass hκ
  obtain ⟨hrow, hsum, -⟩ := hseries G hρ ζ U hreserve hF hD'
  have h : Summable (fun q : JetKernelOneStepCanonicalSelfIndex × SourceRGRawSourceIndex =>
      ‖(sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) q.2 : ℂ) *
        C q.1 (2 * q.2.1 + 2) q.2.2.1 q.2.2.2‖) :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hrow, hsum⟩
  refine h.prod_symm.congr (fun q => ?_)
  have hw : 0 ≤ sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) q.1 := by
    unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity [G.scale_pos]
  rw [Prod.snd_swap, Prod.fst_swap, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]

set_option backward.isDefEq.respectTransparency false in
/-- A full adapted representative in the incoming marked slot gives
the same successor centered pairing after the single-child contraction
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceSelfRemainder_pairing_of_fullLowPairing
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j)) (ζ : ℂ)
    (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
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
    HmsosSampledSourceCenteredPairingAt D (j + 1)
      (sourceRGRawNormalizedSelf g ζ U) (sourceRGRawNormalizedSelf g ζ W) := by
  intro g
  let s := infraredScale D.shell j
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  let Z := JetKernelOneStepCanonicalSelfIndex
  let C (Y : SourceRGRawKernel) (z : Z) :=
    sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum (fun _ => Y))
  have hMU := sourceRGRawNormalizedSelf_datumMass G hκ hρ ζ hreserve U hU
  have hMW := sourceRGRawNormalizedSelf_datumMass G hκ hρ ζ hreserve W hW
  have hrows (Y : SourceRGRawKernel) (hY : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖Y i.1 i.2.1 i.2.2‖) (z : Z) :=
    sourceRGRawOutgoingRows_summable_of_weightedMass hκ.le hρ G.scale_pos (C Y z)
      ((sourceRGRawNormalizedSelf_datumMass G hκ hρ ζ hreserve Y hY).prod_symm.prod_factor z)
  have hTest (z : Z) : HmsosSampledSourceCenteredPairingAt D (j + 1) (C U z) (C W z) := by
    apply hmsosSampledSourceCenteredPairingAt_of_fullLowPairing D (j + 1) _ _
      (hrows U hU z) (hrows W hW z)
    intro k R φ hR hφ
    by_cases he : 2 * k + 2 = z.datum.external
    · let d := z.datum
      have hroot (Y : SourceRGRawKernel) : Function.update (fun _ : Fin 1 => V.value) 0 Y =
          fun _ => Y := by
        funext i
        rw [Fin.eq_zero i, Function.update_self]
      have h := hmsosSampledOneSourceColorContraction_tested_eq_of_discMass
        D shells j hρ hs H d 0 V hV U W hU hW
        (hPair (d.degree 0 + 2) (by omega) (d.even 0)) (R := R)
      have h' (m : ℕ) (hm : m = d.external) (ψ : JetLowFamily R m)
          (hψ : ∀ l a, ∀ᵐ q ∂(ψ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
          (∑ α, ∑' x, C U z m α x * ∏ l, ψ.jetValue l (α l) (x l)) =
            ∑ α, ∑' x, C W z m α x * ∏ l, ψ.jetValue l (α l) (x l) := by
        subst m
        have hp := h hR ψ hψ
        dsimp only at hp
        rw [hroot U, hroot W] at hp
        simp only [C, sourceRGRawNormalize, mul_assoc, tsum_mul_left, ← Finset.mul_sum]
        exact congrArg (ζ⁻¹ ^ (d.external / 2) * ·) hp
      exact h' (2 * k + 2) he φ hφ
    · have hz (Y : SourceRGRawKernel) (α : Fin (2 * k + 2) → JetLeg) x :
          sourceRGRawColorContraction g 1 z.datum (fun _ => Y) (2 * k + 2) α x = 0 :=
        dite_eq_right he
      simp only [C, sourceRGRawNormalize, hz, mul_zero, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hSum := hmsosSampledSourceCenteredPairingAt_tsum_of_jointRows D (j + 1) (C U) (C W) hTest
    (fun k _ φ _ _ α =>
      ⟨(sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ.le hρ G.scale_pos
        (fun (i : SourceRGRawSourceIndex) z => C U z (2 * i.1 + 2) i.2.1 i.2.2) hMU k φ α).1,
      (sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ.le hρ G.scale_pos
        (fun (i : SourceRGRawSourceIndex) z => C W z (2 * i.1 + 2) i.2.1 i.2.2) hMW k φ α).1⟩)
  have he (Y : SourceRGRawKernel) : (fun n α x => ∑' z, C Y z n α x) =
      sourceRGRawNormalizedSelf g ζ Y := by
    funext n α x
    simp only [C, sourceRGRawNormalizedSelf, sourceRGRawNormalize, tsum_mul_left]
    rfl
  rw [he U, he W] at hSum
  exact hSum

end TiltedIsing.Impl.RG
