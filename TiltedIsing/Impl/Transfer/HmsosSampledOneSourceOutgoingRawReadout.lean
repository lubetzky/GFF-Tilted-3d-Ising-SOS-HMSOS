-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingActiveMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingPairing
import Mathlib.Tactic

/-! # The exact canonical outgoing branching sum -/

public section

namespace TiltedIsing.Impl.RG

/-- The physical positive branching part of the signed marked step,
with all ordinary slots from the same endpoint. -/
@[expose] noncomputable def sourceRGRawPositiveBranching
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V U : SourceRGRawKernel) : SourceRGRawKernel := fun n α x =>
  ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
    ((r + 2).factorial : ℂ)⁻¹ * ∑ root : Fin (r + 2),
      sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V) root U) n α x

set_option backward.isDefEq.respectTransparency false in
/-- At every weighted coordinate the active normalized outgoing
terms sum to the actual raw branching series. The omitted terms
vanish by their external degree or their insufficient number of
connecting pairs (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOutgoingBranching_coordinate_eq_of_activeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V U : SourceRGRawKernel) (i : SourceRGRawSourceIndex) :
    let w := (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ)
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V U
    let n := 2 * i.1 + 2
    let α := i.2.1
    let x := i.2.2
    Summable (fun a : SourceRGRawActiveOutgoingDatum => w * C a n α x) →
    w * sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V U) n α x =
      ∑' a : SourceRGRawActiveOutgoingDatum, w * C a n α x := by
  intro w C n α x h
  let J := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
  let F (a : J) :=
    w * ζ⁻¹ ^ (n / 2) * ((a.1 + 2).factorial : ℂ)⁻¹ *
      sourceRGRawColorContraction g (a.1 + 2) a.2.1
        (Function.update (fun _ => V) a.2.2 U) n α x
  have hFval (a : SourceRGRawActiveOutgoingDatum) : F a.val = w * C a n α x := by
    simp only [F, C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize]
    ring
  have hzero (a : J)
      (ha : ¬(Even a.2.1.external ∧ 2 ≤ a.2.1.external ∧ a.1 + 1 ≤ a.2.1.pairs)) :
      F a = 0 := by
    have he : Even n := ⟨i.1 + 1, by dsimp only [n]; omega⟩
    have hn : 2 ≤ n := by dsimp only [n]; omega
    by_cases hd : n = a.2.1.external
    · have hq : a.2.1.pairs < a.1 + 1 := by
        by_contra! hq
        exact ha ⟨hd ▸ he, hd ▸ hn, hq⟩
      simp only [F, sourceRGRawColorContraction_eq_zero_of_pairs_lt g a.2.1 hq,
        Pi.zero_apply, mul_zero]
    · have hz : sourceRGRawColorContraction g (a.1 + 2) a.2.1
          (Function.update (fun _ => V) a.2.2 U) n α x = 0 := dite_eq_right hd
      simp only [F, hz, mul_zero]
  have hext : Function.extend (Subtype.val : SourceRGRawActiveOutgoingDatum → J)
      (fun a => w * C a n α x) 0 = F := by
    funext a
    by_cases ha : Even a.2.1.external ∧ 2 ≤ a.2.1.external ∧ a.1 + 1 ≤ a.2.1.pairs
    · exact (Subtype.val_injective.extend_apply _ _ (⟨a, ha⟩ : SourceRGRawActiveOutgoingDatum)).trans
        (hFval ⟨a, ha⟩).symm
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨b, hb⟩, rfl⟩; exact ha hb)]
      exact (hzero a ha).symm
  have hsum := h.hasSum
  rw [← hasSum_extend_zero Subtype.val_injective, hext] at hsum
  rw [← hsum.tsum_eq, hsum.summable.tsum_sigma]
  simp only [sourceRGRawNormalize, sourceRGRawPositiveBranching, ← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro r
  have hr : Summable (fun u : Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2) =>
      F ⟨r, u⟩) :=
    hsum.summable.comp_injective (fun _ _ hEq => (Sigma.mk.inj hEq).2.eq)
  rw [hr.tsum_sigma]
  apply tsum_congr
  intro d
  rw [tsum_fintype, Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
/-- The raw outgoing branching kernel may be tested before or after
summing active canonical terms. The centered test vanishes at the
single location of zero remainder weight, so this exchange uses
only the successor weighted mass (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOutgoingBranching_test_eq_of_activeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (V U : SourceRGRawKernel)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg)
    (ψ : (Fin (2 * k + 2) → ℤ × ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hψ : ∀ x, ‖ψ x‖ ≤ B) (hlocal : k + jetWordOrder α = 0 → ψ 0 = 0) :
    let A := SourceRGRawActiveOutgoingDatum
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V U
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let R := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V U)
    Summable (fun z : SourceRGRawSourceIndex × A =>
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) →
    Summable (fun x => R (2 * k + 2) α x * ψ x) ∧
      (∑' x, R (2 * k + 2) α x * ψ x) = ∑' a, ∑' x, C a (2 * k + 2) α x * ψ x := by
  intro A C w R hM
  let X := Fin (2 * k + 2) → ℤ × ℤ
  let i (x : X) : SourceRGRawSourceIndex := ⟨k, α, x⟩
  let T (u : SourceRGRawSourceIndex) (a : A) := C a (2 * u.1 + 2) u.2.1 u.2.2
  obtain ⟨hJ, hsum⟩ :=
    sourceRGRawOutgoingPairing_tsum_eq_of_weightedMass hκ hρ hs T hM k α ψ hB hψ hlocal
  obtain ⟨c, hc, hdom⟩ := sourceRGRawOutgoingTest_le_of_bounded hκ hρ hs k α ψ hB hψ hlocal
  have hw (u : SourceRGRawSourceIndex) : 0 ≤ w u := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have he (x : X) :
      R (2 * k + 2) α x * ψ x = (∑' a, T (i x) a) * ψ x := by
    by_cases hx : w (i x) = 0
    · have hx' : ‖ψ x‖ ≤ 0 := by simpa only [i, w, hx, mul_zero] using hdom x
      have hz : ψ x = 0 := norm_eq_zero.mp (le_antisymm hx' (norm_nonneg _))
      simp only [hz, mul_zero]
    · have hm : Summable (fun a => ‖(w (i x) : ℂ) * T (i x) a‖) :=
        (hM.prod_factor (i x)).congr (fun a => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw (i x))])
      have hC := hmsosSampledOneSourceOutgoingBranching_coordinate_eq_of_activeMass
        g ζ κ ρ s V U (i x) hm.of_norm
      rw [tsum_mul_left] at hC
      have hx' : (w (i x) : ℂ) ≠ 0 := by exact_mod_cast hx
      exact congrArg (· * ψ x) (mul_left_cancel₀ hx' hC)
  refine ⟨hJ.of_norm.prod.congr (fun x => ?_), ?_⟩
  · change (∑' a, T (i x) a * ψ x) = _
    rw [tsum_mul_right, he]
  · exact (tsum_congr he).trans hsum

end TiltedIsing.Impl.RG
