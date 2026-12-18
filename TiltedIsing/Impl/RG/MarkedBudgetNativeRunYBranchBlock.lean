-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorRowDomination
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceCount
import Mathlib.Tactic

/-! # Complete degree blocks of the physical Y Wick roots -/

public section

namespace TiltedIsing.Impl.RG

private theorem dominatedBranch_halfDisc
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    {r : ℕ} (D : JetKernelOneStepColorDatum (r + 1)) (U K : Fin (r + 1) → SourceRGRawKernel)
    (ζ : ℂ) (α : Fin D.external → JetLeg) (x : Fin D.external → ℤ × ℤ)
    (hNorm : s ^ jetWordOrder α * ‖sourceRGRawColorContraction g (r + 1) D U D.external α x‖ ≤
      sourceRGRescaledColorRowMass g s cΓ D K α x) :
    let n := D.external
    hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, α, x⟩ *
      ‖ζ⁻¹ ^ (n / 2) * ((r + 1).factorial : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 1) D U n α x‖ ≤
    4 * ((r + 1).factorial : ℝ)⁻¹ * (Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ n *
      (sourceAnchoredAreaWeight κ s 0 x * sourceRGRescaledColorRowMass g s cΓ D K α x /
        (n.factorial : ℝ)) := by
  intro n
  have hs := G.scale_pos
  let P := (ρ * Real.sqrt (s / 2)) ^ n / (n.factorial : ℝ)
  let A := sourceAnchoredAreaWeight κ (s / 2) 0 x
  let w := ((r + 1).factorial : ℝ)⁻¹
  let y := ‖sourceRGRawColorContraction g (r + 1) D U n α x‖
  let row := sourceRGRescaledColorRowMass g s cΓ D K α x
  have hJet : (s / 2) ^ jetWordOrder α * y ≤ row :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith : s / 2 ≤ s) _) (norm_nonneg _)).trans hNorm
  have hp : 0 ≤ P * ‖ζ⁻¹‖ ^ (n / 2) * A * w := by
    unfold P A w sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hhalf := sourceRGRescaledColorRowMass_normalized_half_le g (cΓ := cΓ)
    G.kappa_nonneg hρ.le hs ζ D K α x
  calc
    _ = (P * ‖ζ⁻¹‖ ^ (n / 2) * A * w) * ((s / 2) ^ jetWordOrder α * y) := by
      simp only [P, A, w, y, hmsosSampledSourceDiscWeight, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      ring
    _ ≤ (P * ‖ζ⁻¹‖ ^ (n / 2) * A * w) * row := mul_le_mul_of_nonneg_left hJet hp
    _ = w * (P * ‖ζ⁻¹‖ ^ (n / 2) * A * row) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hhalf (show 0 ≤ w from by unfold w; positivity)).trans_eq ?_
      dsimp only [w]
      ring

private theorem dominatedBranch_sectorBound
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    {r : ℕ} (f : Fin (r + 1) → ℕ) (hf : ∀ i, 2 ≤ f i ∧ Even (f i))
    (root : Fin (r + 1)) (U K : Fin (r + 1) → SourceRGRawKernel)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i (f i) α (fun j => x j + t)‖ = ‖K i (f i) α x‖)
    (hUK : ∀ i α x, ‖U i (f i) α x‖ ≤ ‖K i (f i) α x‖) (ζ : ℂ)
    (hF : ∀ i, Summable (sourceRGChildMassTerm (i = root) (0 : Fin ((f i - 2) + 2)) κ s 0 (K i)))
    (z : SourceRGBilinearOutgoingSector f)
    (u : (Fin z.datum.external → JetLeg) × (Fin z.datum.external → ℤ × ℤ)) :
    let n := z.datum.external
    hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, u⟩ *
      ‖ζ⁻¹ ^ (n / 2) * ((r + 1).factorial : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 1)
        z.datum U n u.1 u.2‖ ≤
    4 * ((r + 1).factorial : ℝ)⁻¹ * (Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ n *
      (sourceAnchoredAreaWeight κ s 0 u.2 * sourceRGRescaledColorRowMass g s cΓ z.datum K u.1 u.2 /
        (n.factorial : ℝ)) := by
  classical
  let d i := f i - 2
  let F i := sourceRGChildMassTerm (i = root) (0 : Fin (d i + 2)) κ s 0 (K i)
  have hd (i) : d i + 2 = f i := Nat.sub_add_cancel (hf i).1
  have ht (i) (hi : i ≠ root) :
      ∀ α x t, ‖K i (d i + 2) α (fun j => x j + t)‖ = ‖K i (d i + 2) α x‖ := by
    rw [hd]
    exact hK i hi
  let e := z.1.val
  let S := z.2.1
  let c := z.2.2
  let D := z.datum
  let pin (i : Fin (r + 1)) : Fin (d i + 2) := 0
  let N (i) := ∑' y, if jetKernelOneStepWordColorMask (c.val i) (fun t => (y t).1) then F i y else 0
  have hN (i) : 0 ≤ N i := by
    apply tsum_nonneg
    intro y
    unfold F sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  have hInput := (sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pin κ s 0 K ht hF).1 c
  have hRows := (D.sourceRescaledColorRowMass_of_inputs G root
    (fun i => Fin.cast (D.length i).symm (pin i)) K N hN hInput).1
  have hRaw (i) : ∀ α x,
      ‖U i (D.family.words i).length α x‖ ≤ ‖K i (D.family.words i).length α x‖ := by
    rw [D.length]
    change ∀ α x, ‖U i (d i + 2) α x‖ ≤ ‖K i (d i + 2) α x‖
    rw [hd]
    exact hUK i
  have hNorm := sourceRGRawColorContraction_jetNorm_le_of_dominatedColorRows G D U K hRaw hRows u.1 u.2
  exact dominatedBranch_halfDisc G hρ D U K ζ u.1 u.2 hNorm

private theorem branchDiscWeight_nonneg {κ ρ s : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (z : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 z := by
  unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
  positivity

/-- The signed contraction at fixed allocation and complete input degrees
has the same degree-block bound as its positive rescaled majorant. The
spectators may be dominated using anchored translation envelopes. -/
theorem sourceRGRawColorContraction_branchBlock_le_of_dominatedDegreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    {r : ℕ} (f : Fin (r + 1) → ℕ) (hf : ∀ i, 2 ≤ f i ∧ Even (f i))
    (root : Fin (r + 1)) (U K : Fin (r + 1) → SourceRGRawKernel)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i (f i) α (fun j => x j + t)‖ = ‖K i (f i) α x‖)
    (hUK : ∀ i α x, ‖U i (f i) α x‖ ≤ ‖K i (f i) α x‖) (ζ : ℂ) :
    let d i := f i - 2
    let F i := sourceRGChildMassTerm (i = root) (0 : Fin (d i + 2)) κ s 0 (K i)
    (∀ i, Summable (F i)) →
    let X (z : SourceRGBilinearOutgoingSector f) :=
      (Fin z.datum.external → JetLeg) × (Fin z.datum.external → ℤ × ℤ)
    let mass (z : SourceRGBilinearOutgoingSector f) (u : X z) :=
      let n := z.datum.external
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, u⟩ *
        ‖ζ⁻¹ ^ (n / 2) * ((r + 1).factorial : ℂ)⁻¹ *
          sourceRGRawColorContraction g (r + 1) z.datum U n u.1 u.2‖
    Summable (fun z : Σ z, X z => mass z.1 z.2) ∧
      (∑' z : Σ z, X z, mass z.1 z.2) ≤
        jetKernelOneStepCountedBranching f
          (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, F i y := by
  classical
  intro d F hF X mass
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  let major (z : SourceRGBilinearOutgoingSector f) (u : X z) :=
    let n := z.datum.external
    4 * ((r + 1).factorial : ℝ)⁻¹ * (a * (ρ * Real.sqrt s)) ^ n *
      (sourceAnchoredAreaWeight κ s 0 u.2 *
        sourceRGRescaledColorRowMass g s cΓ z.datum K u.1 u.2 / (n.factorial : ℝ))
  have hMajor : Summable (fun z : Σ z, X z => major z.1 z.2) ∧
      (∑' z : Σ z, X z, major z.1 z.2) ≤
        jetKernelOneStepCountedBranching f a (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, F i y :=
    sourceRGRescaledColorRowMass_branchBlock_le_of_completeDegreeMass G hρ f hf root K hK ζ hF
  have hCmp (z : SourceRGBilinearOutgoingSector f) (u : X z) : mass z u ≤ major z u :=
    dominatedBranch_sectorBound G hρ f hf root U K hK hUK ζ hF z u
  let J := Σ z, X z
  let M (z : J) : ℝ := mass z.1 z.2
  let B (z : J) : ℝ := major z.1 z.2
  have hM (z : J) : 0 ≤ M z :=
    mul_nonneg (branchDiscWeight_nonneg (κ := κ) G.scale_pos hρ _) (norm_nonneg _)
  have hBM (z : J) : M z ≤ B z := hCmp z.1 z.2
  have hB : Summable B := hMajor.1
  have hSum : Summable M := hB.of_nonneg_of_le hM hBM
  refine ⟨hSum, ?_⟩
  have hLe : (∑' z, M z) ≤ ∑' z, B z := hSum.tsum_le_tsum hBM hB
  exact hLe.trans hMajor.2

end TiltedIsing.Impl.RG
