-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellScalarDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
import all TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
import Mathlib.Tactic

/-! # The four-source memory in the transported C.3 cutoff comparison -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The signed four-source shell difference pays the dimension factor
`2 ^ (-2h)` when returned to the fixed position units. This is the
per-shell memory contribution in the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. -/
theorem nativeUVC3TopFourSourceIncrement_difference_le_of_mass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-(h : ℤ)))) (γ B : ℝ≥0∞) (j : Fin 4) :
    let lam := ENNReal.ofReal (C/1000)
    let ζ := referenceUV_sourceFugacity ρ h
    let τ := referenceUV_uvNormScale h
    let A := referenceUV_fermionFugacity ε h
    let N (t : NativeUVC3TopDilation) (cut : ℕ) := τ * referenceUV_uvJointMass γ ζ
      (nativeUVC3TopSteinerInputMass L width hL hw t cut h κ A)
    let D := τ * referenceUV_uvJointMass γ ζ
      (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ A)
    lam*B ≤ 1 → N top' M' ≤ B → N top M ≤ B →
    referenceUV_uvScalarSeries L κ γ (fun r χ α =>
      (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr j)) -
      (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j))) ≤
      ENNReal.ofReal (ρ⁻¹^4 * (2 : ℝ)^(-2*(h : ℤ))) * (((1/32 : ℝ≥0∞) + lam*B)*D) := by
  intro lam ζ τ A N D hB hn' hn
  let μ := C * (2 : ℝ)^(-(h : ℤ))
  let R (t : NativeUVC3TopDilation) (cut : ℕ) := referenceUV_uvJointMass γ ζ
    (nativeUVC3TopSteinerInputMass L width hL hw t cut h κ A)
  let Braw := max (R top' M') (R top M)
  have hBN : τ*Braw ≤ B := by
    unfold Braw
    rcases le_total (R top' M') (R top M) with ht | ht
    · rw [max_eq_right ht]
      exact hn
    · rw [max_eq_left ht]
      exact hn'
  have hη : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ := by
    simpa only [zpow_natCast] using referenceUV_shellBranchingParameter_eq_scaled C h
  have hraw : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*Braw ≤ 1 := by
    rw [hη, mul_assoc]
    exact (mul_le_mul' le_rfl hBN).trans hB
  obtain ⟨hA, hres, hsum, hlin⟩ := referenceUV_uvReserves_of_small ε hε h hsmall
  have H := nativeUVC3TopScalarShell_difference_summedVariation_le L width hL hw hL₁
    top top' M M' h hh hM hcut hv κ μ A hκ (by unfold μ; positivity) hA
    (by simpa only [zpow_natCast] using hres) (by simpa only [zpow_natCast] using hsum)
    (by simpa only [zpow_natCast] using hlin) hEdge γ ζ Braw 4 j hraw
    (le_max_left _ _) (le_max_right _ _)
  rw [hη] at H
  let W (r : ℕ) (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) :=
    (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr j)) -
      (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j))
  have hW : referenceUV_uvScalarMass L κ γ ζ h W ≤ ((1/32 : ℝ≥0∞) + lam*B)*D := by
    unfold referenceUV_uvScalarMass
    refine (mul_le_mul' (a := τ) (b := τ) le_rfl H).trans ?_
    calc
      _ = ((1/32 : ℝ≥0∞) + lam*(τ*Braw))*D := by
        dsimp only [D, referenceUV_uvJointMass]
        rw [mul_left_comm τ]
        congr 1
        ac_rfl
      _ ≤ _ := mul_le_mul' (add_le_add le_rfl (mul_le_mul' le_rfl hBN)) le_rfl
  have h := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ h ρ hρ _ W hW
  change referenceUV_uvScalarSeries L κ γ W ≤ _ at h
  simpa only [Nat.cast_ofNat, show (2 - 4 : ℤ) = -2 by decide] using h

/-- At any positive order, the full signed cutoff difference is bounded
by its upper difference at the common scale and the sum of signed
increments, each taken on the actual transported coefficient measures. -/
theorem nativeUVC3TopScalarSeries_difference_le_add_shells
    {q : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (M M' lo hi : ℕ) (hle : lo ≤ hi)
    (κ : ℝ) (γ : ℝ≥0∞) (j : Fin q) :
    let D (h r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :=
      nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j)
    let mass := referenceUV_uvScalarSeries (q := q) L κ γ
    mass (D lo) ≤ mass (D hi) +
      ∑ k ∈ Finset.Ico lo hi, mass (fun r χ α => D k r χ α - D (k+1) r χ α) := by
  intro D mass
  induction hi, hle using Nat.le_induction with
  | base => simp
  | succ hi hle ih =>
    have hstep : mass (D hi) ≤ mass (D (hi+1)) +
        mass (fun r χ α => D hi r χ α - D (hi+1) r χ α) := by
      have hs : D hi = fun r χ α =>
          D (hi+1) r χ α + (D hi r χ α - D (hi+1) r χ α) := by
        funext r χ α
        abel
      calc
        mass (D hi) = mass (fun r χ α => D (hi+1) r χ α +
            (D hi r χ α - D (hi+1) r χ α)) := congrArg mass hs
        _ ≤ _ := scalar_series_add_le L κ γ _ _
    rw [Finset.sum_Ico_succ_top hle]
    refine ih.trans ?_
    exact (add_le_add hstep (le_rfl (a := ∑ k ∈ Finset.Ico lo hi,
      mass (fun r χ α => D k r χ α - D (k+1) r χ α)))).trans_eq (by ac_rfl)

/-- In the four-source memory the contribution of every interior shell
is the signed positive-degree difference in that shell times its
absolute scale factor. The common upper-scale difference stays as
the separate boundary term (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopFourSourceMemory_le_of_mass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ k ∈ Finset.Ico h M, ∀ ω,
      (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) (k+1) ω κ z ∂volume) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-((k+1 : ℕ) : ℤ))))
    (γ B : ℝ≥0∞) (j : Fin 4) :
    let lam := ENNReal.ofReal (C/1000)
    let scale (k : ℕ) := referenceUV_uvNormScale k
    let source (k : ℕ) := referenceUV_sourceFugacity ρ k
    let field (k : ℕ) := referenceUV_fermionFugacity ε k
    let N (t : NativeUVC3TopDilation) (cut k : ℕ) := scale k * referenceUV_uvJointMass γ (source k)
      (nativeUVC3TopSteinerInputMass L width hL hw t cut k κ (field k))
    let E (k : ℕ) := scale k * referenceUV_uvJointMass γ (source k)
      (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' k κ (field k))
    let diff (k r : ℕ) (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) :=
      nativeUVC3TopCoefficient L width hL hw top' k M' r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top k M r χ α (.inr j)
    let mass := referenceUV_uvScalarSeries (q := 4) L κ γ
    lam*B ≤ 1 → (∀ k ∈ Finset.Ico h M, N top' M' (k+1) ≤ B ∧ N top M (k+1) ≤ B) →
      mass (diff h) ≤ mass (diff M) + ∑ k ∈ Finset.Ico h M,
        ENNReal.ofReal (ρ⁻¹^4 * (2 : ℝ)^(-2*((k+1 : ℕ) : ℤ))) *
          (((1/32 : ℝ≥0∞) + lam*B)*E (k+1)) := by
  intro lam scale source field N E diff mass hB hn
  refine (nativeUVC3TopScalarSeries_difference_le_add_shells L width hL hw
    top top' M M' h M hh κ γ j).trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
  intro k hk
  have hkM := (Finset.mem_Ico.mp hk).2
  have H := nativeUVC3TopFourSourceIncrement_difference_le_of_mass L width hL hw hL₁
    top top' M M' (k+1) (by omega) (by omega) hcut hv κ ε ρ C hκ hε hρ hC
    hsmall (hEdge k hk) γ B j hB (hn k hk).1 (hn k hk).2
  have heq (r : ℕ) (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) :
      diff k r χ α - diff (k+1) r χ α =
        (nativeUVC3TopCoefficient L width hL hw top' (k+1-1) M' r χ α (.inr j) -
          nativeUVC3TopCoefficient L width hL hw top' (k+1) M' r χ α (.inr j)) -
        (nativeUVC3TopCoefficient L width hL hw top (k+1-1) M r χ α (.inr j) -
          nativeUVC3TopCoefficient L width hL hw top (k+1) M r χ α (.inr j)) := by
    simp only [Nat.add_sub_cancel, diff]
    abel
  simpa only [diff, mass, E, scale, field, source, lam, Nat.add_sub_cancel] using
    (show mass (fun r χ α => diff k r χ α - diff (k+1) r χ α) ≤ _ from by
      simp_rw [heq]
      exact H)

end TiltedIsing.Impl.Reference
