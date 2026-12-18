-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
public import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledGramDifference
import Mathlib.Tactic

/-! # Moving a Taylor leg inside a residual BBF block -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ComplexConjugate InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The difference of two residual shell integrals
uses the same BBF tree and the same residual occurrence slots. All
unmoved slots keep their phase and label. The shifted block still has
unit Gram vectors, and the change costs the largest displacement times
the shell scale and the existing cofactor count. -/
theorem witnessEndpoint_sampledResidualDifference_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hcstar : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ c₁ cΓ cGram : ℝ) (hGram : 0 < cGram)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell j)
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℕ}
    (edges : Finset (ForestPair V)) (black white : Fin q → V)
    (hedges : edges ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q edges.toList.length)
    (left right : Fin q → JetLeg × Q[Γ]) (v : Fin q → ℤ × ℤ)
    (d : ℝ) (hd : 0 ≤ d) (hv : ∀ i, momentumNorm (rgIntegerDisplacement (v i)) ≤ d)
    (U W : JetLeg × Q[Γ] → H)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hW : ∀ r, ‖W r‖ ≤ 1) :
    let s := infraredScale D.shell j
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l r, J l r = ⟪U l, W r⟫_ℂ) →
    let L := max 1 ‖jetAdaptedMomentumInverse D‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    let k := C * (2 * L) ^ 4 / cGram
    let moved i := ((left i).1, (left i).2 + (v i : Q[Γ]))
    let χ i := τ (infraredLabelFlavor (left i).1.1) (v i)
    let M : Matrix (Fin q) (Fin q) ℂ := fun i k => J (left i) (right k)
    let M' : Matrix (Fin q) (Fin q) ℂ := fun i k => (χ i)⁻¹ * J (moved i) (right k)
    let R (A : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix edges black white A t h).det
    ‖R M' - R M‖ ≤ ((q - edges.toList.length : ℕ) : ℝ) ^ 2 * (k * (2 * L * s * d)) := by
  intro s J hJ L C k moved χ M M' R
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (by positivity) S.line_pos.le
  have hentry (i i' : Fin q) : ‖M' i i' - M i i'‖ ≤ k * (2 * L * s * d) := by
    let l := left i
    let r := right i'
    let w := infraredLabelFlavor l.1.1
    let a := cGram * s * s ^ (l.1.2.order + r.1.2.order)
    have ha : 0 < a := by dsimp only [a]; positivity
    change ‖(χ i)⁻¹ * J (l.1, l.2 + (v i : Q[Γ])) r - J l r‖ ≤ _
    by_cases hc : l.1.1.val % 2 = 0 ∧ r.1.1.val % 2 = 1 ∧ w = infraredLabelFlavor r.1.1
    · let G := finiteVolumeJetGaugeShell Γ (τ w) (g w) w l.1.2 r.1.2
      have hj (x : Q[Γ]) : J (l.1, x) r = (a : ℂ)⁻¹ * G (x - r.2) := by
        change (ite _ _ _ : ℂ) = _
        rw [ite_eq_left hc]
      rw [hj, hj, add_sub_right_comm]
      have he : (χ i)⁻¹ * ((a : ℂ)⁻¹ * G (l.2 - r.2 + (v i : Q[Γ]))) -
          (a : ℂ)⁻¹ * G (l.2 - r.2) =
          (a : ℂ)⁻¹ * ((τ w (v i))⁻¹ * G (l.2 - r.2 + (v i : Q[Γ])) - G (l.2 - r.2)) := by
        dsimp only [χ, w, l]
        ring
      rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hraw := witnessEndpoint_sampledGramEntryDifference_le Γ P B b N cstar hB hb hN hcstar
        hupper hlower (τ w) (hτ w) D j κ c₁ cΓ g hm hg hstop w l.1.2 r.1.2 (l.2 - r.2) (v i)
      have hpow : l.1.2.order + r.1.2.order ≤ 4 :=
        add_le_add l.1.2.property r.1.2.property
      let n := l.1.2.order + r.1.2.order
      calc
        _ ≤ a⁻¹ * (C * s * (2 * L * s) ^ n * (2 * L * s * momentumNorm (rgIntegerDisplacement (v i)))) :=
          mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr ha.le)
        _ = (C * (2 * L) ^ n / cGram) * (2 * L * s * momentumNorm (rgIntegerDisplacement (v i))) := by
          dsimp only [a, n]
          rw [mul_pow]
          field_simp
        _ ≤ _ := by
          have hp := pow_le_pow_right₀ (show 1 ≤ 2 * L by linarith) hpow
          apply mul_le_mul
          · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hGram.le
          · exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
          · exact mul_nonneg (by positivity) (momentumNorm_nonneg _)
          · exact div_nonneg (mul_nonneg hC (by positivity)) hGram.le
    · have hj (x : Q[Γ]) : J (l.1, x) r = 0 := by
        change (ite _ _ _ : ℂ) = _
        rw [ite_eq_right hc]
      simp only [hj, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg hC (by positivity)) hGram.le) (by positivity)
  let A i := U (left i)
  let A' i := χ i • U (moved i)
  let E i := W (right i)
  have hχ (i : Fin q) : ‖χ i‖ = 1 := hτ _ _
  have hconj (i : Fin q) : conj (χ i) = (χ i)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hχ i]
    simp
  have hA' (i : Fin q) : ‖A' i‖ ≤ 1 := by
    rw [show A' i = χ i • U (moved i) from rfl, norm_smul, hχ, one_mul]
    exact hU _
  have hM (i i' : Fin q) : M i i' = ⟪A i, E i'⟫_ℂ := hJ _ _
  have hM' (i i' : Fin q) : M' i i' = ⟪A' i, E i'⟫_ℂ := by
    change (χ i)⁻¹ * J (moved i) (right i') = ⟪χ i • U (moved i), W (right i')⟫_ℂ
    rw [inner_smul_left, hconj, hJ]
  have hdiff i i' := hentry (contractionResidualBlack h i) (contractionResidualWhite h i')
  simp only [hM, hM'] at hdiff
  have hresult := wickResidualIntegral_sub_le edges black white hedges h A E A' E
    (fun i => hU (left i)) (fun i => hW (right i)) hA' (fun i => hW (right i))
    (k * (2 * L * s * d)) hdiff
  simpa only [R, funext fun i => funext (hM i), funext fun i => funext (hM' i)] using hresult

end TiltedIsing.Impl.Transfer
