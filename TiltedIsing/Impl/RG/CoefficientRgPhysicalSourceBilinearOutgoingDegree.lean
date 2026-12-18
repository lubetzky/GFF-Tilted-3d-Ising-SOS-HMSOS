-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedBilinearOutgoing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCanonicalColorMass
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # Outgoing physical bilinear at complete and retained degrees -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The part of the outgoing bilinear majorant common to all colors and
occurrence selections at fixed complete and retained degrees. -/
@[expose] noncomputable def sourceRGBilinearOutgoingSelectionFactor {r : ℕ}
    (d e : Fin (r + 1) → ℕ) (s L c₁ cΓ C b : ℝ) : ℝ :=
  let q := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
  (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
    ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) * (max C c₁ * s) ^ r)) /
    ∏ i, ((d i + 2).factorial : ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- At fixed complete and retained degrees, choose signed physical
representatives for every color and occurrence selection. Their outgoing
masses are summable. Summing those masses charges only the number of
occurrence selections and the unrestricted child masses on the actual
causal shell (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_physicalBilinear_outgoingDegree_of_causal
    (D : AdaptedInfraredCutoffData) (hcut : (D.shell.dStar : ℝ) ≤ 1) :
    ∃ ε κ c₁ cΓ C L Cmoment : ℝ,
      0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧ 0 < L ∧ 0 < Cmoment ∧
    ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
    ∀ (j : ℕ) {b ρ : ℝ}, 0 < b → b ≤ 1 → 0 ≤ ρ →
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    ∀ {r : ℕ} (_hr : 0 < r) (d e : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (hd : d root = 0) (k : ℕ) (_he : ∑ i, e i = 2 * k + 2)
    (pivot : (i : Fin (r + 1)) → Fin (d i + 2)) (U : Fin (r + 1) → SourceRGRawKernel),
    (∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖) →
    let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (U i)
    (∀ i, Summable (mass i)) →
    let Sel := JetKernelOneStepSelections (fun i => d i + 2) e
    let datum (S : Sel) (c : JetKernelOneStepColorFiber d e S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
    let order (S : Sel) (c : JetKernelOneStepColorFiber d e S) :
        Fin 2 ≃ Fin ((datum S c).family.words root).length :=
      finCongr ((by rw [hd, zero_add] : d root + 2 = 2).symm.trans ((datum S c).length root).symm)
    let n := 2 * k + 2
    let X := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    ∃ raw : (S : Sel) → (c : JetKernelOneStepColorFiber d e S) →
        (Fin (datum S c).external → JetLeg) → (Fin (datum S c).external → ℤ × ℤ) → ℂ,
      (∀ (localJet : (S : Sel) → JetKernelOneStepColorFiber d e S → X → ℂ),
        (∀ S c u, localJet S c u ≠ 0 → k + jetWordOrder u.1 = 0 ∧ u.2 = 0) →
        let out (S : Sel) (c : JetKernelOneStepColorFiber d e S) (u : X) :=
          sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) ⟨k, u⟩ *
            ‖sourceRGRawNormalize ζ (sourceRGRawSector (raw S c)) n u.1 u.2 - localJet S c u‖
        (∀ S c, Summable (out S c)) ∧
        (∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, ∑' u, out S c u) ≤
          (Cmoment * (s / 2)) *
          (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
          ((r + 1).factorial : ℝ)⁻¹ *
          ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
            sourceRGBilinearOutgoingSelectionFactor d e s L c₁ cΓ C b * ∏ i, ∑' u, mass i u)) ∧
      (∀ (S : Sel) (c : JetKernelOneStepColorFiber d e S),
        let z := datum S c
        let F := jetKernelOneStepAlternatingContraction z.family g.value
          (Function.update (sourceRGRawMaskedInput z.family z.mask U) root
            (sourceRGRawPhysicalBilinearWord z root (order S c) U))
        ∀ {Rφ : ℝ} (φ : JetLowFamily Rφ z.external), Rφ ≤ Real.pi →
          ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
          (∀ i α, ∀ᵐ p ∂(φ i α).spectralMeasure, p ∈ jetAdaptedLowRegion D j) →
          (((r + 1).factorial : ℂ)⁻¹ *
            (∑ α : Fin z.external → JetLeg, ∑' x, F α x * ∏ i, φ.jetValue i (α i) (x i)) =
            ∑ α : Fin z.external → JetLeg, ∑' x, raw S c α x * ∏ i, φ.jetValue i (α i) (x i)) ∧
          ∀ α, Summable (fun x => raw S c α x * ∏ i, φ.jetValue i (α i) (x i))) := by
  obtain ⟨ε, κ, c₁, cΓ, C, Csample, Cmoment, hε, hκ, h₁, hΓ, hC, hsample, hmoment, hstep⟩ :=
    matchedBulkFlow_physicalBilinear_outgoingRemainder_of_causal D hcut
  let L₀ := max 1 (2 * ‖jetAdaptedMomentumInverse D‖)
  let L := 2 * L₀ + 1 / 2 + Csample / 2 + 1 / 8
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨ε, κ, c₁, cΓ, C, L, Cmoment, hε, hκ, h₁, hΓ, hC, hL, hmoment, ?_⟩
  intro κFlow ρFlow K O hflow hnorm hsmall j b ρ hb hb₁ hρ s ζ g r hr d e root hd k he
    pivot U hU mass hmass Sel datum order n X
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let N (S : Sel) (c : JetKernelOneStepColorFiber d e S) i :=
    ∑' u, if jetKernelOneStepWordColorMask (c.val i) (fun t => (u t).1) then mass i u else 0
  have hN (S : Sel) (c : JetKernelOneStepColorFiber d e S) i : 0 ≤ N S c i := by
    apply tsum_nonneg
    intro u
    dsimp only [mass, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have inputs (S : Sel) := sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pivot
    κ s b U hU hmass
  choose raw hOut hTest using fun (S : Sel) (c : JetKernelOneStepColorFiber d e S) =>
    hstep O hflow hnorm hsmall j hb hρ hr (datum S c) root k
      ((datum S c).external_eq.trans he)
      (fun i => Fin.cast ((datum S c).length i).symm (pivot i)) (order S c)
      U (N S c) (hN S c) ((inputs S).1 c)
  refine ⟨raw, ?_, fun S c => hTest S c⟩
  intro localJet hlocal out
  refine ⟨fun S c => (hOut S c (localJet S c) (hlocal S c)).1, ?_⟩
  let W := (Cmoment * (s / 2)) *
    (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
    ((r + 1).factorial : ℝ)⁻¹
  let T := sourceRGBilinearOutgoingSelectionFactor d e s L c₁ cΓ C b
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hT : 0 ≤ T := by dsimp only [T, sourceRGBilinearOutgoingSelectionFactor]; positivity
  have hfactor (S : Sel) (c : JetKernelOneStepColorFiber d e S) :
      sourceRGLocalizedDatumBound (datum S c) s (2 * L₀ + 1 / 2 + Csample / 2 + b ^ 2 / 8)
        c₁ cΓ C b (N S c) ≤ T * ∏ i, N S c i := by
    let z := datum S c
    have hdegree : (∑ i, (d i + 2)) = z.pairs + z.pairs + z.external := z.total_degree
    have hq : z.pairs = ((∑ i, (d i + 2)) - ∑ i, e i) / 2 := by
      rw [show z.external = ∑ i, e i from z.external_eq] at hdegree
      omega
    have hd' : z.degree = d := rfl
    have he' : z.retained = e := rfl
    unfold sourceRGLocalizedDatumBound T sourceRGBilinearOutgoingSelectionFactor
    dsimp only
    rw [renormalizedExternalExtractionCost_eq_one, one_mul]
    change _ / (∏ i, ((z.degree i + 2).factorial : ℝ)) ≤ _
    rw [hd', he', hq, div_mul_eq_mul_div]
    have hmax : 0 ≤ max C c₁ := h₁.le.trans (le_max_right _ _)
    have hprod : 0 ≤ ∏ i, N S c i := Finset.prod_nonneg fun i _ => hN S c i
    have hL' : 2 * L₀ + 1 / 2 + Csample / 2 + b ^ 2 / 8 ≤ L := by
      dsimp only [L]
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb₁)]
    apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    calc
      _ ≤ (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
          ((cΓ * s) ^ ((((∑ i, (d i + 2)) - ∑ i, e i) / 2) - r) *
            ((4 * L + 2) * (2 / b ^ 2) * (∏ i, N S c i) * (max C c₁ * s) ^ r)) := by
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, W * (T * ∏ i, N S c i) := by
      refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun c _ => ?_
      have hout := (hOut S c (localJet S c) (hlocal S c)).2
      let F := (Cmoment * (s / 2)) *
        (4 * (ρ * Real.sqrt (s / 2)) ^ (datum S c).external *
          ‖ζ⁻¹‖ ^ ((datum S c).external / 2)) *
        ((r + 1).factorial : ℝ)⁻¹
      have hf : F = W := by
        dsimp only [F, W]
        rw [show (datum S c).external = n from (datum S c).external_eq.trans he]
      change _ ≤ F * _ at hout
      rw [hf] at hout
      exact hout.trans (mul_le_mul_of_nonneg_left (hfactor S c) hW)
    _ ≤ ∑ _ : Sel, W * (T * ∏ i, ∑' u, mass i u) := by
      apply Finset.sum_le_sum
      intro S _
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inputs S).2 hT) hW
    _ = _ := by
      simp only [Sel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        jetKernelOneStepSelections_card]
      push_cast
      dsimp only [W, T]
      ring

end TiltedIsing.Impl.RG
