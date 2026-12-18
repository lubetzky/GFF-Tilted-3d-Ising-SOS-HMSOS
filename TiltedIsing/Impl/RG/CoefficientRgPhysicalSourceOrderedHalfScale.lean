-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedContractedHalfScale
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedRetainedHalfScale
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearPosition
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedAlternatingSummable
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedSectors
import Mathlib.Tactic

/-! # Half-scale bound on the physical ordered marked bilinear -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- For each ordered branching datum, the localized bilinear contraction
admits a representative on the adapted low fields with the anchored
half-scale mass bound. The arity factorial is included in the
representative. The same estimate applies to either order of the marked
slots, with the same constants at this chart (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrderedBilinear_halfScale_of_rows (D : AdaptedInfraredCutoffData) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) {κ c₁ cΓ C b ρ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
    let s := infraredScale D.shell j
    ∀ (_hs₁ : s ≤ 1),
    ∀ (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    (hρ : 0 ≤ ρ) (hκ : κ ≤ κ₀) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hRL : R ≤ L * s) (hD : S.HasDisplacementBound R)
    {r : ℕ} (_hr : 0 < r) (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (_hn : 2 ≤ d.external)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (order : Fin 2 ≃ Fin (d.family.words root).length),
    ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) (ζ : ℂ),
    CoefficientRgCenteredColorInputs d root pivot κ s b U N →
    let a := d.family
    let q := d.pairs
    let n := d.external
    let _Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    let g' := sourceRGRescaledPairing g s
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let contractedBound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    let sampledBound := count * ((cΓ * s) ^ (q - r) * (Csample * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (c₁ * s) ^ r))
    let F := jetKernelOneStepNormalizedContraction a g.value
      (sourceRGRawLocalizedBilinearInput d root order U)
    ∃ raw : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (let out (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
         (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
           (s / 2) ^ jetWordOrder u.1 *
           ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ / (n.factorial : ℝ)
       Summable out ∧
         (∑' u, out u) ≤ (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
           (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
           (contractedBound * N root + sampledBound * N root)) ∧
      ∀ {Rφ : ℝ} (φ : JetLowFamily Rφ n), Rφ ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ i α, ∀ᵐ k ∂(φ i α).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        (((r + 1).factorial : ℂ)⁻¹ *
          (∑ α : Fin n → JetLeg, ∑' x,
            jetKernelOneStepAlternating F α x * ∏ i, φ.jetValue i (α i) (x i)) =
          ∑ α : Fin n → JetLeg, ∑' x, raw α x * ∏ i, φ.jetValue i (α i) (x i)) ∧
        ∀ α, Summable (fun x => raw α x * ∏ i, φ.jetValue i (α i) (x i)) := by
  classical
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hRetained⟩ :=
    sourceRGOrderedRetainedDatum_halfScale_of_rows D
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro j κ c₁ cΓ C b ρ g s hs₁ S hC hb hρ hκ R L hR hL hRL hD r hr d root hn
    pivot order U N ζ hInputs a q n Z H Y g' hrow count contractedBound sampledBound F
  let A : ℝ := (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
    (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ)))
  have hord (v : Fin (r + 1)) (hv : v ∈ Finset.univ.erase root) : 0 ≤ N v := by
    have hm := (hInputs.ordinaryMass v (Finset.ne_of_mem_erase hv)).2
    dsimp only at hm
    refine (tsum_nonneg ?_).trans hm
    intro y
    unfold jetPositionWeight
    positivity
  have hnroot : 0 ≤ N root := by
    have hm := hInputs.markedMass.2
    dsimp only at hm
    refine (tsum_nonneg ?_).trans hm
    intro y
    unfold jetPositionWeight
    positivity
  have hA : 0 ≤ A := by positivity
  have hsample : 0 ≤ sampledBound * N root := by
    have hc₁ := S.line_pos.le
    have hcΓ := S.gram_pos.le
    have hs := S.scale_pos.le
    have hp := Finset.prod_nonneg hord
    dsimp only [sampledBound]
    positivity
  have hcontract : 0 ≤ contractedBound * N root := by
    have hc₁ := S.line_pos.le
    have hcΓ := S.gram_pos.le
    have hs := S.scale_pos.le
    have hp := Finset.prod_nonneg hord
    dsimp only [contractedBound]
    positivity
  let pair {Rφ : ℝ} (φ : JetLowFamily Rφ n)
      (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) : ℂ :=
    ∑ α : Fin n → JetLeg, ∑' x : Fin n → ℤ × ℤ, K α x * ∏ i, φ.jetValue i (α i) (x i)
  have hpairScale {Rφ : ℝ} (φ : JetLowFamily Rφ n)
      (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) (c : ℂ) :
      pair φ (fun α x => c * K α x) = c * pair φ K := by
    simp_rw [pair, mul_assoc, tsum_mul_left, ← Finset.mul_sum]
  rcases d.localizedBilinear_sectors_of_branching g hr root order U with
    hzero | ⟨i, l, hf, hl⟩ | ⟨contracted, slot, hcontracted, hslot, hpair⟩
  · refine ⟨fun _ _ => 0, ?_, ?_⟩
    · have hbound : 0 ≤ A * (contractedBound * N root + sampledBound * N root) :=
        mul_nonneg hA (add_nonneg hcontract hsample)
      simpa [sourceRGRawNormalize, sourceRGRawSector, A] using
        And.intro (summable_zero : Summable (fun _ : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) => (0 : ℝ)))
          hbound
    · intro _ φ _ _ _
      have hF (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : F α x = 0 := hzero α x
      have hz (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
          jetKernelOneStepAlternating F α x = 0 := by
        simp only [jetKernelOneStepAlternating, hF, mul_zero, Finset.sum_const_zero]
      constructor
      · simp only [hz, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
      · intro α
        simpa only [zero_mul] using (summable_zero : Summable (fun _ : Fin n → ℤ × ℤ => (0 : ℂ)))
  · refine ⟨fun α x => ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepAlternating F α x, ?_, ?_⟩
    · obtain ⟨hsum, hbound⟩ := d.localizedBilinear_contractedHalfScale_of_rows
        S hs₁ hC hb hρ hR hL hRL hD root pivot order i l hf hl U N ζ hInputs hrow
      exact ⟨hsum, hbound.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hsample) hA)⟩
    · intro _ φ _ _ _
      refine ⟨(hpairScale φ (jetKernelOneStepAlternating F) ((r + 1).factorial : ℂ)⁻¹).symm, ?_⟩
      intro α
      let B := ∏ i, ∫ k, ‖((φ i (α i).1).jet (α i).2).density k‖
        ∂((φ i (α i).1).jet (α i).2).spectralMeasure
      have htest (x : Fin n → ℤ × ℤ) : ‖∏ i, φ.jetValue i (α i) (x i)‖ ≤ B := by
        rw [norm_prod]
        dsimp only [B]
        gcongr with i _
        exact JetLowFunction.norm_value_le _ _
      have hbnd := (d.localizedBilinearPosition_summable_of_centeredInputs
        g S hs₁ root order U pivot hb.le hInputs α).2.norm.mul_right B
      apply Summable.of_norm
      apply ((hbnd.mul_left ‖(((r + 1).factorial : ℂ)⁻¹)‖).of_nonneg_of_le (fun _ => norm_nonneg _))
      intro x
      simp only [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (htest x) (norm_nonneg _)) (norm_nonneg _)
  · obtain ⟨W, hMass, hTest⟩ := hRetained j hs₁ S hC hb hρ hκ hR hL hRL hD d root pivot
      order contracted slot hcontracted hslot hpair U N ζ hInputs hrow
    let cR : ℝ := ((r + 1).factorial : ℝ)⁻¹ *
        (n.factorial : ℝ) / (∏ v, ((a.words v).length.factorial : ℝ))
    refine ⟨fun α x => ((s ^ 2 : ℝ) : ℂ) * ((cR : ℂ) * jetKernelOneStepAlternating W α x),
      hMass, ?_⟩
    intro Rφ φ hRφ hInv hSpect
    have heq := sourceRGAlternatingPairing_eq_smul_of_adaptedRetained hn D j slot F W
      (jetKernelOneStepDatumNormalization (q := q) (n := n) a * (s : ℂ) ^ 2) φ hSpect
      (fun α ψ hψ => hTest α ψ hRφ hInv hψ)
    let c : ℂ := ((r + 1).factorial : ℂ)⁻¹
    refine ⟨?_, ?_⟩
    · change c * pair φ (jetKernelOneStepAlternating F) =
        pair φ (fun α x => ((s ^ 2 : ℝ) : ℂ) * ((cR : ℂ) * jetKernelOneStepAlternating W α x))
      have hp : pair φ (jetKernelOneStepAlternating F) =
          (jetKernelOneStepDatumNormalization (q := q) (n := n) a * (s : ℂ) ^ 2) *
            pair φ (jetKernelOneStepAlternating W) := heq
      rw [hp, hpairScale, hpairScale]
      simp only [c, cR, jetKernelOneStepDatumNormalization, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_prod,
        div_eq_mul_inv]
      ac_rfl
    · intro α
      have hW := sourceRGAlternatingPairing_summable_of_ordered W φ (fun π γ =>
        (hTest γ (fun i => φ (π i) (γ i).1) hRφ hInv (hSpect (π slot) (γ slot).1)).2.1) α
      exact ((hW.mul_left (cR : ℂ)).mul_left ((s ^ 2 : ℝ) : ℂ)).congr fun x => by ring

end TiltedIsing.Impl.RG
