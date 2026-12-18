-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedHalfScale
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearSplit
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearPosition
import Mathlib.Tactic

/-! # Both mark orders in the physical half-scale contraction -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

private theorem summable_mul_of_uniform_norm {X : Type*} {K T : X → ℂ} {B : ℝ}
    (hK : Summable K) (hT : ∀ x, ‖T x‖ ≤ B) : Summable (fun x => K x * T x) := by
  have hMajorant : Summable (fun x => ‖K x‖ * B) := hK.norm.mul_right B
  have hLe (x : X) : ‖K x * T x‖ ≤ ‖K x‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hT x) (norm_nonneg _)
  exact (hMajorant.of_nonneg_of_le (fun x => norm_nonneg (K x * T x)) hLe).of_norm

private theorem finite_tested_sum_add {A X : Type*} [Fintype A] (K L T : A → X → ℂ)
    (hK : ∀ a, Summable (fun x => K a x * T a x))
    (hL : ∀ a, Summable (fun x => L a x * T a x)) :
    (∑ a, ∑' x, (K + L) a x * T a x) =
      (∑ a, ∑' x, K a x * T a x) + ∑ a, ∑' x, L a x * T a x := by
  simp only [Pi.add_apply, add_mul, (hK _).tsum_add (hL _), Finset.sum_add_distrib]

set_option backward.isDefEq.respectTransparency false in
/-- The complete mixed-color zero-jet subtraction admits a low-field
representative on the half scale. The two ordered representatives add,
and the absolute mass increases by at most their sum. All input
assignments come from the same physical color datum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMixedBilinear_halfScale_of_rows (D : AdaptedInfraredCutoffData) :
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
    let F := jetKernelOneStepAlternatingContraction a g.value
      (Function.update (sourceRGRawMaskedInput a d.mask U) root
        (sourceRGRawMixedBilinearWord d root order U))
    ∃ raw : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (let out (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
         (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
           (s / 2) ^ jetWordOrder u.1 *
           ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ / (n.factorial : ℝ)
       Summable out ∧
         (∑' u, out u) ≤ (8 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
           (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
           (contractedBound * N root + sampledBound * N root)) ∧
      ∀ {Rφ : ℝ} (φ : JetLowFamily Rφ n), Rφ ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ i α, ∀ᵐ k ∂(φ i α).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        (((r + 1).factorial : ℂ)⁻¹ *
          (∑ α : Fin n → JetLeg, ∑' x,
            F α x * ∏ i, φ.jetValue i (α i) (x i)) =
          ∑ α : Fin n → JetLeg, ∑' x, raw α x * ∏ i, φ.jetValue i (α i) (x i)) ∧
        ∀ α, Summable (fun x => raw α x * ∏ i, φ.jetValue i (α i) (x i)) := by
  classical
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hStep⟩ := sourceRGOrderedBilinear_halfScale_of_rows D
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro j κ c₁ cΓ C b ρ g s hs₁ S hC hb hρ hκ R L hR hL hRL hD r hr d root hn
    pivot order U N ζ hInputs a q n Z H Y g' hrow count contractedBound sampledBound F
  let rev := (Equiv.swap 0 1).trans order
  obtain ⟨W₀, hM₀, hT₀⟩ := hStep j hs₁ S hC hb hρ hκ hR hL hRL hD hr d root hn
    pivot order U N ζ hInputs hrow
  obtain ⟨W₁, hM₁, hT₁⟩ := hStep j hs₁ S hC hb hρ hκ hR hL hRL hD hr d root hn
    pivot rev U N ζ hInputs hrow
  refine ⟨W₀ + W₁, ?_, ?_⟩
  · let X := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    let w (u : X) := (ρ * Real.sqrt (s / 2)) ^ n *
      (4 * sourceAnchoredAreaWeight κ s 0 u.2) * (s / 2) ^ jetWordOrder u.1
    let m (W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) (u : X) :=
      w u * ‖sourceRGRawNormalize ζ (sourceRGRawSector W) n u.1 u.2‖ / (n.factorial : ℝ)
    let B := (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
      (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
      (contractedBound * N root + sampledBound * N root)
    have h₀ : Summable (m W₀) ∧ (∑' u, m W₀ u) ≤ B := hM₀
    have h₁ : Summable (m W₁) ∧ (∑' u, m W₁ u) ≤ B := hM₁
    have hle (u : X) : m (W₀ + W₁) u ≤ m W₀ u + m W₁ u := by
      have hw : 0 ≤ w u := by
        have hs := S.scale_pos.le
        unfold w sourceAnchoredAreaWeight jetPositionWeight
        positivity
      simp only [m, sourceRGRawNormalize, sourceRGRawSector, dite_eq_left True.intro, Pi.add_apply]
      rw [← add_div, ← mul_add, mul_add (ζ⁻¹ ^ (n / 2))]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw) (by positivity)
    have hs := (h₀.1.add h₁.1).of_nonneg_of_le
      (fun u => by
        have hs := S.scale_pos.le
        unfold m w sourceAnchoredAreaWeight jetPositionWeight
        positivity) hle
    refine ⟨hs, ?_⟩
    calc
      (∑' u, m (W₀ + W₁) u) ≤ ∑' u, (m W₀ u + m W₁ u) :=
        hs.tsum_le_tsum hle (h₀.1.add h₁.1)
      _ ≤ B + B := by
        rw [h₀.1.tsum_add h₁.1]
        exact add_le_add h₀.2 h₁.2
      _ = _ := by dsimp only [B]; ring
  · intro Rφ φ hRφ hInv hSpect
    let P (v : Fin 2 ≃ Fin (a.words root).length) := jetKernelOneStepAlternatingContraction
      (q := q) (n := n) a g.value (sourceRGRawLocalizedBilinearInput d root v U)
    let T (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := ∏ i, φ.jetValue i (α i) (x i)
    let pair (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) : ℂ :=
      ∑ α : Fin n → JetLeg, ∑' x, K α x * T α x
    have hPos (v : Fin 2 ≃ Fin (a.words root).length) (α : Fin n → JetLeg) :=
      d.localizedBilinearPosition_summable_of_centeredInputs
        g S hs₁ root v U pivot hb.le hInputs α
    have hF : F = P order + P rev := by
      funext α x
      exact sourceRGRawLocalizedBilinear_contraction_split_of_summable g d root order U α x
        (fun π => (hPos order α).1 (α ∘ π) (x ∘ π))
        (fun π => (hPos rev α).1 (α ∘ π) (x ∘ π))
    have hP (v : Fin 2 ≃ Fin (a.words root).length) (α : Fin n → JetLeg) :
        Summable (fun x => P v α x * T α x) := by
      let B := ∏ i, ∫ k, ‖((φ i (α i).1).jet (α i).2).density k‖
        ∂((φ i (α i).1).jet (α i).2).spectralMeasure
      have htest (x : Fin n → ℤ × ℤ) : ‖T α x‖ ≤ B := by
        unfold T
        rw [norm_prod]
        dsimp only [B]
        gcongr with i _
        exact JetLowFunction.norm_value_le _ _
      have hp : Summable (P v α) := (hPos v α).2
      exact summable_mul_of_uniform_norm hp htest
    have hpairAdd (K L : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
        (hK : ∀ α, Summable (fun x => K α x * T α x))
        (hL : ∀ α, Summable (fun x => L α x * T α x)) :
        pair (K + L) = pair K + pair L := by
      exact finite_tested_sum_add K L T hK hL
    obtain ⟨he₀, hs₀⟩ := hT₀ φ hRφ hInv hSpect
    obtain ⟨he₁, hs₁'⟩ := hT₁ φ hRφ hInv hSpect
    let c : ℂ := ((r + 1).factorial : ℂ)⁻¹
    have he₀' : c * pair (P order) = pair W₀ := he₀
    have he₁' : c * pair (P rev) = pair W₁ := he₁
    refine ⟨?_, fun α => ((hs₀ α).add (hs₁' α)).congr (fun x => (add_mul _ _ _).symm)⟩
    change c * pair F = pair (W₀ + W₁)
    rw [hF, hpairAdd _ _ (hP order) (hP rev), mul_add, he₀', he₁',
      hpairAdd W₀ W₁ hs₀ hs₁']

end TiltedIsing.Impl.RG
