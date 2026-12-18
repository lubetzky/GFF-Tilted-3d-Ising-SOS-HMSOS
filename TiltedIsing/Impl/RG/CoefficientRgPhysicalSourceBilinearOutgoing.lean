-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearHalfScale
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOutgoingRemainder
import Mathlib.Tactic

/-! # The physical bilinear subtraction in the outgoing remainder norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- The representative of the actual subtracted marked bilinear gives
the same action on adapted low fields and controls the outgoing
anchored remainder after any local jet at the source is subtracted.
The bound charges the first moment to the gap between the two scales
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGPhysicalBilinear_outgoingRemainder_of_rows (D : AdaptedInfraredCutoffData) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ {κr κa : ℝ}, 0 ≤ κr → 0 < κr + κa →
    ∃ Cmoment : ℝ, 0 < Cmoment ∧ ∀ (j : ℕ) {c₁ cΓ C b ρ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
    let κ := κr + κa
    let s := infraredScale D.shell j
    ∀ (_hs₁ : s ≤ 1),
    ∀ (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    (hρ : 0 ≤ ρ) (hκ : κ ≤ κ₀) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hRL : R ≤ L * s) (hD : S.HasDisplacementBound R)
    {r : ℕ} (_hr : 0 < r) (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (k : ℕ) (degree : d.external = 2 * k + 2)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (order : Fin 2 ≃ Fin (d.family.words root).length),
    ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) (ζ : ℂ),
    (∀ i, 0 ≤ N i) →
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
    let jetBound := count * ((Real.sqrt (cΓ * s)) ^ (2 * (q - r)) *
      (∏ i, N i) * (c₁ * s) ^ r)
    let F := jetKernelOneStepAlternatingContraction a g.value
      (Function.update (sourceRGRawMaskedInput a d.mask U) root
        (sourceRGRawPhysicalBilinearWord d root order U))
    ∃ raw : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (let n' := 2 * k + 2
       let X := (Fin n' → JetLeg) × (Fin n' → ℤ × ℤ)
       ∀ (localJet : X → ℂ),
         (∀ u, localJet u ≠ 0 → k + jetWordOrder u.1 = 0 ∧ u.2 = 0) →
         let out (u : X) := sourceRGRawAnchoredRemainderWeight κr κa ρ (s / 2) ⟨k, u⟩ *
           ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n' u.1 u.2 - localJet u‖
         Summable out ∧
           (∑' u, out u) ≤ (Cmoment * (s / 2)) *
             ((4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
               (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
               (2 * (contractedBound * N root + sampledBound * N root) + jetBound))) ∧
      ∀ {Rφ : ℝ} (φ : JetLowFamily Rφ n), Rφ ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ i α, ∀ᵐ k ∂(φ i α).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        (((r + 1).factorial : ℂ)⁻¹ *
          (∑ α : Fin n → JetLeg, ∑' x,
            F α x * ∏ i, φ.jetValue i (α i) (x i)) =
          ∑ α : Fin n → JetLeg, ∑' x, raw α x * ∏ i, φ.jetValue i (α i) (x i)) ∧
        ∀ α, Summable (fun x => raw α x * ∏ i, φ.jetValue i (α i) (x i)) := by
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hStep⟩ := sourceRGPhysicalBilinear_halfScale_of_rows D
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro κr κa hκr hκ
  obtain ⟨Cmoment, hCmoment, hMoment⟩ := sourceRGOutgoingRemainder_le_of_spatialReserve hκr hκ
  refine ⟨Cmoment, hCmoment, ?_⟩
  intro j c₁ cΓ C b ρ g κ s hs₁ S hC hb hρ hκ₀' R L hR hL hRL hD r hr d root k degree
    pivot order U N ζ hN hInputs a q n Z H Y g' hrow count contractedBound sampledBound jetBound F
  have hn : 2 ≤ d.external := by rw [degree]; omega
  obtain ⟨raw, hMass, hTest⟩ := hStep j hs₁ S hC hb hρ hκ₀' hR hL hRL hD hr d root hn
    pivot order U N ζ hN hInputs hrow
  refine ⟨raw, ?_, hTest⟩
  intro n' X localJet hlocal out
  let K := sourceRGRawNormalize ζ (sourceRGRawSector raw)
  let mass (m : ℕ) (u : (Fin m → JetLeg) × (Fin m → ℤ × ℤ)) :=
    (ρ * Real.sqrt (s / 2)) ^ m * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
      (s / 2) ^ jetWordOrder u.1 * ‖K m u.1 u.2‖ / (m.factorial : ℝ)
  let B := (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
    (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
    (2 * (contractedBound * N root + sampledBound * N root) + jetBound)
  let P (m : ℕ) : Prop := Summable (mass m) ∧ (∑' u, mass m u) ≤ B
  have h' : P n' := Eq.mp (congrArg P degree) hMass
  obtain ⟨hout, hle⟩ := hMoment hρ S.scale_pos k (fun u => K n' u.1 u.2) localJet hlocal h'.1
  exact ⟨hout, hle.trans (mul_le_mul_of_nonneg_left h'.2 (by
    have hs := S.scale_pos.le
    positivity))⟩

end TiltedIsing.Impl.RG
