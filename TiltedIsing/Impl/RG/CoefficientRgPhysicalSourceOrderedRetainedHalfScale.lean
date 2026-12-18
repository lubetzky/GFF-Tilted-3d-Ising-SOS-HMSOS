-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHalfScaleCumulant
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedRepresentative
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAlternatingRepresentative
import Mathlib.Tactic

/-! # Physical half-scale representative when a marked leg is retained -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- In the one-retained sector the same half-scale representative and its
norm bound apply to the physical ordered contraction on the adapted low
fields. The representative may spread the retained position, so the
identification is on the retained tests (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrderedRetainedDatum_halfScale_of_rows (D : AdaptedInfraredCutoffData) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) {κ c₁ cΓ C b ρ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
    let s := infraredScale D.shell j
    ∀ (_hs₁ : s ≤ 1),
    ∀ (S : JetKernelTreeShellControl g κ s c₁ cΓ) (_hC : 0 ≤ C) (_hb : 0 < b)
    (_hρ : 0 ≤ ρ) (_hκ : κ ≤ κ₀) {R L : ℝ} (_hR : 0 ≤ R) (_hL : 0 ≤ L)
    (_hRL : R ≤ L * s) (_hD : S.HasDisplacementBound R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (contracted : Fin (d.pairs + d.pairs + d.external)) (slot : Fin d.external),
    d.family.owner contracted = root →
    d.family.owner (sourceRetainedBlock d.pairs d.external slot) = root →
    (∃ i : Fin d.pairs,
      ((d.family.words root).get (order 0) = sourceBlackBlock d.pairs d.external i ∧
        (d.family.words root).get (order 1) = sourceRetainedBlock d.pairs d.external slot ∧
        contracted = sourceBlackBlock d.pairs d.external i) ∨
      ((d.family.words root).get (order 0) = sourceRetainedBlock d.pairs d.external slot ∧
        (d.family.words root).get (order 1) = sourceWhiteBlock d.pairs d.external i ∧
        contracted = sourceWhiteBlock d.pairs d.external i)) →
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
    ∃ W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (let c : ℝ := ((r + 1).factorial : ℝ)⁻¹ *
        (n.factorial : ℝ) / (∏ v, ((a.words v).length.factorial : ℝ))
       let raw (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :=
         ((s ^ 2 : ℝ) : ℂ) * ((c : ℂ) * jetKernelOneStepAlternating W α x)
       let out (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
         (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
           (s / 2) ^ jetWordOrder u.1 *
           ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ / (n.factorial : ℝ)
       Summable out ∧
         (∑' u, out u) ≤ (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
           (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
           (contractedBound * N root + sampledBound * N root)) ∧
      ∀ (α : Fin n → JetLeg) {R : ℝ} (φ : (l : Fin n) → JetLowFunction R (α l).1),
        R ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ᵐ k ∂(φ slot).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        let test (x : Fin n → ℤ × ℤ) := ∏ l, ((φ l).jet (α l).2).value (jetShellSite (x l))
        let F := jetKernelOneStepNormalizedContraction a g.value
          (sourceRGRawLocalizedBilinearInput d root order U)
        Summable (fun x => F α x * test x) ∧ Summable (fun x => W α x * test x) ∧
          (∑' x, F α x * test x) =
            jetKernelOneStepDatumNormalization (q := q) (n := n) a * (s : ℂ) ^ 2 *
              ∑' x, W α x * test x := by
  classical
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hStep⟩ :=
    sourceRGRetainedDatum_halfScaleCumulant_of_rows D
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro j κ c₁ cΓ C b ρ g s hs₁ S hC hb hρ hκ R L hR hL hRL hD r d root pivot order
    contracted slot hcontracted hslot hpair U N ζ hInputs a q n Z H Y g' hrow count
    contractedBound sampledBound
  obtain ⟨W, hMass, hTest⟩ := hStep j S hC hb hρ hκ hR hL hRL hD d root pivot
    (order 0) (order 1) contracted slot hcontracted hslot hpair
    (sourceRGOrderedMarkedChildren d root order U) N ζ
    (hInputs.orderedMarkedChildren order) hrow
  refine ⟨W, hMass, ?_⟩
  intro α Rφ φ hRφ hInv hSpect test F
  let B := ∏ l, ∫ k, ‖((φ l).jet (α l).2).density k‖ ∂((φ l).jet (α l).2).spectralMeasure
  have hB : 0 ≤ B :=
    Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have ht (x : Fin n → ℤ × ℤ) : ‖test x‖ ≤ B := by
    rw [show ‖test x‖ = ∏ l, ‖((φ l).jet (α l).2).value (jetShellSite (x l))‖
      by simp only [test, norm_prod]]
    dsimp only [B]
    gcongr with l _
    exact JetLowFunction.norm_value_le _ _
  have hW := hTest α φ hRφ hInv hSpect
  have hP := (d.localizedBilinear_retainedTest_of_shellControl
    g S hs₁ hb.le root order pivot U hInputs α test ht).2
  refine ⟨hP.summable, hW.summable, ?_⟩
  have heq := d.localizedBilinear_retainedTest_eq_representative_of_hasSum
    g S hs₁ hb.le root order pivot U hInputs α test ht (W α)
  have hc (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
      sourceRGMarkedOccurrenceAssignment z ((d.family.words root).get (order 0))
        ((d.family.words root).get (order 1)) 0 =
        Function.update (Function.update z contracted ((z contracted).1, (0 : ℤ × ℤ)))
          (sourceRetainedBlock q n slot)
          (((Function.update z contracted ((z contracted).1, (0 : ℤ × ℤ)))
            (sourceRetainedBlock q n slot)).1, (0 : ℤ × ℤ)) := by
    obtain ⟨i, hi | hi⟩ := hpair
    · rw [hi.1, hi.2.1, hi.2.2]
      rfl
    · rw [hi.1, hi.2.1, hi.2.2, sourceRGMarkedOccurrenceAssignment_zero_swap]
      · rfl
      · intro h
        have hv := congrArg Fin.val h
        change q + q + slot.val = q + i.val at hv
        have hiq : i.val < q := i.isLt
        omega
  simp only [hc] at heq
  exact heq hW

/-- The retained-test identity with a single adapted slot implies the
alternated identity on the same adapted field space. Every permuted
field put into that slot has the required spectrum (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingPairing_eq_smul_of_adaptedRetained
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (D : AdaptedInfraredCutoffData) (j : ℕ) (slot : Fin n)
    (F W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) (c : ℂ)
    (φ : JetLowFamily R n)
    (hSpectrum : ∀ i α, ∀ᵐ k ∂(φ i α).spectralMeasure, k ∈ jetAdaptedLowRegion D j)
    (hTest : ∀ (α : Fin n → JetLeg) (ψ : (l : Fin n) → JetLowFunction R (α l).1),
      (∀ᵐ k ∂(ψ slot).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
      let test (x : Fin n → ℤ × ℤ) := ∏ l, ((ψ l).jet (α l).2).value (jetShellSite (x l))
      Summable (fun x => F α x * test x) ∧ Summable (fun x => W α x * test x) ∧
        (∑' x, F α x * test x) = c * ∑' x, W α x * test x) :
    (∑ α : Fin n → JetLeg, ∑' x,
      jetKernelOneStepAlternating F α x * ∏ i, φ.jetValue i (α i) (x i)) =
      c * ∑ α : Fin n → JetLeg, ∑' x,
        jetKernelOneStepAlternating W α x * ∏ i, φ.jetValue i (α i) (x i) := by
  have h (π : Equiv.Perm (Fin n)) (α : Fin n → JetLeg) :=
    hTest α (fun i => φ (π i) (α i).1) (hSpectrum (π slot) (α slot).1)
  exact sourceRGAlternatingPairing_eq_smul_of_ordered hn F W φ c
    (fun π α => (h π α).1) (fun π α => (h π α).2.1) (fun π α => (h π α).2.2)

end TiltedIsing.Impl.RG
