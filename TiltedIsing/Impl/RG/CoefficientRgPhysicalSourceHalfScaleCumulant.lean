-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedHalfScale
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetOutput
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedSampleDatum
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedJetCumulant
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetCumulant
import Mathlib.Tactic

/-! # Half-scale representatives paired with physical cumulants -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- The canonical two-contracted datum has a representative with the
normalized half-scale mass bound. On any bounded retained test the
representative gives the actual centered cumulant (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.contractedBilinear_halfScaleCumulant_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b ρ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b) (hρ : 0 ≤ ρ)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (first second : Fin (d.family.words root).length) (i l : Fin d.pairs)
    (hf : (d.family.words root).get first = sourceBlackBlock d.pairs d.external i)
    (hl : (d.family.words root).get second = sourceWhiteBlock d.pairs d.external l)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) (ζ : ℂ)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N) :
    let a := d.family
    let q := d.pairs
    let n := d.external
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    let g' := sourceRGRescaledPairing g s
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let K := sourceRGRawMaskedInput a d.mask U
    let first' := sourceBlackBlock q n i
    let second' := sourceWhiteBlock q n l
    let moved (z : Z) := Function.update z first' ((z first').1, (0 : ℤ × ℤ))
    let centered (z : Z) := Function.update (moved z) second' ((moved z second').1, (0 : ℤ × ℤ))
    let sites (z : Z) (v : Fin n) := (z (sourceRetainedBlock q n v)).2
    let jet (z : Z) (v : Fin n) := (z (sourceRetainedBlock q n v)).1
    let covariance (z : Z) : Matrix (Fin q) (Fin q) ℂ :=
      fun b v => g.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n v))
    let coeff (z : Z) := (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K z
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let bound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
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
           (bound * N root)) ∧
      ∀ (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ) {B : ℝ},
        0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
        HasSum (fun x => W α x * test x)
          (∑' z : {z : Z // jet z = α}, coeff z.val *
            (renormalizedVertexCumulant a (covariance z.val) * test (sites z.val) -
              renormalizedVertexCumulant a (covariance (centered z.val)) *
                test (sites (centered z.val)))) := by
  classical
  intro a q n Z H Y g' hrow K first' second' moved centered sites jet covariance coeff count bound
  have hMass := d.contractedBilinear_rescaledMass_of_rows S hC hb hR hL hRL hD root pivot
    first second U N hInputs hrow
  dsimp only at hMass
  rw [hf, hl] at hMass
  obtain ⟨W, ⟨hW, hbound⟩, hTest⟩ :=
    sourceRGContractedHistory_jetCumulantOutput_of_rescaledMass g a
      (fun v => (d.length v).symm ▸ d.even v) i l κ s S.kappa_nonneg S.scale_pos K hMass.1
  refine ⟨W, ?_, hTest⟩
  obtain ⟨hOut, hOutLe⟩ :=
    sourceRGRetainedOutput_anchoredHalfScaleMass_of_summable a W S.kappa_nonneg S.scale_pos hρ ζ hW
  refine ⟨hOut, hOutLe.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hbound.trans hMass.2) (by positivity)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical one-retained datum has a representative with the
normalized half-scale mass bound. On the adapted low fields its action
includes the shifted retained site of the physical cumulant
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedDatum_halfScaleCumulant_of_rows (D : AdaptedInfraredCutoffData) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) {κ c₁ cΓ C b ρ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
    let s := infraredScale D.shell j
    ∀ (S : JetKernelTreeShellControl g κ s c₁ cΓ) (_hC : 0 ≤ C) (_hb : 0 < b)
    (_hρ : 0 ≤ ρ) (_hκ : κ ≤ κ₀) {R L : ℝ} (_hR : 0 ≤ R) (_hL : 0 ≤ L)
    (_hRL : R ≤ L * s) (_hD : S.HasDisplacementBound R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (first second : Fin (d.family.words root).length)
    (contracted : Fin (d.pairs + d.pairs + d.external)) (slot : Fin d.external),
    d.family.owner contracted = root →
    d.family.owner (sourceRetainedBlock d.pairs d.external slot) = root →
    (∃ i : Fin d.pairs,
      ((d.family.words root).get first = sourceBlackBlock d.pairs d.external i ∧
        (d.family.words root).get second = sourceRetainedBlock d.pairs d.external slot ∧
        contracted = sourceBlackBlock d.pairs d.external i) ∨
      ((d.family.words root).get first = sourceRetainedBlock d.pairs d.external slot ∧
        (d.family.words root).get second = sourceWhiteBlock d.pairs d.external i ∧
        contracted = sourceWhiteBlock d.pairs d.external i)) →
    ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) (ζ : ℂ),
    CoefficientRgCenteredColorInputs d root pivot κ s b U N →
    let a := d.family
    let q := d.pairs
    let n := d.external
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    let g' := sourceRGRescaledPairing g s
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let sites (z : Z) := fun l : Fin n => (z (sourceRetainedBlock q n l)).2
    let K := sourceRGRawMaskedInput a d.mask U
    let both (z : Z) :=
      let center := Function.update z contracted ((z contracted).1, (0 : ℤ × ℤ))
      let retained := sourceRetainedBlock q n slot
      Function.update center retained ((center retained).1, (0 : ℤ × ℤ))
    let jet (z : Z) (v : Fin n) := (z (sourceRetainedBlock q n v)).1
    let covariance (z : Z) : Matrix (Fin q) (Fin q) ℂ :=
      fun b v => g.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n v))
    let coeff (z : Z) := (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K z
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
        HasSum (fun x => W α x * test x)
          (∑' z : {z : Z // jet z = α}, coeff z.val *
            (renormalizedVertexCumulant a (covariance z.val) * test (sites z.val) -
              renormalizedVertexCumulant a (covariance (both z.val)) *
                test (sites (both z.val)))) := by
  classical
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hSample⟩ :=
    sourceRGRetainedDatum_rescaledSampleMass_of_rows D
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro j κ c₁ cΓ C b ρ g s S hC hb hρ hκ R L hR hL hRL hD r d root pivot first second
    contracted slot hcontracted hslot hpair U N ζ hInputs a q n Z H Y g' hrow sites K both
    jet covariance coeff count contractedBound sampledBound
  have hA := d.contractedBilinear_rescaledMass_of_rows S hC hb hR hL hRL hD root pivot
    first second U N hInputs hrow
  have hB := hSample j S hb hκ hR hD d root pivot contracted slot hcontracted hslot U N hInputs
  obtain ⟨W, ⟨hW, hbound⟩, hTest⟩ :=
    sourceRGRetainedHistory_jetCumulantOutput_of_rescaledMasses D j g a
      (fun v => (d.length v).symm ▸ d.even v)
      ((a.words root).get first) ((a.words root).get second) contracted slot κ S.kappa_nonneg
      hpair K hA.1 hB.1
  refine ⟨W, ?_, hTest⟩
  obtain ⟨hOut, hOutLe⟩ :=
    sourceRGRetainedOutput_anchoredHalfScaleMass_of_summable a W S.kappa_nonneg S.scale_pos hρ ζ hW
  refine ⟨hOut, hOutLe.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hbound.trans (add_le_add hA.2 hB.2)) (by positivity)

end TiltedIsing.Impl.RG
