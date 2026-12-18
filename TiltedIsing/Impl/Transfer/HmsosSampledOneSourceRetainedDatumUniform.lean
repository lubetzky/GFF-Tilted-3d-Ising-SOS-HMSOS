-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMixedHalfScale
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRetainedHistoryUniform
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearPosition
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedAlternatingSummable
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedSectors
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetCumulant
import Mathlib.Tactic

/-! # Uniform half-scale representatives for the centered quadratic datum -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The adapted sampling kernel controls the one-retained sector with the
same rescaled masked child product as the contracted mass. The marked
child pays the displacement and the sampling constants are fixed before
the scale and Wick datum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGRetainedDatum_rescaledSampleMass_of_rows_uniform {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ (j : ℕ) {κ c₁ cΓ b : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
      let s := infraredScale D.shell j
      ∀ (S : JetKernelTreeShellControl g κ s c₁ cΓ) {R : ℝ},
        0 < b → κ ≤ κ₀ → 0 ≤ R → S.HasDisplacementBound R →
        ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
        (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
        (contracted : Fin (d.pairs + d.pairs + d.external)) (slot : Fin d.external),
        d.family.owner contracted = root →
        d.family.owner (sourceRetainedBlock d.pairs d.external slot) = root →
        ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ),
        CoefficientRgCenteredColorInputs d root pivot κ s b U N →
        let a := d.family
        let q := d.pairs
        let n := d.external
        let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
        let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
        let g' := sourceRGRescaledPairing g s
        let K := sourceRGRawMaskedInput a d.mask U
        let K' (v : Fin (r + 1)) (α : Fin (a.words v).length → JetLeg)
            (x : Fin (a.words v).length → ℤ × ℤ) :=
          (s : ℂ) ^ jetWordOrder α * K v α x
        let cutoff (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let mass (u : (Z × (ℤ × ℤ)) × H) :=
          let sample := sourceRGRetainedHistorySample g' a u.2 cutoff κ s u.1.1 contracted slot 0 u.1.2
          (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ * ‖jetKernelOneStepInputProduct a K' u.1.1‖
        let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {f : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex f = v}))
        let bound := count * ((cΓ * s) ^ (q - r) * (C * (2 / b ^ 2) *
          (∏ v ∈ Finset.univ.erase root, N v) * (c₁ * s) ^ r))
        Summable mass ∧ (∑' u, mass u) ≤ bound * N root := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsample⟩ := sourceRGRetainedHistories_physicalSampleMass_of_rows_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ cΓ b g s S R hb hκ hR hD r d root pivot contracted slot hcontracted hslot U N hInputs
    a q n Z H g' K K' cutoff mass count bound
  let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
    (y (pivot v)).2 = 0}
  have hK (v : Fin (r + 1)) (hv : v ≠ root) (α : Fin (a.words v).length → JetLeg)
      (x : Fin (a.words v).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖K' v α (fun f => x f + t)‖ = ‖K' v α x‖ := by
    by_cases hmask : d.mask v α
    · simpa only [K', K, sourceRGRawMaskedInput, ite_eq_left hmask, norm_mul] using
        congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·) (hInputs.ordinaryTranslation v hv α x t)
    · simp [K', K, sourceRGRawMaskedInput, hmask]
  obtain ⟨G, _⟩ := S.exists_rescaledGramControl hR hD
  let marked (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun f => (y f).2)) *
      ((s ^ 2)⁻¹ * ‖K' root (fun f => (y f).1) (fun f => (y f).2)‖)
  have hMark : Summable marked ∧ (∑' y, marked y) ≤ N root := hInputs.markedMass
  have hcoeff (v : Fin (r + 1)) (y : Fin (a.words v).length → JetLeg × (ℤ × ℤ)) :
      ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' v (fun f => (y f).1) (fun f => (y f).2)‖ =
        (s ^ 2)⁻¹ * ‖K' v (fun f => (y f).1) (fun f => (y f).2)‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  have hOrd v (hv : v ≠ root) :
      let mass (y : Y v) :=
        ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' v (fun f => (y.val f).1) (fun f => (y.val f).2)‖ *
          jetPositionWeight κ s (fun f => (y.val f).2)
      Summable mass ∧ (∑' y, mass y) ≤ N v := by
    simpa only [hcoeff] using hInputs.ordinaryMass v hv
  have hMark' : Summable (fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' root (fun f => (y f).1) (fun f => (y f).2)‖ *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun f => (y f).2))) := by
    apply hMark.1.congr
    intro y
    dsimp only [marked]
    rw [hcoeff, mul_comm]
  have hMass := hsample D hDM hDJ hCutoff j S.sourceRescaledTreeRows G hκ le_rfl a root pivot contracted slot
    hcontracted hslot hb K' hK N hOrd hMark'
  dsimp only at hMass
  simp only [mul_one] at hMass
  have hMarkedSum :
      (∑' y : Fin (a.words root).length → JetLeg × (ℤ × ℤ),
        ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' root (fun f => (y f).1) (fun f => (y f).2)‖ *
          jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun f => (y f).2))) =
        ∑' y, marked y := by
    apply tsum_congr
    intro y
    dsimp only [marked]
    rw [hcoeff, mul_comm]
  refine ⟨hMass.1, hMass.2.trans ?_⟩
  rw [hMarkedSum]
  apply mul_le_mul_of_nonneg_left hMark.2
  have hOne : ∀ v ∈ Finset.univ.erase root, 0 ≤ N v := by
    intro v hv
    have hm := (hInputs.ordinaryMass v (Finset.ne_of_mem_erase hv)).2
    exact (tsum_nonneg (fun _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (norm_nonneg _))
      (Real.exp_nonneg _))).trans hm
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
    (mul_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity))
      (Finset.prod_nonneg hOne)) (pow_nonneg (mul_nonneg S.line_pos.le S.scale_pos.le) _)))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical one-retained datum has a representative with the
normalized half-scale mass bound. On the adapted low fields its action
includes the shifted retained site of the physical cumulant
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGRetainedDatum_halfScaleCumulant_of_rows_uniform {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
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
    sourceRGRetainedDatum_rescaledSampleMass_of_rows_uniform hM hJ
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ cΓ C b ρ g s S hC hb hρ hκ R L hR hL hRL hD r d root pivot first second
    contracted slot hcontracted hslot hpair U N ζ hInputs a q n Z H Y g' hrow sites K both
    jet covariance coeff count contractedBound sampledBound
  have hA := d.contractedBilinear_rescaledMass_of_rows S hC hb hR hL hRL hD root pivot
    first second U N hInputs hrow
  have hB := hSample D hDM hDJ hCutoff j S hb hκ hR hD d root pivot contracted slot hcontracted hslot U N hInputs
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

set_option backward.isDefEq.respectTransparency false in
/-- In the one-retained sector the same half-scale representative and its
norm bound apply to the physical ordered contraction on the adapted low
fields. The representative may spread the retained position, so the
identification is on the retained tests (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGOrderedRetainedDatum_halfScale_of_rows_uniform {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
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
    sourceRGRetainedDatum_halfScaleCumulant_of_rows_uniform hM hJ
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ cΓ C b ρ g s hs₁ S hC hb hρ hκ R L hR hL hRL hD r d root pivot order
    contracted slot hcontracted hslot hpair U N ζ hInputs a q n Z H Y g' hrow count
    contractedBound sampledBound
  obtain ⟨W, hMass, hTest⟩ := hStep D hDM hDJ hCutoff j S hC hb hρ hκ hR hL hRL hD d root pivot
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

set_option backward.isDefEq.respectTransparency false in
/-- For each ordered branching datum, the localized bilinear contraction
admits a representative on the adapted low fields with the anchored
half-scale mass bound. The arity factorial is included in the
representative. The same estimate applies to either order of the marked
slots, with the same constants at this chart (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGOrderedBilinear_halfScale_of_rows_uniform {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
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
    sourceRGOrderedRetainedDatum_halfScale_of_rows_uniform hM hJ
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ cΓ C b ρ g s hs₁ S hC hb hρ hκ R L hR hL hRL hD r hr d root hn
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
  · obtain ⟨W, hMass, hTest⟩ := hRetained D hDM hDJ hCutoff j hs₁ S hC hb hρ hκ hR hL hRL hD d root pivot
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
theorem sourceRGMixedBilinear_halfScale_of_rows_uniform {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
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
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hStep⟩ := sourceRGOrderedBilinear_halfScale_of_rows_uniform hM hJ
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ cΓ C b ρ g s hs₁ S hC hb hρ hκ R L hR hL hRL hD r hr d root hn
    pivot order U N ζ hInputs a q n Z H Y g' hrow count contractedBound sampledBound F
  let rev := (Equiv.swap 0 1).trans order
  obtain ⟨W₀, hM₀, hT₀⟩ := hStep D hDM hDJ hCutoff j hs₁ S hC hb hρ hκ hR hL hRL hD hr d root hn
    pivot order U N ζ hInputs hrow
  obtain ⟨W₁, hM₁, hT₁⟩ := hStep D hDM hDJ hCutoff j hs₁ S hC hb hρ hκ hR hL hRL hD hr d root hn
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
