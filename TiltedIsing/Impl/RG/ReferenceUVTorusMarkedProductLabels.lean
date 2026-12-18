-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourceMarginal
public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedLabelReindex
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockReadout
import Mathlib.Tactic

/-! # Integrated words for the split marked cumulants -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The unmarked interaction and source words with the source test
integrated over the Haar cell. The ordered labels are the coupling
labels followed by the remaining source labels. -/
@[expose] noncomputable def referenceUV_torusIntegratedBareWord
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (i : Fin (r+q)) : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
  let J (i : Fin q) := ∫ z : ReferenceUVSquareTorus L,
    φ i (referenceUV_squareCellLift L z) • referenceUV_densityOnTorus L hL M (χ i) z
  Sum.elim (fun _ => V) J ((finSumFinEquiv (m := r) (n := q)).symm i)

set_option backward.isDefEq.respectTransparency false in
/-- The tested one-marked cumulant uses the same unmarked integrated
words as the unpolarized coupling and source expansion. The point
density is appended exactly once at the final label. -/
theorem referenceUV_torusOneMarkedCumulant_eq_lastCases
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let X := fun i : Fin (r+q) => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M v χ φ i)
    let D := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ P ω z =
      gaussianCovarianceJointCumulant C (Fin.lastCases D X) := by
  classical
  intro C X D
  let χ' : Fin (q+1) → Bool := fun i => Fin.addCases χ (fun _ : Fin 1 => ω) i
  let φ' : Fin (q+1) → ℝ × ℝ → ℂ := fun i =>
    Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ)) i
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
  let W (i : Fin (r+(q+1))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ' i x ∂μ i)
  let a := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
  change gaussianCovarianceJointCumulant C (Function.update W a D) = _
  apply congrArg (gaussianCovarianceJointCumulant C)
  have ha : a = Fin.last (r+q) := by apply Fin.ext; rfl
  rw [ha]
  funext i
  refine Fin.lastCases (n := r+q) (motive := fun i =>
    Function.update W (Fin.last (r+q)) D i = Fin.lastCases D X i) ?_ ?_ i
  · simp only [Function.update_self, Fin.lastCases_last]
  · intro k
    rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last k)), Fin.lastCases_castSucc]
    have hφ' (i : Fin (q+1)) : Measurable (φ' i) := by
      refine Fin.addCases (motive := fun i => Measurable (φ' i)) ?_ ?_ i
      · intro j; simpa [φ'] using hφ j
      · intro j; simp [φ']
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective k
    unfold X referenceUV_torusIntegratedBareWord
    simp only [Equiv.symm_apply_apply]
    cases j with
    | inl l =>
      simp only [Sum.elim_inl]
      change W ((finSumFinEquiv (m := r) (n := q+1)) (.inl l)) = _
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ' φ' l]
    | inr l =>
      simp only [Sum.elim_inr]
      change W ((finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.castAdd 1 l))) = _
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_source L hL M v χ' φ' hφ']
      simp only [χ', φ', Fin.addCases_left]

/-- A subfamily of the unmarked labels has the integrated bare words
with the source profiles pulled back to that exact list of slots. -/
theorem referenceUV_torusIntegratedBareWord_restrict
    {r q r' q' : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q) (i : Fin (r'+q')) :
    referenceUV_torusIntegratedBareWord L hL M v χ φ (referenceUV_bareBlockEmbedding e t i) =
      referenceUV_torusIntegratedBareWord L hL M v (χ ∘ t) (φ ∘ t) i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r') (n := q')).surjective i
  cases j <;> simp [referenceUV_torusIntegratedBareWord, referenceUV_bareBlockEmbedding]

/-- A marked subfamily can be read on its own ordered list of
coupling and source indices, with its mark kept at the specified point. -/
theorem referenceUV_torusOneMarkedCumulant_eq_of_labelEquiv
    {I : Type*} [LinearOrder I] {r q d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L)
    (S : Finset I) (a : I) (ha : a ∉ S) (e : Fin (r+q) ≃ S)
    (W : I → GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)
    (hW : ∀ i j, Commute (W i) (W j))
    (hbase : ∀ i, W (e i) = referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M v χ φ i))
    (hmark : W a = referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)) :
    gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
        (fun i : ↥(insert a S) => W i) =
      referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ P ω z := by
  rw [referenceUV_gaussianCovarianceJointCumulant_insert_last _ S a ha e W hW,
    referenceUV_torusOneMarkedCumulant_eq_lastCases L hL M h n v hv hev χ φ hφ P ω z]
  rw [hmark, show (fun i => W (e i)) =
    (fun i => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M v χ φ i)) from funext hbase]

/-- Integration of the actual bare vertex gives the corresponding
entry of the ordered interaction and source word list. -/
theorem referenceUV_bareSpatialVertex_integral_eq_integratedBareWord
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (i : Fin (r+q)) :
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i =>
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))) =
      referenceUV_torusIntegratedBareWord L hL M v χ φ i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective i
  unfold referenceUV_torusIntegratedBareWord
  simp only [Equiv.symm_apply_apply]
  cases j with
  | inl k => exact referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ φ k
  | inr k => exact referenceUV_bareSpatialVertex_integral_source L hL M v χ φ hφ k

/-- The integrated bare words belong to the even Grassmann algebra. -/
theorem referenceUV_torusIntegratedBareWord_even
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (i : Fin (r+q)) :
    GrassmannEven (referenceUV_torusIntegratedBareWord L hL M v χ φ i) := by
  rw [← referenceUV_bareSpatialVertex_integral_eq_integratedBareWord L hL M v hv hev χ φ
    (fun i => (hφ i).measurable)]
  exact (referenceUV_bareSpatialVertex_integrable_even L hL M v hv χ φ hφ i).2

/-- The unmarked words together with the two point densities at the
distinguished coupling and opposite-source slots. -/
@[expose] noncomputable def referenceUV_torusMarkedLabeledWord
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) (i : Fin ((r+q)+3)) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  Fin.addCases (referenceUV_torusIntegratedBareWord L hL M v χ φ)
    (fun j : Fin 3 => if j = 0 then
        referenceUV_densityOnTorus L hL M true z.1 * referenceUV_densityOnTorus L hL M false z.2
      else if j = 1 then referenceUV_densityOnTorus L hL M true z.1
      else referenceUV_densityOnTorus L hL M false z.2) i

/-- The labeled words are even, including the product at the
marked interaction slot. -/
theorem referenceUV_torusMarkedLabeledWord_even
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) (i : Fin ((r+q)+3)) :
    GrassmannEven (referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i) := by
  refine Fin.addCases (m := r+q) (n := 3) (motive := fun i =>
    GrassmannEven (referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i)) ?_ ?_ i
  · intro j
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_left]
    exact referenceUV_torusIntegratedBareWord_even L hL M v hv hev χ φ hφ j
  · intro j
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_right]
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL M true _).mul
        (referenceUV_densityOnTorus_even L hL M false _)
    · exact referenceUV_densityOnTorus_even L hL M true _
    · exact referenceUV_densityOnTorus_even L hL M false _

/-- The trace integrand exposes both point densities while preserving
the order and tests of the original coupling and source labels. -/
@[expose] noncomputable def referenceUV_torusTwoMarkedCumulant
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) : Algebra d :=
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let A := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let X (i : Fin (r+q)) := referenceUV_externalSubstitution P
    (referenceUV_torusIntegratedBareWord L hL M v χ φ i)
  let ρ := referenceUV_densityOnTorus L hL M
  gaussianCovarianceJointCumulant C
    (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
      (referenceUV_externalSubstitution P (ρ false z.2))
      (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
        (referenceUV_externalSubstitution P (ρ true z.1)) X))

/-- The Gaussian cumulant on a chosen set of these labeled words. -/
@[expose] noncomputable def referenceUV_torusMarkedLabeledCumulant
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (U : Finset (Fin ((r+q)+3))) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) : Algebra d :=
  gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
    (fun i : U => referenceUV_externalSubstitution P (referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i))

/-- Restrict a distinguished-source cumulant to one specified
subfamily of coupling and source labels. The other mark drops out
exactly because it is outside the cumulant's label set. -/
theorem referenceUV_torusMarkedLabeledCumulant_eq_oneMarked
    {r q r' q' d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (ω : Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let a := Fin.natAdd (r+q) (if ω then (1 : Fin 3) else 2)
    let B := (referenceUV_bareBlockEmbedding e t).trans (Fin.castAddEmb 3)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map B
    referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P (insert a S) z =
      referenceUV_torusOneMarkedCumulant (r := r') L hL M h n v (χ ∘ t) (φ ∘ t) P ω
        (if ω then z.1 else z.2) := by
  classical
  intro a B S
  let W := referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z
  have ha : a ∉ S := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
    have hval := congrArg Fin.val hi
    change (referenceUV_bareBlockEmbedding e t i).val =
      (r+q) + (if ω then (1 : Fin 3) else 2).val at hval
    have hlt := (referenceUV_bareBlockEmbedding e t i).isLt
    omega
  let E : Fin (r'+q') ≃ S := Equiv.ofBijective
    (fun i => ⟨B i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => B.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have he (i : Fin ((r+q)+3)) : GrassmannEven (W i) :=
    referenceUV_torusMarkedLabeledWord_even L hL M v hv hev χ φ hφ z i
  refine referenceUV_torusOneMarkedCumulant_eq_of_labelEquiv L hL M h n v hv hev
    (χ ∘ t) (φ ∘ t) (fun i => (hφ (t i)).measurable) P ω (if ω then z.1 else z.2) S a ha E
    (fun i => referenceUV_externalSubstitution P (W i))
    (fun i j => ((he i).commute (W j)).map _) ?_ ?_
  · intro i
    apply congrArg (referenceUV_externalSubstitution P)
    change referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z
      (Fin.castAdd 3 (referenceUV_bareBlockEmbedding e t i)) = _
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_left]
    exact referenceUV_torusIntegratedBareWord_restrict L hL M v χ φ e t i
  · apply congrArg (referenceUV_externalSubstitution P)
    cases ω <;> simp [a, W, referenceUV_torusMarkedLabeledWord, Fin.addCases_right]

set_option backward.isDefEq.respectTransparency false in
/-- The two-marked cumulant on the trace label set has both mark
densities at the final two labels. All unmarked words keep their order. -/
theorem referenceUV_torusMarkedLabeledCumulant_fullTrace_eq
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let I := Fin ((r+q)+3)
    let b : Fin (r+q) ↪ I := Fin.castAddEmb 3
    let S : Finset I := Finset.univ.map b
    let p : I := Fin.natAdd (r+q) (1 : Fin 3)
    let m : I := Fin.natAdd (r+q) (2 : Fin 3)
    referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P (insert m (insert p S)) z =
      referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z := by
  classical
  intro I b S p m
  let E : Fin (r+q) ≃ S := Equiv.ofBijective
    (fun i => ⟨b i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h => b.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have hs {i : I} (hi : i ∈ S) : i.val < r+q := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.isLt
  have hp : p ∉ S := by intro h; have H := hs h; change r+q+1 < r+q at H; omega
  have hm : m ∉ S := by intro h; have H := hs h; change r+q+2 < r+q at H; omega
  have hpm : p ≠ m := by intro h; have H := congrArg Fin.val h; change r+q+1 = r+q+2 at H; omega
  have hm' : m ∉ insert p S := fun h => (Finset.mem_insert.mp h).elim hpm.symm hm
  let A := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let E' := referenceUV_markedLabelEquiv S p hp E
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let X (i : I) := referenceUV_externalSubstitution P (referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i)
  let Y (i : Fin (r+q)) := referenceUV_externalSubstitution P
    (referenceUV_torusIntegratedBareWord L hL M v χ φ i)
  let D₁ := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M true z.1)
  let D₂ := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M false z.2)
  have hc (i j : I) : Commute (X i) (X j) :=
    ((referenceUV_torusMarkedLabeledWord_even L hL M v hv hev χ φ hφ z i).commute _).map _
  change gaussianCovarianceJointCumulant C (fun i : ↥(insert m (insert p S)) => X i) =
    gaussianCovarianceJointCumulant C
      (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d) D₂
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d) D₁ Y))
  rw [referenceUV_gaussianCovarianceJointCumulant_insert_last C _ m hm' E' X hc]
  apply congrArg (gaussianCovarianceJointCumulant C)
  have hD₁ : X p = D₁ := by simp [X, p, D₁, referenceUV_torusMarkedLabeledWord, Fin.addCases_right]
  have hD₂ : X m = D₂ := by simp [X, m, D₂, referenceUV_torusMarkedLabeledWord, Fin.addCases_right]
  rw [hD₂]
  apply congrArg (fun W : Fin ((r+q)+1) → GaussianExternalAlgebra A d =>
    Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d) D₂ W)
  funext i
  refine Fin.lastCases (n := r+q) (motive := fun i => X (E' i) = Fin.lastCases D₁ Y i) ?_ ?_ i
  · simp only [E', referenceUV_markedLabelEquiv_last, Fin.lastCases_last, hD₁]
  · intro k
    simp only [E', referenceUV_markedLabelEquiv_castSucc, Fin.lastCases_castSucc]
    change referenceUV_externalSubstitution P (referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z
      (Fin.castAdd 3 k)) = Y k
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_left, Y]

end TiltedIsing.Impl.RG
