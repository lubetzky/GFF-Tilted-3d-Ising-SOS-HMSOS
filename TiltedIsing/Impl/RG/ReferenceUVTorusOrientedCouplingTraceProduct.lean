-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingSourceTraceProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # Opening a coupling label with an oriented potential

The integrated words are even for every continuous potential. The
trace and product both use the kernel with the true-chirality mark
first, so the spatial bare models use the reflected readout here.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem integratedBareWord_even
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (i : Fin (r+q)) :
    GrassmannEven (referenceUV_torusIntegratedBareWord L hL M v χ φ i) := by
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective i
  cases a with
  | inl k =>
    simpa only [referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inl] using
      (referenceDensityTorusInteraction_even_zeroScalar L hL M 1
        (referenceUV_potentialFourier L v)).1
  | inr k =>
    have he := referenceUV_torusIntegratedBareWord_even L hL M (fun _ => 0) continuous_const
      (fun _ => rfl) χ φ hφ ((finSumFinEquiv (m := r) (n := q)) (.inr k))
    simpa only [referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inr] using he

/-- The labeled words are even, including the product at the
marked interaction slot. -/
theorem referenceUV_torusMarkedLabeledWord_even_of_continuous
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) (i : Fin ((r+q)+3)) :
    GrassmannEven (referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i) := by
  refine Fin.addCases (m := r+q) (n := 3) (motive := fun i =>
    GrassmannEven (referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i)) ?_ ?_ i
  · intro j
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_left]
    exact integratedBareWord_even L hL M v χ φ hφ j
  · intro j
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_right]
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL M true _).mul
        (referenceUV_densityOnTorus_even L hL M false _)
    · exact referenceUV_densityOnTorus_even L hL M true _
    · exact referenceUV_densityOnTorus_even L hL M false _

private theorem markedLabeledCumulant_fullTrace_eq
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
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
    ((referenceUV_torusMarkedLabeledWord_even_of_continuous L hL M v χ φ hφ z i).commute _).map _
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

private theorem couplingAppendedLabelEquiv_base_l (r q : ℕ) (i : Fin r) :
    referenceUV_couplingAppendedLabelEquiv r q
      ((finSumFinEquiv (m := r+1) (n := q)) (.inl (Fin.castSucc i))) =
      Fin.castSucc ((finSumFinEquiv (m := r) (n := q)) (.inl i)) := by
  have hi : Fin.castSucc i = (finSumFinEquiv (m := r) (n := 1)) (.inl i) := rfl
  rw [hi]
  unfold referenceUV_couplingAppendedLabelEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
    Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    Equiv.refl_apply] <;> rfl

private theorem couplingAppendedLabelEquiv_base_r (r q : ℕ) (i : Fin q) :
    referenceUV_couplingAppendedLabelEquiv r q
      ((finSumFinEquiv (m := r+1) (n := q)) (.inr i)) =
      Fin.castSucc ((finSumFinEquiv (m := r) (n := q)) (.inr i)) := by
  unfold referenceUV_couplingAppendedLabelEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
    Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    Equiv.refl_apply] <;> rfl

private theorem couplingAppendedLabelEquiv_mark (r q : ℕ) :
    referenceUV_couplingAppendedLabelEquiv r q
      ((finSumFinEquiv (m := r+1) (n := q)) (.inl (Fin.last r))) = Fin.last (r+q) := by
  have hi : Fin.last r = (finSumFinEquiv (m := r) (n := 1)) (.inr (0 : Fin 1)) := rfl
  rw [hi]
  unfold referenceUV_couplingAppendedLabelEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
    Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    Equiv.refl_apply] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reordering the added even coupling word to the final label
preserves the finite Gaussian cumulant with arbitrary source probes. -/
private theorem integratedBareCumulant_appendCoupling
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    gaussianCovarianceJointCumulant C (fun i : Fin ((r+1)+q) =>
      referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord L hL M v χ φ i)) =
    gaussianCovarianceJointCumulant C (Fin.lastCases (referenceUV_externalSubstitution P V)
      (fun i : Fin (r+q) => referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord
        L hL M v χ φ i))) := by
  intro C V
  let D := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let W (i : Fin (r+q)) := referenceUV_torusIntegratedBareWord L hL M v χ φ i
  let X : Fin ((r+q)+1) → GaussianExternalAlgebra D d :=
    Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
      (referenceUV_externalSubstitution P V) (fun i => referenceUV_externalSubstitution P (W i))
  have he : ∀ i j, Commute (X i) (X j) := by
    intro i
    refine Fin.lastCases (n := r+q) (motive := fun i => ∀ j, Commute (X i) (X j)) ?_ ?_ i
    · intro j
      refine Fin.lastCases (n := r+q) (motive := fun j => Commute (X (Fin.last (r+q))) (X j)) ?_ ?_ j
      · exact Commute.refl _
      · intro l
        simp only [X, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ((referenceDensityTorusInteraction_even_zeroScalar L hL M 1
          (referenceUV_potentialFourier L v)).1.commute (W l)).map _
    · intro k j
      refine Fin.lastCases (n := r+q) (motive := fun j => Commute (X (Fin.castSucc k)) (X j)) ?_ ?_ j
      · simp only [X, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ((integratedBareWord_even L hL M v χ φ hφ k).commute V).map _
      · intro l
        simp only [X, Fin.lastCases_castSucc]
        exact ((integratedBareWord_even L hL M v χ φ hφ k).commute (W l)).map _
  have H := referenceUV_gaussianCovarianceJointCumulant_equiv C X he
    (referenceUV_couplingAppendedLabelEquiv r q)
  change _ = gaussianCovarianceJointCumulant C X
  refine Eq.trans ?_ H
  apply congrArg (gaussianCovarianceJointCumulant C)
  funext i
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := r+1) (n := q)).surjective i
  rcases z with z | z
  · refine Fin.lastCases (n := r) (motive := fun z =>
      referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord L hL M v χ φ
        ((finSumFinEquiv (m := r+1) (n := q)) (.inl z))) =
      (X ∘ referenceUV_couplingAppendedLabelEquiv r q) ((finSumFinEquiv (m := r+1) (n := q)) (.inl z))) ?_ ?_ z
    · simp only [Function.comp_apply, couplingAppendedLabelEquiv_mark, X, Fin.lastCases_last,
        referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inl, V]
    · intro k
      simp only [Function.comp_apply, couplingAppendedLabelEquiv_base_l, X, Fin.lastCases_castSucc,
        W, referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inl]
  · simp only [Function.comp_apply, couplingAppendedLabelEquiv_base_r, X, Fin.lastCases_castSucc,
      W, referenceUV_torusIntegratedBareWord, Equiv.symm_apply_apply, Sum.elim_inr]

set_option backward.isDefEq.respectTransparency false in
/-- Splitting the marked coupling label leaves the two-marked trace
and all ordered divisions of the unmarked labels between the two
single-marked source cumulants. Each original source label is assigned
exactly once, with its own test. -/
theorem referenceUV_torusIntegratedBareCumulant_traceProduct_of_continuous
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let A := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let base := referenceUV_torusIntegratedBareWord (r := r) L hL M v χ φ
    let I := Fin ((r+q)+3)
    let b : Fin (r+q) ↪ I := Fin.castAddEmb 3
    let S : Finset I := Finset.univ.map b
    let g : I := Fin.natAdd (r+q) (0 : Fin 3)
    let p : I := Fin.natAdd (r+q) (1 : Fin 3)
    let m : I := Fin.natAdd (r+q) (2 : Fin 3)
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    let Y : I → Algebra A :=
      Fin.addCases (motive := fun _ => Algebra A) base (fun _ : Fin 3 => V)
    let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
    gaussianCovarianceJointCumulant C (fun i : Fin ((r+1)+q) => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M v χ φ i)) =
      (∫ z : T × T, v (z.1-z.2) • referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z) +
      ∑ U ∈ S.powerset, ∫ z : T × T, v (z.1-z.2) • (K (insert p U) z * K (insert m (S \ U)) z) := by
  classical
  intro T A C base I b S g p m V Y K
  let ρ := referenceUV_densityOnTorus L hL M
  let W (i : I) (z : T × T) := if i = g then ρ true z.1 * ρ false z.2 else
    if i = p then ρ true z.1 else if i = m then ρ false z.2 else Y i
  let K' (U : Finset I) (z : T × T) := gaussianCovarianceJointCumulant C
    (fun i : U => referenceUV_externalSubstitution P (W i z))
  let E : Fin (r+q) ≃ S := Equiv.ofBijective
    (fun i => ⟨b i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h => b.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have hs {i : I} (hi : i ∈ S) : i.val < r+q := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.isLt
  have hg : g ∉ S := fun h => (Nat.lt_irrefl (r+q)) (hs h)
  have hp : p ∉ S := by intro h; have H := hs h; change r+q+1 < r+q at H; omega
  have hm : m ∉ S := by intro h; have H := hs h; change r+q+2 < r+q at H; omega
  have hgp : g ≠ p := by intro h; have H := congrArg Fin.val h; change r+q+0 = r+q+1 at H; omega
  have hgm : g ≠ m := by intro h; have H := congrArg Fin.val h; change r+q+0 = r+q+2 at H; omega
  have hpm : p ≠ m := by intro h; have H := congrArg Fin.val h; change r+q+1 = r+q+2 at H; omega
  have hV : GrassmannEven V :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL M 1 (referenceUV_potentialFourier L v)).1
  have hY (i : I) : GrassmannEven (Y i) := by
    refine Fin.addCases (m := r+q) (n := 3) (motive := fun i => GrassmannEven (Y i)) ?_ ?_ i
    · intro k
      simp only [Y, Fin.addCases_left]
      exact integratedBareWord_even L hL M v χ φ hφ k
    · intro k
      simpa only [Y, Fin.addCases_right] using hV
  let X (i : I) := referenceUV_externalSubstitution P (Y i)
  have hCom (i j : I) : Commute (X i) (X j) := ((hY i).commute _).map _
  have hFormal := referenceUV_torusCumulant_insertInteraction_traceProduct
    L h (h+(n : ℤ)) M P Y hY g p m hgp hgm hpm S hg hp hm v hv
  change gaussianCovarianceJointCumulant C
      (fun i : ↥(insert g S) => referenceUV_externalSubstitution P
        (if i.val = g then V else Y i)) =
      (∫ z : T × T, v (z.1-z.2) • K' (insert m (insert p S)) z) +
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : T × T, v (z.1-z.2) • (K' (insert p a.1.support) z * K' (insert m a.2.support) z) at hFormal
  have hArg : (fun i : ↥(insert g S) => referenceUV_externalSubstitution P
        (if i.val = g then V else Y i)) = fun i : ↥(insert g S) => X i := by
    funext i
    by_cases hi : i.val = g
    · have hh : Y g = V := by simp only [Y, g, Fin.addCases_right]
      simp only [X, hi, hh, ite_true]
    · simp only [ite_eq_right hi, X]
  rw [hArg] at hFormal
  have hReindex := referenceUV_gaussianCovarianceJointCumulant_insert_last C S g hg E X hCom
  have hbase : (fun i : Fin (r+q) => X (E i)) = fun i => referenceUV_externalSubstitution P (base i) := by
    funext i
    change referenceUV_externalSubstitution P (Fin.addCases (motive := fun _ => Algebra A)
      base (fun _ : Fin 3 => V) (Fin.castAdd 3 i)) = _
    rw [Fin.addCases_left]
  have hXg : X g = referenceUV_externalSubstitution P V := by simp only [X, Y, g, Fin.addCases_right]
  rw [hbase, hXg] at hReindex
  have hLHS := integratedBareCumulant_appendCoupling (r := r) L hL M h n v χ φ hφ P
  change _ = gaussianCovarianceJointCumulant C (Fin.lastCases (referenceUV_externalSubstitution P V)
    (fun i : Fin (r+q) => referenceUV_externalSubstitution P (base i))) at hLHS
  have hWord (i : I) (z : T × T) :
      W i z = referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i := by
    refine Fin.addCases (m := r+q) (n := 3) (motive := fun i =>
      W i z = referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i) ?_ ?_ i
    · intro k
      have hS : Fin.castAdd 3 k ∈ S := Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
      have hkg : Fin.castAdd 3 k ≠ g := fun h => hg (h ▸ hS)
      have hkp : Fin.castAdd 3 k ≠ p := fun h => hp (h ▸ hS)
      have hkm : Fin.castAdd 3 k ≠ m := fun h => hm (h ▸ hS)
      simp only [W, ite_eq_right hkg, ite_eq_right hkp, ite_eq_right hkm, Y,
        referenceUV_torusMarkedLabeledWord, Fin.addCases_left, base]
    · intro k
      by_cases h0 : k = 0
      · subst k
        change W g z = _
        simp only [W, ite_true, referenceUV_torusMarkedLabeledWord, Fin.addCases_right,
          ρ]
      by_cases h1 : k = 1
      · subst k
        change W p z = _
        simp [W, hgp.symm, referenceUV_torusMarkedLabeledWord, Fin.addCases_right, ρ]
      have h2 : k = 2 := by
        apply Fin.ext
        have h00 : k.val ≠ 0 := fun h => h0 (Fin.ext h)
        have h11 : k.val ≠ 1 := fun h => h1 (Fin.ext h)
        have hk := k.isLt
        change k.val = 2
        omega
      subst k
      change W m z = _
      simp [W, hgm.symm, hpm.symm, referenceUV_torusMarkedLabeledWord, Fin.addCases_right, ρ]
  have hK (U : Finset I) (z : T × T) : K' U z = K U z := by
    unfold K' K referenceUV_torusMarkedLabeledCumulant
    simp_rw [hWord]
    rfl
  simp_rw [hK] at hFormal
  have hTrace (z : T × T) : K (insert m (insert p S)) z =
      referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z :=
    markedLabeledCumulant_fullTrace_eq L hL M h n v χ φ hφ P z
  simp_rw [hTrace] at hFormal
  refine hLHS.trans (hReindex.symm.trans (hFormal.trans ?_))
  apply congrArg (fun b : Algebra d =>
    (∫ z : T × T, v (z.1-z.2) • referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z) + b)
  exact referenceUV_labelAntidiagonal_sum_eq_powerset S
    (fun a b => ∫ z : T × T, v (z.1-z.2) • (K (insert p a) z * K (insert m b) z))

end TiltedIsing.Impl.RG
