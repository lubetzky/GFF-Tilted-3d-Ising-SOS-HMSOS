-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScaleNorm
import Mathlib.Tactic

/-! # The canonical exterior-degree selection for the UV norm -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The first (f) exterior generators, in their natural order. -/
@[expose] def referenceUV_exteriorPrefix (d f : ℕ) : Finset (Fin (2*d)) :=
  Finset.univ.filter (fun i => i.val < f)

theorem referenceUV_exteriorPrefix_card {d f : ℕ} (hf : f ≤ 2*d) :
    (referenceUV_exteriorPrefix d f).card = f := by
  have he : referenceUV_exteriorPrefix d f = Finset.univ.map (Fin.castLEEmb hf) := by
    ext i
    simp only [referenceUV_exteriorPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The degrees with an irrelevant sector and at least two fermions
that can occur at joint order ((r,q)). -/
@[expose] def referenceUV_irrelevantDegrees (r q : ℕ) : Finset ℕ :=
  (Finset.range (4*r+2*q+1)).filter
    (fun f => 2 ≤ f ∧ Even f ∧ referenceUV_uvIrrelevantPair q f)

/-- One exterior representative for each irrelevant fermion degree. -/
@[expose] def referenceUV_canonicalIrrelevantExteriors (r q : ℕ) :
    Finset (Finset (Fin (2*(2*r+q)))) :=
  (referenceUV_irrelevantDegrees r q).image (referenceUV_exteriorPrefix (2*r+q))

theorem referenceUV_canonicalIrrelevantExteriors_card_inj (r q : ℕ) :
    Set.InjOn Finset.card (↑(referenceUV_canonicalIrrelevantExteriors r q) :
      Set (Finset (Fin (2*(2*r+q))))) := by
  intro u hu v hv he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
  have hf' : f ≤ 2*(2*r+q) := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
    omega
  have hg' : g ≤ 2*(2*r+q) := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
    omega
  rw [referenceUV_exteriorPrefix_card hf', referenceUV_exteriorPrefix_card hg'] at he
  rw [he]

theorem referenceUV_canonicalIrrelevantExteriors_mem (r q : ℕ)
    (u : referenceUV_canonicalIrrelevantExteriors r q) :
    2 ≤ u.val.card ∧ Even u.val.card ∧ referenceUV_uvIrrelevantPair q u.val.card := by
  obtain ⟨f,hf,he⟩ := Finset.mem_image.mp u.property
  rw [← he, referenceUV_exteriorPrefix_card (by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
    omega)]
  exact (Finset.mem_filter.mp hf).2

/-- Use the first available slot as the common pin for the norm. -/
@[expose] def referenceUV_canonicalIrrelevantPin (r q : ℕ)
    (u : referenceUV_canonicalIrrelevantExteriors r q) : Fin u.val.card ⊕ Fin q :=
  finSumFinEquiv.symm ⟨0, by have h := (referenceUV_canonicalIrrelevantExteriors_mem r q u).1; omega⟩

private theorem canonical_degree_sum (r q : ℕ) (F : ℕ → ℝ≥0∞) :
    ∑ u : referenceUV_canonicalIrrelevantExteriors r q, F u.val.card =
      ∑ f ∈ referenceUV_irrelevantDegrees r q, F f := by
  classical
  rw [← Finset.attach_eq_univ,
    Finset.sum_attach (referenceUV_canonicalIrrelevantExteriors r q) (fun u => F u.card)]
  unfold referenceUV_canonicalIrrelevantExteriors
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro f hf
    rw [referenceUV_exteriorPrefix_card]
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
    omega
  · intro f hf g hg he
    have hf' : f ≤ 2*(2*r+q) := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
      omega
    have hg' : g ≤ 2*(2*r+q) := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
      omega
    have h := congrArg Finset.card he
    rwa [referenceUV_exteriorPrefix_card hf', referenceUV_exteriorPrefix_card hg'] at h

private theorem canonical_steinerMass
    (L : ℝ) [Fact (0 < L)] (δ A : ℝ) (r q : ℕ)
    (K : ∀ f, (Fin q → Bool) → (Fin f → Bool × Bool) →
      (Fin f ⊕ Fin q) → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hz : ∀ f, 4*r+2*q < f → ∀ χ α j, K f χ α j = 0) :
    let V (f : ℕ) :=
      if he : 2 ≤ f ∧ Even f ∧ referenceUV_uvIrrelevantPair q f then
        ENNReal.ofReal (A^f) * ∑ χ, ∑ α, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (K f χ α (finSumFinEquiv.symm ⟨0,by have h := he.1; omega⟩)).variation
      else 0
    referenceUV_torusSelectedSteinerMass L δ A (referenceUV_canonicalIrrelevantExteriors r q)
      (fun u χ α => K u.val.card χ α (referenceUV_canonicalIrrelevantPin r q u)) =
      ∑' f, V f := by
  classical
  intro V
  unfold referenceUV_torusSelectedSteinerMass
  calc
    _ = ∑ u : referenceUV_canonicalIrrelevantExteriors r q, V u.val.card := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [V, dite_eq_left (referenceUV_canonicalIrrelevantExteriors_mem r q u)]
      rfl
    _ = ∑ f ∈ referenceUV_irrelevantDegrees r q, V f := canonical_degree_sum r q V
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro f hf
      by_cases h : 2 ≤ f ∧ Even f ∧ referenceUV_uvIrrelevantPair q f
      · have hd : 4*r+2*q < f := by
          by_contra! hb
          exact hf (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
        simp only [V, dite_eq_left h, hz f hd, VectorMeasure.variation_zero,
          lintegral_zero_measure, Finset.sum_const_zero, mul_zero]
      · exact dite_eq_right h

/-- The canonical selected output norm is the actual irrelevant
coefficient norm indexed by fermion degree. -/
theorem referenceUV_torusCanonicalIrrelevantMass_eq
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (n : ℕ)
    (δ A : ℝ) (r q : ℕ) :
    referenceUV_torusSelectedSteinerMass L δ A (referenceUV_canonicalIrrelevantExteriors r q)
      (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M h n
        (referenceUV_canonicalIrrelevantPin r q u)) =
    ∑' f, if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0 := by
  classical
  refine (canonical_steinerMass L δ A r q
    (fun _ χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M h n) (fun _ hf χ α j =>
      referenceUV_torusCoefficient_eq_zero_of_bareDegree_lt hf L hL v χ α M h n j)).trans ?_
  apply tsum_congr
  intro f
  by_cases hi : referenceUV_uvIrrelevantPair q f
  · by_cases hf : 2 ≤ f ∧ Even f
    · simp [hi, hf, referenceUV_torusSteinerInputMass]
    · simp [hi, hf, referenceUV_torusSteinerInputMass]
  · simp [hi]

/-- The same degree readout for the norm of a cutoff difference. -/
theorem referenceUV_torusCanonicalIrrelevantDifferenceMass_eq
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (n n' : ℕ)
    (δ A : ℝ) (r q : ℕ) :
    referenceUV_torusSelectedSteinerMass L δ A (referenceUV_canonicalIrrelevantExteriors r q)
      (fun u χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M h n
        (referenceUV_canonicalIrrelevantPin r q u) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n'
          (referenceUV_canonicalIrrelevantPin r q u)) =
    ∑' f, if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0 := by
  classical
  refine (canonical_steinerMass L δ A r q
    (fun _ χ α j => referenceUV_torusCoefficient (r := r) L hL v χ α M h n j -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n' j) (fun _ hf χ α j => by
        rw [referenceUV_torusCoefficient_eq_zero_of_bareDegree_lt hf L hL v χ α M h n j,
          referenceUV_torusCoefficient_eq_zero_of_bareDegree_lt hf L hL v χ α M h n' j, sub_self])).trans ?_
  apply tsum_congr
  intro f
  by_cases hi : referenceUV_uvIrrelevantPair q f
  · by_cases hf : 2 ≤ f ∧ Even f
    · simp [hi, hf, referenceUV_torusSteinerInputDifferenceMass]
    · simp [hi, hf, referenceUV_torusSteinerInputDifferenceMass]
  · simp [hi]

set_option backward.isDefEq.respectTransparency false in
/-- The shell bound with every irrelevant fermion degree included. -/
theorem referenceUV_torusCanonicalIrrelevantShell_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) :
    let a := A/Real.sqrt 2
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h n δ A r q f
    let NI := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0)
    eta*N ≤ 1 →
    4 * (∑' r, ∑' q, γ^r * (ζ/2)^q * ∑' f, (if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputMass L hL v M (h-1) (1+n) δ a r q f else 0))≤
      (5/8 : ℝ≥0∞)*NI + 2*eta*N^2 := by
  classical
  intro a eta N NI hN
  have h := referenceUV_torusIrrelevantShell_summedNorm_le L hL hL₁ M h hh n hM
    v hv δ μ A hδ hμ hA hreserve hsmall hlinear hμbound γ ζ (fun r q => 2*r+q)
    referenceUV_canonicalIrrelevantExteriors referenceUV_canonicalIrrelevantExteriors_card_inj
    referenceUV_canonicalIrrelevantPin referenceUV_canonicalIrrelevantExteriors_mem hN
  simpa only [referenceUV_torusCanonicalIrrelevantMass_eq] using h

set_option backward.isDefEq.respectTransparency false in
/-- The shell bound with every irrelevant fermion degree included. -/
theorem referenceUV_torusCanonicalIrrelevantShell_difference_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n n' : ℕ) (hM : h+(n : ℤ) ≤ M) (hM' : h+(n' : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ B : ℝ≥0∞) :
    let a := A/Real.sqrt 2
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N (cut : ℕ) := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h cut δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f
    let NI := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0)
    eta*B ≤ 1 → N n ≤ B → N n' ≤ B →
    4 * (∑' r, ∑' q, γ^r * (ζ/2)^q * ∑' f, (if referenceUV_uvIrrelevantPair q f then
      referenceUV_torusSteinerInputDifferenceMass L hL v M (h-1) (1+n) (1+n') δ a r q f else 0))≤
      (5/8 : ℝ≥0∞)*NI + 4*eta*B*D := by
  classical
  intro a eta N D NI hB hn hn'
  have h := referenceUV_torusIrrelevantShell_difference_summedNorm_le L hL hL₁ M h hh n n' hM hM'
    v hv δ μ A hδ hμ hA hreserve hsmall hlinear hμbound γ ζ B (fun r q => 2*r+q)
    referenceUV_canonicalIrrelevantExteriors referenceUV_canonicalIrrelevantExteriors_card_inj
    referenceUV_canonicalIrrelevantPin referenceUV_canonicalIrrelevantExteriors_mem hB hn hn'
  simpa only [referenceUV_torusCanonicalIrrelevantDifferenceMass_eq] using h

end TiltedIsing.Impl.RG
