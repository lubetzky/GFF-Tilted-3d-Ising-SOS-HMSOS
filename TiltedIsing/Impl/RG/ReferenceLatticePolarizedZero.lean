-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticePolarizedSeparation
public import TiltedIsing.Impl.RG.ReferenceLatticePolarizedCoefficient
import Mathlib.Tactic

/-! # Polarized coefficients at zero source momentum -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- Chiralities of source and interaction legs in a polarized coefficient. -/
@[expose] def referenceLatticePolarizedZeroChirality {m r : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (s : ∀ i, {a // a ∈ J i})
    (_t : Fin r → ℤ × ℤ) (x : Fin m ⊕ₗ Fin r) :
    Fin (referenceLatticeZeroSectorDegree x) → Bool :=
  match x with
  | .inl j => fun _ => (s j).val.chirality
  | .inr _ => fun k => decide (k.val = 0)

/-- Split the finite polarized coefficient into source choices and interaction
momentum choices when all source frequencies vanish. -/
theorem referenceLatticeCarrierPolarizedCoefficient_eq_zeroSector
    (C : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource)
    (hJ : ∀ i a, a ∈ J i → a.momentum = 0) (r : ℕ) :
    referenceLatticeCarrierPolarizedCoefficient C v J r =
      (r.factorial : ℂ)⁻¹ * ∑ s : (∀ i, {a // a ∈ J i}),
        (∏ i, (s i).val.coefficient) *
          ∑ t : Fin r → {q // q ∈ referenceLatticeCarrierDifferenceSet C},
            (∏ i, C.volume * v (t i).val) *
              referenceLatticeCarrierGroupedWickWeight C referenceLatticeZeroSectorDegree
                (referenceLatticePolarizedZeroChirality J s (fun i => (t i).val))
                (referenceLatticeZeroSectorMomentum (fun i => (t i).val)) := by
  let A (i : Fin m ⊕ₗ Fin r) : Type := match i with
    | .inl j => {a // a ∈ J j}
    | .inr _ => {p // p ∈ referenceLatticeCarrierDifferenceSet C}
  letI instA : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
    match i with
    | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
    | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceLatticeCarrierDifferenceSet C})
  let c (i : Fin m ⊕ₗ Fin r) : A i → ℂ := match i with
    | .inl _ => fun a => a.val.coefficient
    | .inr _ => fun p => C.volume * v p.val
  let χ (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) :
      Fin (referenceLatticeZeroSectorDegree i) → Bool := match i with
    | .inl j => fun _ => (a (Sum.inl j)).val.chirality
    | .inr _ => fun k => decide (k.val = 0)
  let p (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) :
      Fin (referenceLatticeZeroSectorDegree i) → ℤ × ℤ := match i with
    | .inl j => fun _ => (a (Sum.inl j)).val.momentum
    | .inr j => fun k => if k.val = 0 then (a (Sum.inr j)).val else -(a (Sum.inr j)).val
  let F (a : (i : Fin m ⊕ₗ Fin r) → A i) : ℂ :=
    (∏ i, c i (a i)) * referenceLatticeCarrierGroupedWickWeight C
      referenceLatticeZeroSectorDegree (χ a) (p a)
  have hg : referenceLatticeCarrierPolarizedCoefficient C v J r =
      (r.factorial : ℂ)⁻¹ * ∑ a, F a := by
    exact referenceLatticeCarrierPolarizedCoefficient_eq_grouped C v hm J r
  rw [hg]
  have hre := @referenceLattice_sum_source_interaction_choices m r
    (fun i => {a // a ∈ J i}) {q // q ∈ referenceLatticeCarrierDifferenceSet C}
    (fun i => inferInstance) inferInstance instA F
  have hre' : (∑ a, F a) = ∑ s, ∑ t, F (Sum.rec s t) := by
    convert hre using 1 <;> apply Finset.sum_congr <;> simp
  rw [hre']
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hp : p (Sum.rec s t) = referenceLatticeZeroSectorMomentum (fun i => (t i).val) := by
    funext i k
    change Fin m ⊕ Fin r at i
    cases i with
    | inl j => exact hJ j (s j).val (s j).property
    | inr j => rfl
  have hc : χ (Sum.rec s t) = referenceLatticePolarizedZeroChirality J s (fun i => (t i).val) := by
    funext i k
    change Fin m ⊕ Fin r at i
    cases i <;> rfl
  simp only [F, hp, hc]
  have hw : (∏ i, c i (Sum.rec s t i)) =
      (∏ i, (s i).val.coefficient) * ∏ i, C.volume * v (t i).val := by
    convert referenceLattice_prod_source_interaction_weights
      (fun i => (s i).val.coefficient) (fun i => C.volume * v (t i).val) using 1
    apply Finset.prod_congr rfl
    intro i _
    change Fin m ⊕ Fin r at i
    cases i <;> rfl
  rw [← mul_assoc]
  apply congrArg (fun z : ℂ => z * _)
  convert hw using 1 <;> apply Finset.prod_congr <;> simp
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- At fixed admissible shape and scale, nonzero interaction transfers do not
contribute to a polarized coefficient with zero-momentum source legs after UV removal. -/
theorem referenceLatticeCarrierPolarizedCoefficient_harmonic_separation
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource)
    (hJ : ∀ i x, x ∈ J i → x.momentum = 0) (r : ℕ)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1) :
    Tendsto (fun N =>
      referenceLatticeCarrierPolarizedCoefficient (referenceLatticeDatum profile (a • S) hB N) v J r -
      referenceLatticeCarrierPolarizedCoefficient (referenceLatticeDatum profile (a • S) hB N)
        referenceLatticeHarmonicSample J r) atTop (𝓝 0) := by
  let T (N : ℕ) := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile (a • S) hB N)
  have h := referenceLatticeZeroSectorVertices_harmonic_separation_normalized
    profile K hK hdet hvol S hS a ha hB hm r v hv hv0
    (Finset.univ : Finset (∀ i, {x // x ∈ J i}))
    (fun s => ∏ i, (s i).val.coefficient) (referenceLatticeVolume (a • S) : ℂ)
    (referenceLatticePolarizedZeroChirality J) T
  convert h using 1
  funext N
  rw [referenceLatticeCarrierPolarizedCoefficient_eq_zeroSector _ _ hm J hJ r,
    referenceLatticeCarrierPolarizedCoefficient_eq_zeroSector _ _ hm J hJ r]
  simp only [Finset.sum_sub_distrib, mul_sub]
  rfl

/-- The two opposite-chirality density insertions at zero transfer. -/
@[expose] def referenceLatticeZeroTransferSources (ω : Bool) :
    Fin 2 → ReferenceDensityTorusSource := fun i =>
  if i = 0 then {⟨!ω, 0, 1⟩} else {⟨ω, 0, 1⟩}

/-- The volume-normalized polarized zero-transfer coefficient. -/
@[expose] noncomputable def referenceLatticePolarizedZeroTransfer
    (C : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ) (ω : Bool) (r : ℕ) : ℂ :=
  C.volume * referenceLatticeCarrierPolarizedCoefficient C v (referenceLatticeZeroTransferSources ω) r

/-- The polarized zero-transfer coefficient separates from the harmonic
interaction after UV removal at every fixed admissible shape and scale. -/
theorem referenceLatticePolarizedZeroTransfer_harmonic_separation
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    (ω : Bool) (r : ℕ) (v : (ℤ × ℤ) → ℂ)
    (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1) :
    Tendsto (fun N =>
      referenceLatticePolarizedZeroTransfer (referenceLatticeDatum profile (a • S) hB N) v ω r -
      referenceLatticePolarizedZeroTransfer (referenceLatticeDatum profile (a • S) hB N)
        referenceLatticeHarmonicSample ω r) atTop (𝓝 0) := by
  have hJ : ∀ i x, x ∈ referenceLatticeZeroTransferSources ω i → x.momentum = 0 := by
    intro i x hx
    by_cases hi : i = 0 <;> simp [referenceLatticeZeroTransferSources, hi] at hx <;> subst x <;> rfl
  have h := (referenceLatticeCarrierPolarizedCoefficient_harmonic_separation
    profile K hK hdet hvol S hS a ha hB (by decide)
    (referenceLatticeZeroTransferSources ω) hJ r v hv hv0).const_mul
      (referenceLatticeVolume (a • S) : ℂ)
  convert h using 1
  · funext N
    simp only [referenceLatticePolarizedZeroTransfer, referenceLatticeDatum, mul_sub]
  · simp

end TiltedIsing.Impl.RG
