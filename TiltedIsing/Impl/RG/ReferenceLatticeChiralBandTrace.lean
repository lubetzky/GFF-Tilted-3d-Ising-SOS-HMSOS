-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralDeterminant
import TiltedIsing.Impl.RG.ReferenceLatticeMixedBubbleDifference
import TiltedIsing.Impl.RG.ReferenceLatticeTorusImage
import Mathlib.Tactic

/-! # Signed trace of a pair of chiral shell bands -/

public section

open scoped BigOperators
open Classical

namespace TiltedIsing.Impl.RG

private theorem mixedCutoffPropagator_zero_off_retained
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (M : ℤ) (ω : Bool) (k : ℤ × ℤ)
    (hk : k ∉ referenceLatticeRetainedModeSet χ B N) :
    referenceLatticeMixedCutoffPropagator χ B M N ω k = 0 := by
  apply Finset.sum_eq_zero
  intro h hh
  exact referenceLatticeShellPropagator_zero_off_retained χ B N h
    (Finset.mem_Icc.mp hh).2 ω k hk

/-- The signed quadratic trace of two independently truncated bands is the
mixed-bubble pairing on the retained difference set. The Fourier coefficients
of both fields are normalized by the physical area. -/
theorem referenceLatticeChiralBandMatrix_trace_mul_eq_mixedBubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M M' : ℤ) (a b : (ℤ × ℤ) → ℂ) :
    (referenceLatticeChiralBandMatrix χ B hB N ω M a *
      referenceLatticeChiralBandMatrix χ B hB N ω M' b).trace =
      (referenceLatticeVolume B : ℂ) *
        ∑ p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N),
          referenceLatticeMixedCutoffBubble χ B hB N M M' ω p * a p * b (-p) := by
  let D := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
  let e := referenceLatticeModeEnumeration χ B hB N
  let g := referenceLatticeMixedCutoffPropagator χ B M N ω
  let g' := referenceLatticeMixedCutoffPropagator χ B M' N ω
  let f := fun (p : ℤ × ℤ) (k : ReferenceLatticeRetainedMode χ B hB N) =>
    g (k.1 + p) * g' k.1 * a p * b (-p)
  have htrace :
      (referenceLatticeChiralBandMatrix χ B hB N ω M a *
        referenceLatticeChiralBandMatrix χ B hB N ω M' b).trace =
        ∑ k : ReferenceLatticeRetainedMode χ B hB N, ∑ i, f ((e i).1 - k.1) k := by
    rw [← e.sum_comp (fun k => ∑ i, f ((e i).1 - k.1) k)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, referenceLatticeChiralBandMatrix]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f, g, g', e]
    rw [show (e j).1 + ((e i).1 - (e j).1) = (e i).1 by abel, neg_sub]
    ring
  have hgroup (k : ReferenceLatticeRetainedMode χ B hB N) :
      (∑ i, f ((e i).1 - k.1) k) = ∑ p ∈ D, f p k := by
    let labels := (Finset.univ : Finset (Fin (Fintype.card
      (ReferenceLatticeRetainedMode χ B hB N)))).image (fun i => (e i).1 - k.1)
    have hsub : labels ⊆ D := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      apply Finset.mem_image.mpr
      exact ⟨(e i, k), Finset.mem_univ _, rfl⟩
    calc
      _ = ∑ p ∈ labels, f p k := by
        rw [Finset.sum_image]
        intro i _ j _ hij
        exact e.injective (Subtype.ext (sub_left_injective hij))
      _ = _ := by
        apply Finset.sum_subset hsub
        intro p _ hp
        have hoff : k.1 + p ∉ referenceLatticeRetainedModeSet χ B N := by
          intro hk
          let l : ReferenceLatticeRetainedMode χ B hB N := ⟨k.1 + p, hk⟩
          apply hp
          apply Finset.mem_image.mpr
          refine ⟨e.symm l, Finset.mem_univ _, ?_⟩
          rw [e.apply_symm_apply]
          change k.1 + p - k.1 = p
          abel
        simp [f, g, mixedCutoffPropagator_zero_off_retained χ B N M ω _ hoff]
  rw [htrace]
  simp_rw [hgroup]
  change (∑ k, ∑ p ∈ D, f p k) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [f, g, g', ← Finset.sum_mul, referenceLatticeMixedCutoffBubble]
  have hV : (referenceLatticeVolume B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]

/-- A pair of high bands is bounded by its two Fourier ℓ² norms and the
mixed-bubble constant, with the factor of physical area from Parseval. -/
theorem referenceLatticeChiralBandMatrix_trace_mul_norm_le_of_mixedBubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M M' : ℤ) (a b : (ℤ × ℤ) → ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ p, ‖referenceLatticeMixedCutoffBubble χ B hB N M M' ω p‖ ≤ C) :
    let D := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
    ‖(referenceLatticeChiralBandMatrix χ B hB N ω M a *
      referenceLatticeChiralBandMatrix χ B hB N ω M' b).trace‖ ≤
      referenceLatticeVolume B * C * Real.sqrt (∑ p ∈ D, ‖a p‖ ^ 2) *
        Real.sqrt (∑ p ∈ D, ‖b (-p)‖ ^ 2) := by
  dsimp only
  let D := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
  have hV := (referenceLatticeVolume_pos B hB).le
  rw [referenceLatticeChiralBandMatrix_trace_mul_eq_mixedBubble, norm_mul,
    Complex.norm_of_nonneg hV]
  calc
    _ ≤ referenceLatticeVolume B * (∑ p ∈ D,
        ‖referenceLatticeMixedCutoffBubble χ B hB N M M' ω p * a p * b (-p)‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hV
    _ ≤ referenceLatticeVolume B * (C * ∑ p ∈ D, ‖a p‖ * ‖b (-p)‖) := by
      apply mul_le_mul_of_nonneg_left _ hV
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (h p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt D (fun p => ‖a p‖) (fun p => ‖b (-p)‖))
          (mul_nonneg hV hC)

/-- The retained transfer set is closed under reflection, by swapping the
two retained mode labels. -/
theorem referenceLatticeCarrierDifferenceSet_neg_mem (D : ReferenceLatticeCarrierDatum)
    {p : ℤ × ℤ} (hp : p ∈ referenceLatticeCarrierDifferenceSet D) :
    -p ∈ referenceLatticeCarrierDifferenceSet D := by
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
  apply Finset.mem_image.mpr
  refine ⟨(j, i), Finset.mem_univ _, ?_⟩
  change j.1 - i.1 = -(i.1 - j.1)
  abel

/-- Bounded-degree near pairs of localized fields cost only the sum of
their squared Fourier masses. The constant is common to the shape family,
chirality, cutoff, all lower band scales and all neighborhoods. -/
theorem referenceLatticeChiralBandMatrix_compact_near_trace_sum_le
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • S).det ≠ 0) (N : ℕ) (ω : Bool) (n d : ℕ)
        (M : Fin n → ℤ) (a : Fin n → (ℤ × ℤ) → ℂ) (near : Fin n → Finset (Fin n)),
      (∀ i j, j ∈ near i ↔ i ∈ near j) → (∀ i, (near i).card ≤ d) →
      let B := t • S
      let D := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
      ∑ i, ∑ j ∈ near i,
        ‖(referenceLatticeChiralBandMatrix χ B hB N ω (M i) (a i) *
          referenceLatticeChiralBandMatrix χ B hB N ω (M j) (a j)).trace‖ ≤
        C * referenceLatticeVolume B * (d : ℝ) * ∑ i, ∑ p ∈ D, ‖a i p‖ ^ 2 := by
  obtain ⟨C, hC, hχ⟩ := referenceLattice_compact_mixedBubble_uniformBound χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro S hS t ht hB N ω n d M a near hsym hdeg
  dsimp only
  let B := t • S
  let carrier := referenceLatticeDatum χ B hB N
  let D := referenceLatticeCarrierDifferenceSet carrier
  let w := fun i => ∑ p ∈ D, ‖a i p‖ ^ 2
  let H := C * referenceLatticeVolume B
  have hH : 0 ≤ H := mul_nonneg hC (referenceLatticeVolume_pos B hB).le
  have hw (i) : 0 ≤ w i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hreflect (i) : (∑ p ∈ D, ‖a i (-p)‖ ^ 2) = w i := by
    apply Finset.sum_nbij' (fun p => -p) (fun p => -p)
    · intro p hp
      exact referenceLatticeCarrierDifferenceSet_neg_mem carrier hp
    · intro p hp
      exact referenceLatticeCarrierDifferenceSet_neg_mem carrier hp
    · simp
    · simp
    · intros
      rfl
  have hpair (i j) :
      ‖(referenceLatticeChiralBandMatrix χ B hB N ω (M i) (a i) *
        referenceLatticeChiralBandMatrix χ B hB N ω (M j) (a j)).trace‖ ≤
        H * ((w i + w j) / 2) := by
    have hb := referenceLatticeChiralBandMatrix_trace_mul_norm_le_of_mixedBubble χ B hB N ω
      (M i) (M j) (a i) (a j) C hC (hχ S hS t ht hB N (M i) (M j) ω)
    change _ ≤ referenceLatticeVolume B * C * Real.sqrt (w i) *
      Real.sqrt (∑ p ∈ D, ‖a j (-p)‖ ^ 2) at hb
    rw [hreflect j, mul_comm (referenceLatticeVolume B) C, mul_assoc] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hH)
    nlinarith [sq_nonneg (Real.sqrt (w i) - Real.sqrt (w j)),
      Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
  have hswap : (∑ i, ∑ j ∈ near i, w j) = ∑ i, ∑ _j ∈ near i, w i := by
    have hfilter (i : Fin n) : Finset.univ.filter (fun j => j ∈ near i) = near i := by
      ext j
      simp
    have hf (i : Fin n) (F : Fin n → ℝ) :
        (∑ j ∈ near i, F j) = ∑ j, if j ∈ near i then F j else 0 := by
      rw [← Finset.sum_filter, hfilter i]
    simp_rw [hf]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i ∈ near j
    · simp [h, (hsym j i).mp h]
    · simp [h, mt (hsym j i).mpr h]
  have hsum : (∑ i, ∑ _j ∈ near i, w i) ≤ (d : ℝ) * ∑ i, w i := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast hdeg i) (hw i)
  change _ ≤ H * (d : ℝ) * ∑ i, w i
  calc
    _ ≤ ∑ i, ∑ j ∈ near i, H * ((w i + w j) / 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = H * (∑ i, ∑ _j ∈ near i, w i) := by
      simp only [← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul,
        Finset.sum_add_distrib, hswap]
      ring
    _ ≤ _ := by rw [mul_assoc H]; exact mul_le_mul_of_nonneg_left hsum hH

end TiltedIsing.Impl.RG
