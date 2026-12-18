-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVWordMass
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Tactic

/-! # Degree and order reindexing for the marked UV words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Positive even degree, positive coupling order (indexed from zero),
and the ordered colour of each exterior field. -/
abbrev NativeUVMarkedIndex := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)

/-- In the native field units the positive-order marked coefficient carries
only the scaled coupling power and the volume-independent source factor. -/
@[expose] noncomputable def nativeUVMarkedMeasure
    (z q : ℂ)
    (U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (l : NativeUVMarkedIndex) :
    VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ :=
  (z^(l.2.1+1) * q) • U l.1.val l.1.property l.2.2 (l.2.1+1)

/-- The pinned C.3 mass budget applies to the very same rows entering the
native shell, with source factor `‖q‖ₑ` and half the UV weight exponent. -/
theorem nativeUVMarkedMeasure_mass_le
    (T κ ρ : ℝ) [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)]
    (hκ : 0 ≤ κ) (z q : ℂ)
    (U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
      (fun _ _ => []) (nativeUVMarkedMeasure z q U) ≤
      ‖q‖ₑ * ∑' r : ℕ, ENNReal.ofReal (‖z‖^(r+1)) *
        ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (ρ^f) * ∑ β, ∫⁻ y,
            nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ y) ∂(U f hf β (r+1)).variation
        else 0 := by
  classical
  let F := {f : ℕ // 2 ≤ f ∧ Even f}
  let A (f : F) (r : ℕ) (β : Fin f.val → Bool × Bool) :=
    ∫⁻ y, nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ y) ∂(U f.val f.property β (r+1)).variation
  unfold nativeJetFamilyMass
  calc
    _ ≤ ∑' l : NativeUVMarkedIndex,
      ‖q‖ₑ * (ENNReal.ofReal (‖z‖^(l.2.1+1)) *
        (ENNReal.ofReal (ρ^l.1.val) * A l.1 l.2.1 l.2.2)) := by
      apply ENNReal.tsum_le_tsum
      intro l
      refine (nativeUVInteraction_pinnedWord_mass_le T κ ρ hκ (z^(l.2.1+1)*q)
        (U l.1.val l.1.property l.2.2 (l.2.1+1))).trans_eq ?_
      rw [enorm_mul, ← ofReal_norm, norm_pow]
      dsimp only [A, nativeUVMarkedMeasure]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
      simp_rw [ENNReal.tsum_prod', tsum_fintype, ← Finset.mul_sum, ← mul_assoc]
      rw [ENNReal.tsum_comm]
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro r
      simp_rw [mul_assoc]
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      refine (le_of_eq ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective
        (f := (Subtype.val : F → ℕ)) Subtype.val_injective
        (fun f => if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (ρ^f) * ∑ β, ∫⁻ y,
            nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ y) ∂(U f hf β (r+1)).variation
          else 0))
      apply tsum_congr
      intro f
      simp only [A, dif_pos f.property]

/-- Absolute mass and the signed sums by coupling order give the full
coordinate reconstruction on the countable family of individual marked
words. Homogeneous degree permits only the matching degree in each read. -/
theorem nativeUVMarkedMeasure_hasSum_of_orders
    (c L T κ ρ : ℝ) [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (a z q : ℂ)
    (U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ f hf β r, IsFiniteMeasure (U f hf β (r+1)).variation]
    (H : Alg (irDim c L)) :
    nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
      (fun _ _ => []) (nativeUVMarkedMeasure z q U) < ⊤ →
    (∀ u : Finset (Fin (4 * irDim c L)), ∀ hu : 2 ≤ u.card ∧ Even u.card,
      HasSum (fun r : ℕ => (z^(r+1) * q) *
        ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β (fun _ : Fin 1 => fun _ => 1) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U u.card hu β (r+1))])
        ((basis _).coord u H)) →
    (∀ u : Finset (Fin (4 * irDim c L)), ¬ (2 ≤ u.card ∧ Even u.card) → (basis _).coord u H = 0) →
    let W (l : NativeUVMarkedIndex) :=
      nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (nativeUVMarkedMeasure z q U l)
    (∀ u, Summable (fun l => ‖(basis _).coord u (W l)‖)) ∧
      (∀ u, HasSum (fun l => (basis _).coord u (W l)) ((basis _).coord u H)) := by
  classical
  intro hMass hOrder hZero W
  let finite (l : NativeUVMarkedIndex) : IsFiniteMeasure (nativeUVMarkedMeasure z q U l).variation := by
    rw [nativeUVMarkedMeasure, VectorMeasure.variation_smul]
    infer_instance
  have hOff (u : Finset (Fin (4 * irDim c L))) (l : NativeUVMarkedIndex)
      (hu : u.card ≠ l.1.val) :
      (basis _).coord u (W l) = 0 := by
    unfold W
    rw [coord_nativeSuccessorPairedJetWord]
    unfold nativeSuccessorPairedJetCoord
    have h (y : (Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) :
        (basis _).coord u (ExteriorAlgebra.ιMulti ℂ l.1.val
          (fun i => nativeOrdinaryOccurrenceJet c L T a (l.2.2 i) [] (y (.inl i)))) = 0 :=
      coord_wedge_eq_zero_of_card_ne _ u (2 * irDim c L) (by omega) hu
    simp only [List.map_nil, h, VectorMeasure.integral_zero]
  have hAbs (u : Finset (Fin (4 * irDim c L))) :
      Summable (fun l : NativeUVMarkedIndex => ‖(basis _).coord u (W l)‖) := by
    by_cases hu : u.Nonempty
    · simpa only [W, coord_nativeSuccessorPairedJetWord] using
        summable_norm_nativeSuccessorPairedJetCoord_of_mass
          (fun l : NativeUVMarkedIndex => l.1.val) c L T κ ρ 1 1 hκ hρ zero_lt_one a u hu
          (fun l => l.2.2) (fun _ _ => []) (by simp) (nativeUVMarkedMeasure z q U) hMass
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hu
      have hz (l : NativeUVMarkedIndex) : (basis _).coord u (W l) = 0 :=
        hOff u l (by rw [hempty, Finset.card_empty]; have := l.1.property.1; omega)
      simp only [hz, norm_zero, summable_zero]
  refine ⟨hAbs, fun u => ?_⟩
  let C (l : NativeUVMarkedIndex) := (basis _).coord u (W l)
  have hC : Summable C := (hAbs u).of_norm
  by_cases hu : 2 ≤ u.card ∧ Even u.card
  · let f : {f : ℕ // 2 ≤ f ∧ Even f} := ⟨u.card, hu⟩
    have hOne : (∑' l, C l) = ∑' r : ℕ, ∑ β, C ⟨f,(r,β)⟩ := by
      rw [hC.tsum_sigma, tsum_eq_single f]
      · rw [(hC.sigma_factor f).tsum_prod' (fun _ => (hasSum_fintype _).summable)]
        simp only [tsum_fintype]
      · intro j hj
        have hz (p : ℕ × (Fin j.val → Bool × Bool)) : C ⟨j,p⟩ = 0 :=
          hOff u ⟨j,p⟩ (fun he => hj (Subtype.ext he.symm))
        simp only [hz, tsum_zero]
    have hRead (r : ℕ) : (∑ β, C ⟨f,(r,β)⟩) = (z^(r+1)*q) *
        ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β (fun _ : Fin 1 => fun _ => 1) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U u.card hu β (r+1))] := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ =>
        nativeUVInteraction_pinnedWord_coord c L T a _ u β (U u.card hu β (r+1))
    have he : (∑' l, C l) = (basis _).coord u H := by
      rw [hOne, tsum_congr hRead, (hOrder u hu).tsum_eq]
    rw [← he]
    exact hC.hasSum
  · have hz (l : NativeUVMarkedIndex) : C l = 0 :=
      hOff u l (fun he => hu (he.symm ▸ l.1.property))
    change HasSum C ((basis _).coord u H)
    rw [show C = (fun _ => 0) from funext hz, hZero u hu]
    exact hasSum_zero

end TiltedIsing.Impl.Reference.Packet7R1
