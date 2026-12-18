-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootLimit
import Mathlib.Tactic

/-! # Keep the complete labelled allocation in the correction envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

/-- The nonnegative bound for an allocated correction datum uses the
norm of each allocation factor separately. Both source labels may
occur on one child and every retained slot keeps its colour. -/
@[expose] noncomputable def vacuumPlanarAllocatedCorrectionEnvelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (E : SourceWord → Raw)
    (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) : ℝ :=
  ‖((r+1).factorial : ℂ)⁻¹‖ * (‖(e.length.factorial : ℂ)⁻¹‖ *
    ∑ owner : Fin e.length → Fin (r+1),
      ‖∏ i, ((subword e owner i).length.factorial : ℂ)‖ *
        ‖vacuumPlanarCorrectionColorEnvelope g d (fun i => E (subword e owner i)) n α x‖)

/-- The literal allocated color correction converges at a fixed
datum, with a bound on the ungrouped allocation and history sums.
The unary datum uses the same allocated formula since its unique
allocation puts all the original marks on its only input. -/
theorem vacuumPlanarAllocatedCorrection_limit_of_histories
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (K : I → SourceWord → Raw) (V E : SourceWord → Raw) (e : SourceWord)
    (hlim : ∀ u n α x, Tendsto (fun t => K t u n α x) l (𝓝 (V u n α x)))
    (hK : ∀ t u n α x, ‖K t u n α x‖ ≤ ‖E u n α x‖)
    (hV : ∀ u n α x, ‖V u n α x‖ ≤ ‖E u n α x‖)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (hE : ∀ (owner : Fin e.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => E (subword e owner j))) (a ∘ σ) (z ∘ σ) i‖)) :
    let row (U : SourceWord → Raw) := ((r+1).factorial : ℂ)⁻¹ *
      allocate e U (fun W => sourceRGRawColorContraction g (r+1) d W n α x)
    (∀ t, ‖row (K t)‖ ≤ vacuumPlanarAllocatedCorrectionEnvelope g d E e n α x) ∧
    Tendsto (fun t => row (K t)) l (𝓝 (row V)) := by
  intro row
  let F (U : SourceWord → Raw) (owner : Fin e.length → Fin (r+1)) :=
    sourceRGRawColorContraction g (r+1) d (fun i => U (subword e owner i)) n α x
  let M (owner : Fin e.length → Fin (r+1)) :=
    ‖vacuumPlanarCorrectionColorEnvelope g d (fun i => E (subword e owner i)) n α x‖
  have hRow (owner : Fin e.length → Fin (r+1)) :
      (∀ t, ‖F (K t) owner‖ ≤ M owner) ∧
      Tendsto (fun t => F (K t) owner) l (𝓝 (F V owner)) := by
    by_cases hn : n = d.external
    · subst n
      exact vacuumPlanarCorrectionColor_limit_of_histories g d (fun t i => K t (subword e owner i))
        (fun i => V (subword e owner i)) (fun i => E (subword e owner i))
        (fun i => hlim (subword e owner i)) (fun t i => hK t (subword e owner i))
        (fun i => hV (subword e owner i)) α x (hE owner α x)
    · have hz (B : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
          sourceRGRawSector B n α x = 0 := by
        unfold sourceRGRawSector
        rw [dite_eq_right hn]
      have hF (U : SourceWord → Raw) : F U owner = 0 :=
        hz (jetKernelOneStepAlternatingContraction d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun i => U (subword e owner i))))
      have hM : M owner = 0 := by
        change ‖sourceRGRawSector (n := d.external) (fun a z =>
          (vacuumPlanarCorrectionDatumEnvelope d.family g.value (sourceRGRawMaskedInput
            d.family d.mask (fun i => E (subword e owner i))) a z : ℂ)) n α x‖ = 0
        rw [hz, norm_zero]
      simp only [hF, hM, norm_zero, le_refl, implies_true, true_and, tendsto_const_nhds]
  constructor
  · intro t
    unfold row allocate vacuumPlanarAllocatedCorrectionEnvelope
    simp only [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro owner _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hRow owner).1 t) (norm_nonneg _)
  · unfold row allocate
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    apply tendsto_finsetSum Finset.univ
    intro owner _
    exact ((hRow owner).2).const_mul _

/-- On a unary correction the allocated expression is the exact
canonical self root, for an empty, one-mark or two-mark word. -/
theorem vacuumPlanar_orderedFieldRoot_unary_eq_allocated
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : SourceWord) (d : JetKernelOneStepCanonicalSelfIndex)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    orderedFieldRoot g U e (.inr (.inl d)) n α x = ((1 : ℕ).factorial : ℂ)⁻¹ *
      allocate e U (fun W => sourceRGRawColorContraction g 1 d.datum W n α x) := by
  rw [correctionAllocate_one]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, orderedFieldRoot]

/-- The pointwise envelope on a complete corrected endpoint uses the
carry or the corresponding positively charged correction datum. -/
@[expose] noncomputable def vacuumPlanarCorrectionRootEnvelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (E : SourceWord → Raw) (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    OrderedFieldRoot → ℝ
  | .inl _ => ‖E e n α x‖
  | .inr (.inl d) => vacuumPlanarAllocatedCorrectionEnvelope g d.datum E e n α x
  | .inr (.inr ⟨_,d⟩) => vacuumPlanarAllocatedCorrectionEnvelope g d E e n α x

/-- Local uniform domination by the expanded envelope passes through
the correction recursion. The summability premise here is on the
positive carry, allocation, permutation and history masses. -/
theorem vacuumPlanar_orderedField_limit_of_expandedEnvelope
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (K : I → SourceWord → Raw) (V E : SourceWord → Raw)
    (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (hlim : ∀ u k a z, Tendsto (fun t => K t u k a z) l (𝓝 (V u k a z)))
    (hK : ∀ t u k a z, ‖K t u k a z‖ ≤ ‖E u k a z‖)
    (hV : ∀ u k a z, ‖V u k a z‖ ≤ ‖E u k a z‖)
    (hHistory : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin e.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => E (subword e owner j))) (a ∘ σ) (z ∘ σ) i‖))
    (hMass : Summable (vacuumPlanarCorrectionRootEnvelope g E e n α x)) :
    (∀ t, ‖orderedField g (K t) e n α x‖ ≤ ∑' i, vacuumPlanarCorrectionRootEnvelope g E e n α x i) ∧
    Tendsto (fun t => orderedField g (K t) e n α x) l (𝓝 (orderedField g V e n α x)) := by
  let B := vacuumPlanarCorrectionRootEnvelope g E e n α x
  have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :=
    vacuumPlanarAllocatedCorrection_limit_of_histories g d K V E e hlim hK hV n α x (hHistory r d)
  have hBound {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :
      ‖((r+1).factorial : ℂ)⁻¹ * allocate e V
        (fun W => sourceRGRawColorContraction g (r+1) d W n α x)‖ ≤
        vacuumPlanarAllocatedCorrectionEnvelope g d E e n α x :=
    (vacuumPlanarAllocatedCorrection_limit_of_histories (l := pure ()) g d (fun _ : Unit => V) V E e
      (fun _ _ _ _ => tendsto_const_nhds) (fun _ => hV) hV n α x (hHistory r d)).1 ()
  apply vacuumPlanar_orderedField_limit_of_rootEnvelope g K V e n α x B hMass
  · intro t i
    rcases i with u | (d | ⟨r,d⟩)
    · exact hK t e n α x
    · rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
      exact (hDatum d.datum).1 t
    · exact (hDatum d).1 t
  · intro i
    rcases i with u | (d | ⟨r,d⟩)
    · exact hV e n α x
    · rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
      exact hBound d.datum
    · exact hBound d
  · intro i
    rcases i with u | (d | ⟨r,d⟩)
    · exact hlim e n α x
    · simp only [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
      exact (hDatum d.datum).2
    · exact (hDatum d).2

end TiltedIsing.Impl.RG.Packet3

