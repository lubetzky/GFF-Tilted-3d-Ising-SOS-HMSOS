-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSourceJet
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
import Mathlib.Tactic

/-! # Spatial weight of the centered source in the retained chart -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem steinerTupleWeight_decEq {I : Type*} [Fintype I]
    (κ : ℝ) (y : I → ℝ × ℝ) (d₁ d₂ : DecidableEq (ℝ × ℝ)) :
    @referenceUV_steinerTupleWeight I _ _ _ d₁ κ y =
      @referenceUV_steinerTupleWeight I _ _ _ d₂ κ y :=
  congrArg (fun d => @referenceUV_steinerTupleWeight I _ _ _ d κ y)
    (Subsingleton.elim d₁ d₂)

private theorem reanchored_weight_le {J : Type*} [Fintype J]
    {κ s : ℝ} (hκ : 0 ≤ κ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (pin mov : Fin 2) (f : J → ℝ × ℝ)
    (hf : ∀ k, f k = 0 ∨ f k = (![x.1, x.2] : Fin 2 → ℝ × ℝ) mov -
      (![x.1, x.2] : Fin 2 → ℝ × ℝ) pin) :
    referencePlanar_steinerWeight κ (fun k => s • f k) ≤ continuumSourceJetWeight κ s x := by
  let u : Fin 2 → ℝ × ℝ := ![x.1, x.2]
  let U (k : Fin 2 ⊕ Fin 1) :=
    s • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => 0) k
  have hu (i : Fin 2) : U (.inl i) = s • u i := by
    fin_cases i <;> rfl
  let d : DecidableEq (ℝ × ℝ) := inferInstance
  let d' : DecidableEq (ℝ × ℝ) := Classical.decEq _
  letI : DecidableEq (ℝ × ℝ) := d'
  let E := Finset.univ.image (fun k => s • u pin + s • f k)
  let F := Finset.univ.image U
  have hsub : E ⊆ F := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    rcases hf k with h | h
    · exact Finset.mem_image.mpr ⟨.inl pin, Finset.mem_univ _, by simp [hu, h]⟩
    · refine Finset.mem_image.mpr ⟨.inl mov, Finset.mem_univ _, ?_⟩
      rw [hu, h, smul_sub, ← add_sub_assoc, add_comm (s • u pin), add_sub_cancel_right]
  have hmono := referenceUV_steinerWeight_mono κ hκ (Finset.univ_nonempty.image U) hsub
  have htranslate := referencePlanar_steinerTupleWeight_translate κ (s • u pin) (fun k => s • f k)
  change referenceUV_steinerWeight κ E =
    @referenceUV_steinerTupleWeight J _ _ _ d' κ (fun k => s • f k) at htranslate
  change referenceUV_steinerWeight κ E ≤ referenceUV_steinerWeight κ F at hmono
  rw [htranslate] at hmono
  have hflip := steinerTupleWeight_decEq κ (fun k => s • f k) d d'
  have hflip' := steinerTupleWeight_decEq κ U d' d
  change ENNReal.ofReal (@referenceUV_steinerTupleWeight J _ _ _ d κ (fun k => s • f k)) ≤
    ENNReal.ofReal (@referenceUV_steinerTupleWeight (Fin 2 ⊕ Fin 1) _ _ _ d κ U)
  rw [hflip, ← hflip']
  exact ENNReal.ofReal_le_ofReal hmono

/-- After pinning one of the two source legs, the other leg moves by
their relative displacement. The Steiner mass of the interpolated
source block fits the original atom's weight throughout the segment
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem continuumSource_reanchoredSegment_weight_le
    {J : Type*} [Fintype J] [Nonempty J] {κ s t a : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (pin mov : Fin 2)
    (f : J → ℝ × ℝ) :
    let u : Fin 2 → ℝ × ℝ := ![x.1, x.2]
    (∀ k, f k = 0 ∨ f k = u mov - u pin) →
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • (a • f k))) ≤
      continuumSourceJetWeight κ s x := by
  intro u hf
  let scale := t * a / s
  have hscale₀ : 0 ≤ scale := by dsimp [scale]; positivity [ha.1]
  have hscale₁ : scale ≤ 1 := by
    apply (div_le_one₀ hs).mpr
    exact (mul_le_of_le_one_right ht ha.2).trans hts
  have hscale (k : J) : t • (a • f k) = scale • (s • f k) := by
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ hs.ne']
  simp_rw [hscale]
  exact (referencePlanar_p115_steinerWeight_smul_le scale κ hscale₀ hscale₁ hκ
    (fun k => s • f k)).trans (reanchored_weight_le hκ x pin mov f hf)

/-- The reanchored displacement consumes at most the centered atom's
first moment. -/
theorem continuumSource_reanchored_displacement_le
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (pin mov : Fin 2) :
    let u : Fin 2 → ℝ × ℝ := ![x.1, x.2]
    ‖u mov - u pin‖ ≤ ‖x.1‖ + ‖x.2‖ := by
  intro u
  fin_cases mov <;> fin_cases pin
  · simpa only [sub_self, norm_zero] using add_nonneg (norm_nonneg x.1) (norm_nonneg x.2)
  · exact norm_sub_le x.1 x.2
  · exact (norm_sub_le x.2 x.1).trans_eq (add_comm _ _)
  · simpa only [sub_self, norm_zero] using add_nonneg (norm_nonneg x.1) (norm_nonneg x.2)

end TiltedIsing.Impl.Reference.Packet7R1
