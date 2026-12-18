-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedPhysical
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumSpatialMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative
import Mathlib.Tactic

/-! # The corrected marked word as a child of the bulk vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51

/-- Absolute raw kernel mass with the retained field factorial, each
source position relative to the first retained field, and the source
word in its given order. -/
@[expose] noncomputable def correctionRelativeSourceMass
    (U : SourceWord → Raw) {n m : ℕ} (pin : Fin n) (typ : Fin m → Fin 3)
    (κ s : ℝ) (z : CorrectionRetainedWord pin m) : ℝ :=
  correctionRetainedWordWeight κ s z *
    ‖U (List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j))) n
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖

/-- Transport the complete rooted mass of the input kernel to the
masked child of a bulk vacuum history. The same allocation determines
the source word and its relative positions. Restoring the complete field
factorial is the only factor in the result. -/
theorem bulkVacuumRawChild_relativeMass_le_of_orderedMass
    (U : SourceWord → Raw) (κ : ℝ) {s : ℝ} (hs : 0 < s) {r m : ℕ}
    (owner : Fin m → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1))
    (i : Fin (r+1)) (typ : Fin m → Fin 3)
    (M : ℕ → ℝ) :
    let n := (d.family.words i).length
    let pin : Fin n := ⟨0, by change 0 < (d.family.words i).length; rw [d.length i]; omega⟩
    (∀ l (types : Fin l → Fin 3), l = Fintype.card {j : Fin m // owner j = i} →
      Summable (correctionRelativeSourceMass U pin types κ s) ∧
      (∑' z, correctionRelativeSourceMass U pin types κ s z) ≤ M l) →
    let row := bulkVacuumRawChild U κ s owner d i typ
    Summable row ∧ (∑' z, row z) ≤ (n.factorial : ℝ) * M (Fintype.card {j : Fin m // owner j = i}) := by
  intro n pin h row
  let I := {j : Fin m // owner j = i}
  obtain ⟨l, labels, hList⟩ := sourceAllocatedDirections_exists_enumeration owner i
  let typ' (j : Fin l) := typ (labels j).val
  let Z := {z : Fin n → JetLeg × Pt // (z pin).2 = 0}
  let E : Z × (I → Pt) ≃ CorrectionRetainedWord pin l :=
    Equiv.prodCongr (Equiv.refl Z) (Equiv.arrowCongr labels.symm (Equiv.refl Pt))
  let major (z : CorrectionRetainedWord pin l) := correctionRelativeSourceMass U pin typ' κ s z
  have hMajor : Summable major ∧ (∑' z, major z) ≤ M l :=
    h l typ' (by simpa only [Fintype.card_fin] using Fintype.card_congr labels)
  have hEq (z : Z × (I → Pt)) :
      let edge (j : I) : CoefficientRgEdge := (selectedPatchFourierCoord (z.2 j), typ j.val)
      bulkVacuumAllocatedWord owner i edge =
        List.ofFn (fun j => (selectedPatchFourierCoord ((E z).2 j), typ' j)) := by
    intro edge
    let f (j : Fin m) : CoefficientRgEdge :=
      if hj : owner j = i then edge ⟨j,hj⟩ else ((0,0),0)
    have h₁ : bulkVacuumAllocatedWord owner i edge = sourceAllocatedDirections owner f i := by
      unfold bulkVacuumAllocatedWord sourceAllocatedDirections
      rw [show (List.ofFn fun k => (owner k, f k)) =
        (List.ofFn (id : Fin m → Fin m)).map (fun k => (owner k, f k)) from
          List.ofFn_comp' (id : Fin m → Fin m) (fun k => (owner k, f k)), List.filterMap_map]
      congr 1
      funext k
      by_cases hk : owner k = i <;> simp [f, hk]
    rw [h₁, hList f]
    congr 1
    funext j
    have hE : (E z).2 j = z.2 (labels j) := by
      change z.2 (labels.symm.symm j) = _
      rw [Equiv.symm_symm]
    simp [f, (labels j).property, edge, hE, typ']
  have hBound (z : Z × (I → Pt)) : row z ≤ (n.factorial : ℝ) * major (E z) := by
    let α := Prod.fst ∘ z.1.val
    let x := Prod.snd ∘ z.1.val
    let X := Set.range (rgIntegerDisplacement ∘ x) ∪
      Set.range (rgIntegerDisplacement ∘ z.2)
    let w := List.ofFn (fun j => (selectedPatchFourierCoord ((E z).2 j), typ' j))
    have hE : (E z).2 = z.2 ∘ labels := by
      funext j
      change z.2 (labels.symm.symm j) = _
      simp only [Equiv.symm_symm, Function.comp_apply]
    have hX : Set.range (rgIntegerDisplacement ∘ x) ∪
        Set.range (rgIntegerDisplacement ∘ (E z).2) = X := by
      rw [hE]
      exact congrArg (Set.range (rgIntegerDisplacement ∘ x) ∪ ·)
        (labels.surjective.range_comp (rgIntegerDisplacement ∘ z.2))
    let R := s ^ jetWordOrder α * Real.exp (κ * Real.sqrt (s * Metric.diam X))
    have hR : 0 ≤ R := by unfold R; positivity
    have hF : (n.factorial : ℝ) ≠ 0 := by positivity
    have hMajorValue : (n.factorial : ℝ) * major (E z) = R * ‖U w n α x‖ := by
      unfold major correctionRelativeSourceMass correctionRetainedWordWeight
      change (n.factorial : ℝ) * (s ^ jetWordOrder α *
        Real.exp (κ * Real.sqrt (s * Metric.diam
          (Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ (E z).2)))) /
          (n.factorial : ℝ) * ‖U w n α x‖) = _
      rw [hX]
      change (n.factorial : ℝ) * (R / (n.factorial : ℝ) * ‖U w n α x‖) = _
      rw [← mul_assoc, mul_div_cancel₀ _ hF]
    unfold row bulkVacuumRawChild
    dsimp only
    rw [hEq z, hMajorValue]
    change ‖(s : ℂ)^jetWordOrder α * (if d.mask i α then U w n α x else 0)‖ *
      Real.exp (κ * Real.sqrt (s * Metric.diam X)) ≤ _
    by_cases hm : d.mask i α
    · rw [ite_eq_left hm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      unfold R
      exact (mul_right_comm _ _ _).le
    · simp only [ite_eq_right hm, mul_zero, norm_zero, zero_mul]
      exact mul_nonneg hR (norm_nonneg _)
  have hS := (E.summable_iff.mpr hMajor.1).mul_left (n.factorial : ℝ)
  have hrow := hS.of_nonneg_of_le (fun z => by unfold row bulkVacuumRawChild; positivity) hBound
  refine ⟨hrow, (hrow.tsum_le_tsum hBound hS).trans ?_⟩
  rw [tsum_mul_left, E.tsum_eq, ← Fintype.card_congr labels, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left hMajor.2 (by positivity)

end TiltedIsing.Impl.RG.Packet3

