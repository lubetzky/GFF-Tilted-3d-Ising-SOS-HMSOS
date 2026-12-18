-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRetainedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickOccurrenceSum

import Mathlib.Tactic

/-! # Occurrence sums of the directly retained component rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The positive retained mass of a labelled fibre is unchanged by
charging only its permitted child label slices. This equality is
pointwise before summing positions or applying an occurrence count. -/
theorem wickSineLabelledRetainedMass_eq_completeLabelMask
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (κ s t : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg) :
    wickSineLabelledRetainedMass κ s t d h g mask K L root pivot hpin α =
      wickSineLabelledRetainedMass κ s t d h g (wickCompleteLabelMask d mask α)
        K L root pivot hpin α := by
  unfold wickSineLabelledRetainedMass
  apply tsum_congr
  intro u
  dsimp only
  congr 2
  apply Finset.sum_congr rfl
  intro b _
  let z := ((wickSineSpatialSupportEquiv L root pivot).symm (u.val.1, b, u.val.2)).val.val
  have hz : (fun i => (z i).1) = α := by
    funext i
    dsimp only [z]
    rw [wickSineSpatialSupportEquiv_symm_sites L root pivot u.val.1 b u.val.2]
    exact congrFun u.property i
  rw [wickCompleteLabelMask_inputProduct_of_labels d mask α (fun i => (K i).rescaleJets s) z hz]

/-- At a fixed selected tree, sum the actual retained sine component
rows over every compatible deletion history. Each complete label word
is held fixed while its signed displacement fibres are evaluated.
The child slice budgets and the slope radii are each paid once per
child, and the sibling and unused-field factorials remain explicit. -/
theorem wickHistory_sineFibre_retainedOccurrenceMass_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s t κ c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hS : S.HasDisplacementBound R) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (hts : t ≤ s) {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (hTq : T.val.toList.length ≤ q)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (active : Fin (r + 1) → Bool)
    (α : Fin (q + q + (n + 1)) → JetLeg) (N : Fin (r + 1) → ℝ) :
  let F := compatibleContractionHistories T.val.toList d.blackVertex d.whiteVertex
  ∀ (L : (h : F) → (i : Fin (r + 1)) → Option (WickSineLeaf d i)),
  (∀ h i, (L h i).isSome = active i) →
  (∀ h i leaf, L h i = some leaf →
    K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
  (∀ h i leaf, L h i = some leaf →
    (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
      jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
  let C₁ (i : Fin q) := Fin.castAdd (n + 1) (Fin.castAdd q i)
  let C₂ (j : Fin q) := Fin.castAdd (n + 1) (Fin.natAdd q j)
  let a (h : F) i := wickSineAxis (L h) (C₁ i)
  let b (h : F) j := wickSineAxis (L h) (C₂ j)
  let f (h : F) i := (a h i).elim 1 (fun _ => R) * s ^ (α (C₁ i)).2.order
  let f' (h : F) j := (b h j).elim 1 (fun _ => R) * s ^ (α (C₂ j)).2.order
  (∀ h i j,
    let G (x : Pt) := ‖sineWickCovariance g.value (a h i) (b h j)
        (α (C₁ i), x) (α (C₂ j), 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    Summable G ∧ (∑' x, G x) ≤ (c₁ / s) * f h i * f' h j) →
  let mask' := wickCompleteLabelMask d mask α
  let P h := wickSinePivot (L h) pivot
  let B h i := wickSineCenteredInput s mask' K (L h i) (pivot i)
  let A h i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P h i)).2 = 0}) :=
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun u => (y.val u).2))) * ‖B h i y‖
  (∀ h i, Summable (A h i)) → (∀ h i, ∑' y, A h i y ≤ N i) →
  (∑ h : F, ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d‖ /
      (((n + 1).factorial : ℝ) * ((r + 1).factorial : ℝ))) *
    wickSineLabelledRetainedMass κ s t d ⟨T, h⟩ g mask K (L h) root pivot hpin α) ≤
    ENNReal.ofReal (((Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
      ((r + 1).factorial : ℝ) /
      (((q + q + (n + 1)) - (T.val.toList.length + T.val.toList.length)).factorial : ℝ)) *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          (∏ i, if active i then R else 1) * ∏ i, N i)) := by
  intro F L hactive hK hα C₁ C₂ a b f f' hline mask' P B A hAs hN
  let M (h : F) := wickSineLabelledRetainedMass κ s t d ⟨T, h⟩ g mask' K (L h) root pivot hpin α
  let W (h : ContractionHistory q T.val.toList.length) : ENNReal :=
    if he : h ∈ F then M ⟨h, he⟩ else 0
  let w := ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d‖ /
    (((n + 1).factorial : ℝ) * ((r + 1).factorial : ℝ)))
  have hmask (h : F) :
      wickSineLabelledRetainedMass κ s t d ⟨T, h⟩ g mask K (L h) root pivot hpin α = M h :=
    wickSineLabelledRetainedMass_eq_completeLabelMask κ s t d ⟨T, h⟩ g mask K (L h)
      root pivot hpin α
  simp_rw [hmask]
  change (∑ h : F, w * M h) ≤ _
  have hW (h : F) : W h.val = M h := dite_eq_left h.property
  simp_rw [← hW]
  rw [Finset.sum_coe_sort F (fun h => w * W h)]
  apply wickHistory_normalized_ennreal_sum_le_of_completeLabelBound d F hTq
  intro h hmem
  let h' : F := ⟨h, hmem⟩
  rw [hW h']
  have hr (i : Fin (r + 1)) : (L h' i).elim 1 (fun _ => R) = if active i then R else 1 := by
    rw [← hactive h' i]
    cases L h' i <;> rfl
  have hmass := wickHistory_sineFibre_retainedMass_le_of_rows S hS hκ hR ht hts
    d ⟨T, h'⟩ mask' K (L h') root pivot hpin
    α N (hK h') (hα h') (hline h') (hAs h') (hN h')
  simpa only [hr] using hmass

end TiltedIsing.Impl.RG.Packet3
