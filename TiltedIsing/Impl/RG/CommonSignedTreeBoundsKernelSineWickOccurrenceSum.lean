-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelMass

import Mathlib.Tactic

/-! # Summing actual sampled component rows with their occurrence weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- At a fixed selected tree, sum the actual sampled sine component
rows over every compatible deletion history. Each complete label word
is held fixed while its signed displacement fibres are evaluated.
The child slice budgets and the slope radii are each paid once per
child, and the sibling and unused-field factorials remain explicit. -/
theorem wickHistory_sineFibre_sampledOccurrenceMass_le_of_rows [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s c₁ cΓ R : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ),
        S.HasDisplacementBound R → 0 ≤ R → infraredScale D k ≤ s / 2 →
        ∀ {r q n : ℕ}, n + 1 ≤ 4 →
        ∀ (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
          (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
          (_hTq : T.val.toList.length ≤ q)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
          (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
          (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
          (K : Fin (r + 1) → JetKernel p) (active : Fin (r + 1) → Bool)
          (α : Fin (q + q + (n + 1)) → JetLeg) (N : Fin (r + 1) → ℝ)
          (j : Fin (n + 1)) (β : JetMultiIndex),
        let F := compatibleContractionHistories T.val.toList d.blackVertex d.whiteVertex
        ∀ (L : (h : F) → (i : Fin (r + 1)) → Option (WickSineLeaf d i)),
        (∀ h i, (L h i).isSome = active i) →
        (∀ h i leaf, L h i = some leaf →
          K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
        (∀ h i leaf, L h i = some leaf →
          (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
        let t := infraredScale D k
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
          wickSineLabelledSampleMass D k κ s d ⟨T, h⟩ g mask K (L h) root pivot hpin α j β) ≤
          ENNReal.ofReal (((Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
            ((r + 1).factorial : ℝ) /
            (((q + q + (n + 1)) - (T.val.toList.length + T.val.toList.length)).factorial : ℝ)) *
            (C * (t / s) ^ β.order *
              ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
                (∏ i, if active i then R else 1) * ∏ i, N i))) := by
  obtain ⟨c, hc, hh⟩ := wickHistory_sineFibre_sampledMass_le_of_rows
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hh⟩ := hh κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro D k hd p g s c₁ cΓ R S hS hR hgap r q n hn d T hTq root pivot hpin
    mask K active α N j β F L hactive hK hα t C₁ C₂ a b f f' hline mask' P B A hAs hN
  let M (h : F) := wickSineLabelledSampleMass D k κ s d ⟨T, h⟩ g mask' K (L h) root pivot hpin α j β
  let W (h : ContractionHistory q T.val.toList.length) : ENNReal :=
    if he : h ∈ F then M ⟨h, he⟩ else 0
  let w := ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d‖ /
    (((n + 1).factorial : ℝ) * ((r + 1).factorial : ℝ)))
  have hmask (h : F) :
      wickSineLabelledSampleMass D k κ s d ⟨T, h⟩ g mask K (L h) root pivot hpin α j β = M h :=
    wickSineLabelledSampleMass_eq_completeLabelMask D k κ s d ⟨T, h⟩ g mask K (L h)
      root pivot hpin α j β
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
  have hmass := hh D k hd S hS hR hgap hn d ⟨T, h'⟩ mask' K (L h') root pivot hpin
    α N j β (hK h') (hα h') (hline h') (hAs h') (hN h')
  simpa only [hr] using hmass

end TiltedIsing.Impl.RG.Packet3
