-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineFibreTrim

import Mathlib.Tactic

/-! # Primitive fixed-trim bounds on the actual marked sine fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The actual distinguished marks at a fixed complete label and
compatible history obey the retained and sampled mass bounds. The
row uses the original rescaled covariance and the original child mask.
The estimate holds after the signed sum over displaced sites at each
mark, with one radius for each slope occurrence and a separate
amplitude for each unchanged child. -/
theorem wickSineJetMarkedFibre_trimBranches_le_of_rows [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
        ∀ {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {s c₁ cΓ R η : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
        S.HasDisplacementBound R → T.HasDisplacementBound R → 0 < R → 0 < η →
        infraredScale D k ≤ s / 2 →
        ∀ {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
          (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
          (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
          (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
          (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
          (α : Fin (q + q + (n + 1)) → JetLeg) (N : ℕ), q ≤ N →
        ∀ (B : Fin (r + 1) → ℝ),
        (∀ i leaf, L i = some leaf →
          K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
        (∀ i leaf, L i = some leaf →
          (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
        let t := infraredScale D k
        let P := wickSinePivot L pivot
        let Ppin := wickSinePivot_get_of_retained d L pivot root 0 hpin
        let l := α ∘ Fin.castAdd (n + 1) ∘ Fin.castAdd q
        let m := α ∘ Fin.castAdd (n + 1) ∘ Fin.natAdd q
        let a i := wickSineAxis L (Fin.castAdd (n + 1) (Fin.castAdd q i))
        let b j := wickSineAxis L (Fin.castAdd (n + 1) (Fin.natAdd q j))
        let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
        let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) i j (x : Pt) :=
          ‖sineWickCovariance G (a i) (b j) (l i, x) (m j, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        (∀ i j, Summable (F g.value i j) ∧ (∑' x, F g.value i j x) ≤ (c₁ / s) * f i * f' j) →
        (∀ i j, Summable (F dg.value i j) ∧ (∑' x, F dg.value i j x) ≤ ((η * c₁) / s) * f i * f' j) →
        let K' i := wickSineCenteredInput s (wickCompleteLabelMask d mask α) K (L i) (pivot i)
        let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) * ‖K' i y‖
        (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ B i) →
        let I := WickSineLabelledFibre d L root pivot α
        let e := (WickSineLabelledFibre.centered : I ↪ WickCenteredCoordinates d root P)
        let M (u : I) := ∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ N) *
          ‖wickSineJetMarkedFibre s d h g dg mask K L root pivot u.val.1 u.val.2 o‖ₑ
        let bound := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
          (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, B i
        (∑' u : I, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (wickSpatialSites t (wickCenteredExternal d root P Ppin (e u)).val))) * M u) ≤
            ENNReal.ofReal bound ∧
        (∀ (_hdegree : n + 1 ≤ 4) (j : Fin (n + 1)) (β : JetMultiIndex),
          (∑' u : I, ∑' y : Pt,
            let x := wickCenteredExternal d root P Ppin (e u)
            ENNReal.ofReal (t ^ β.order * Real.exp (κ *
              wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
              ‖jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
                jetTaylorSampling D k β.order (x.val j) y‖ₑ * M u) ≤
            ENNReal.ofReal (C * (t / s) ^ β.order * bound)) := by
  obtain ⟨cap, hcap, trim⟩ := wickSineLabelledCenteredMarkMass_trimBranches_le_of_rows
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, trim⟩ := trim κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D k hvalid p g dg s c₁ cΓ R η S T hS hT hR hη hgap r q n d h root pivot hpin
    mask K L α N hN B hK htags t P Ppin l m a b f f' F hg hdg K' A hAs hB I e M bound
  obtain ⟨hr, hs⟩ := trim D k hvalid S T hS hT hR hη hgap d h root pivot hpin mask K L α
    N hN B hg hdg hAs hB
  have hW := wickSineJetMarkedFibre_weighted_le_centered S.scale_pos d h g dg mask K L
    root pivot α N hK htags
  constructor
  · exact (hW (fun u => ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites t (wickCenteredExternal d root P Ppin u).val))))).trans hr
  · intro hdegree j β
    let W (u : WickCenteredCoordinates d root P) :=
      ∑' y : Pt,
        let x := wickCenteredExternal d root P Ppin u
        ENNReal.ofReal (t ^ β.order * Real.exp (κ *
          wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
          ‖jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
            jetTaylorSampling D k β.order (x.val j) y‖ₑ
    calc
      _ = ∑' u : I, W (e u) * M u := tsum_congr fun u => ENNReal.tsum_mul_right
      _ ≤ ∑' u, W u * wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N u := hW W
      _ ≤ _ := by
        dsimp only [W]
        simpa only [ENNReal.tsum_mul_right] using hs hdegree j β

end TiltedIsing.Impl.RG.Packet3
