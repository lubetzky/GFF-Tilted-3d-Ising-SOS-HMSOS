-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineCoefficientTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPinnedConvergence

import Mathlib.Tactic

/-! # Transport of occurrence mass through the fixed sine trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem sum_weighted_tsum {I O : Type*} [Fintype O]
    (W : I → ENNReal) (F : O → I → ENNReal) (e : ENNReal) :
    (∑ o, e * ∑' u, W u * F o u) = ∑' u, W u * ∑ o, e * F o u := by
  calc
    _ = ∑' o : O, ∑' u : I, e * (W u * F o u) := by
      rw [tsum_fintype (fun o : O => ∑' u : I, e * (W u * F o u))]
      simp only [ENNReal.tsum_mul_left]
    _ = ∑' u : I, ∑' o : O, e * (W u * F o u) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro u
      rw [tsum_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- Summing the norms of the actually marked coefficients through
the fixed trim is bounded by the mass of the grouped fibres at the
same marks. Raw finite child norms justify the signed reindexing. -/
theorem wickSineMarkedCoefficient_trimTransport_of_finiteAt [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (D : InfraredShellData) (k : ℕ) (κ : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    {g dg : JetKernelOneStepPairingData p} {κ₁ κ₂ θ b s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ₁ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ₂ s c₁' cΓ')
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hθ : 0 ≤ θ) (hb : 0 < b) (hfin : ∀ i, (K i).FiniteAt θ b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (hα : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero)
    (e : ENNReal) :
    let t := infraredScale D k
    let P := wickSinePivot L pivot
    let Ppin := wickSinePivot_get_of_retained d L pivot root 0 hpin
    let I := WickSineLabelledFibre d L root pivot α
    let embed := (WickSineLabelledFibre.centered : I ↪ WickCenteredCoordinates d root P)
    let pos (u : I) := wickCenteredExternal d root P Ppin (embed u)
    let F (u : I) o := wickSineJetMarkedFibre s d h g dg mask K L root pivot u.val.1 u.val.2 o
    let C o := wickSineMarkedCompleteCoefficient d h g dg s o mask K α
    let M (u : I) := ∑ o, e * ‖F u o‖ₑ
    (∑ o, e * wickSineCompleteRetainedMass κ t (C o)) ≤
      (∑' u : I, ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites t (pos u).val))) * M u) ∧
    ∀ (j : Fin (n + 1)) (β : JetMultiIndex),
      (∑ o, e * wickSineCompleteSampleMass D k κ (C o) j β) ≤
        ∑' u : I, ∑' y : Pt,
          let x := pos u
          ENNReal.ofReal (t ^ β.order * Real.exp (κ *
            wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
            ‖jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
              jetTaylorSampling D k β.order (x.val j) y‖ₑ * M u := by
  intro t P Ppin I embed pos F C M
  have hf o := wickSineMarkedCompleteCoefficient_trimMass_le_of_summable D k κ s d h g dg o
    mask K L root pivot hpin α hK hα
    (wickSineMarkedCompleteRow_summable_of_finiteAt d h S T o mask K hθ hb hfin hdeg root P)
  constructor
  · let W (u : I) := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites t (pos u).val)))
    calc
      _ ≤ ∑ o, e * ∑' u : I, W u * ‖F u o‖ₑ :=
        Finset.sum_le_sum (fun o _ => mul_le_mul_right (hf o).1 e)
      _ = _ := sum_weighted_tsum W (fun o u => ‖F u o‖ₑ) e
  · intro j β
    let W (u : I) (y : Pt) := ENNReal.ofReal (t ^ β.order * Real.exp (κ *
      wickSpatialLength (wickSpatialSites t (jetTaylorOutput (pos u) j y)))) *
        ‖jetTaylorMonomial ((pos u).val j) β * (β.order.factorial : ℂ) *
          jetTaylorSampling D k β.order ((pos u).val j) y‖ₑ
    calc
      _ ≤ ∑ o, e * ∑' u : I, (∑' y : Pt, W u y) * ‖F u o‖ₑ := by
        apply Finset.sum_le_sum
        intro o _
        apply mul_le_mul_right
        refine ((hf o).2 j β).trans_eq ?_
        apply tsum_congr
        intro u
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro y
        let A := ENNReal.ofReal (t ^ β.order * Real.exp (κ *
          wickSpatialLength (wickSpatialSites t (jetTaylorOutput (pos u) j y))))
        let B := jetTaylorMonomial ((pos u).val j) β * (β.order.factorial : ℂ) *
          jetTaylorSampling D k β.order ((pos u).val j) y
        change A * ‖F u o * B‖ₑ = (A * ‖B‖ₑ) * ‖F u o‖ₑ
        rw [enorm_mul, mul_comm ‖F u o‖ₑ, mul_assoc]
      _ = ∑' u : I, (∑' y : Pt, W u y) * M u :=
        sum_weighted_tsum (fun u => ∑' y : Pt, W u y) (fun o u => ‖F u o‖ₑ) e
      _ = _ := tsum_congr fun _ => ENNReal.tsum_mul_right.symm

end TiltedIsing.Impl.RG.Packet3
