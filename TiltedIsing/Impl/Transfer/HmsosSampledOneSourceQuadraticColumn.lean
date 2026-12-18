-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalDegreeMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearJetCorrection
import Mathlib.Tactic

/-! # Centered subtraction of a zero-jet source column -/

public section

namespace TiltedIsing.Impl.RG

private theorem jetWordOrder_pos_of_ne_zeroJet {n : ℕ} (α : Fin n → JetLeg)
    (h : (fun i => (α i).2) ≠ (fun _ => JetMultiIndex.zero)) :
    jetWordOrder α ≠ 0 := by
  intro hzero
  apply h
  funext i
  have horder : (α i).2.order ≤ jetWordOrder α :=
    Finset.single_le_sum (f := fun i => (α i).2.order)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hzero] at horder
  exact (JetMultiIndex.order_eq_zero_iff (α i).2).mp (Nat.le_zero.mp horder)

/-- A zero-jet quadratic chart column has no coefficient at a
positive-order word, including after a cast to the marked word's
complete degree (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawWeightedCoordinateKernel_eq_zero_of_wordOrder
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) {n : ℕ}
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : jetWordOrder α ≠ jetWordOrder i.2.1) :
    sourceRGRawWeightedCoordinateKernel κ ρ s i n α x = 0 := by
  classical
  by_cases he : n = 2 * i.1 + 2
  · subst n
    unfold sourceRGRawWeightedCoordinateKernel sourceRGRawSector
    rw [dite_eq_left rfl]
    apply ite_eq_right
    rintro ⟨rfl, _⟩
    exact h rfl
  · unfold sourceRGRawWeightedCoordinateKernel sourceRGRawSector
    exact dite_eq_right he

/-- The positive-jet contact correction is identically zero for a
zero-jet unit column. Its physical subtraction therefore has exactly
the centered mixed-color representative. The centered estimate can
use the original `2 / b ^ 2` displacement factor without a bound on
`b` to absorb a separate jet correction
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawPhysicalBilinearWord_eq_mixed_of_zeroJetColumn
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) (hi : jetWordOrder i.2.1 = 0)
    (V : SourceRGRawKernel) :
    let U := Function.update (fun _ => V) root (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    sourceRGRawPhysicalBilinearWord d root order U =
      sourceRGRawMixedBilinearWord d root order U := by
  intro U
  funext α x
  rw [sourceRGRawPhysicalBilinearWord_eq]
  suffices h : sourceRGRawBilinearJetCorrection d root order U α x = 0 by rw [h, add_zero]
  unfold sourceRGRawBilinearJetCorrection
  split
  · rename_i h
    have hα : jetWordOrder α ≠ 0 := jetWordOrder_pos_of_ne_zeroJet α h.2.1
    have hz z : sourceRGRawMaskedInput d.family d.mask U root α z = 0 := by
      have hα' : jetWordOrder α ≠ jetWordOrder i.2.1 := hi.symm ▸ hα
      simp only [sourceRGRawMaskedInput, h.1.2, ite_true, U, Function.update_self,
        sourceRGRawWeightedCoordinateKernel_eq_zero_of_wordOrder κ ρ s i α z hα']
    simp only [hz, tsum_zero]
  · rfl

end TiltedIsing.Impl.RG
