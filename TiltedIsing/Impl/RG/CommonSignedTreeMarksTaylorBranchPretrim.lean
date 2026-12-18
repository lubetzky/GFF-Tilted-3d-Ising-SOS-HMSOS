-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf

import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalBranchingEstimate
import Mathlib.Tactic

/-! # Joined pretrim bound for plain branching

The fixed Taylor trim needs the spatial weight at the incoming scale.
The canonical count uses the same color partition and assigned tree
weights as the outgoing joined bound.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators InnerProductSpace

private theorem plainBranching_joinedUnitData_sum_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ)
    {r : ℕ} (hr : 2 ≤ r + 1)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (K : Fin (r + 1) → JetKernel p) (hJoined : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤) :
    letI shellNormedGroup := P.normedGroup
    letI shellInnerSpace := P.innerSpace
    let data := fun (d : Fin (r + 1) → ℕ)
      (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (color : JetKernelOneStepColorFiber d e.val S) =>
        JetKernelOneStepColorDatum.joinedUnitData (jetKernelOneStepDatumOfFiber (by omega) d e.val S color) P hb hκ K hJoined
          (fun i => (((b ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ))
    Summable (fun d => ∑ e, ∑ S, ∑ color,
      (data d e S color).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b)) ∧
    (∑' d, ∑ e, ∑ S, ∑ color,
      (data d e S color).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b)) ≤
      (4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, (wickJoinedNormAt (K i) κ b s).toReal := by
  letI shellNormedGroup := P.normedGroup
  letI shellInnerSpace := P.innerSpace
  have hs := P.scale_pos
  have hlam := div_nonneg P.line_pos.le P.gram_pos.le
  let J (i : Fin (r + 1)) := wickJoinedReweight (K i) κ s
  have hK (i) : (J i).FiniteAt κ b s := by
    change (wickJoinedReweight (K i) κ s).normAt κ b s < ⊤
    rw [wickJoinedReweight_normAt (K i) κ b s hs.le]
    exact hJoined i
  dsimp only
  let M := fun (i : Fin (r + 1)) (n : ℕ) =>
    (ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (J i).degreeNorm κ s n).toReal
  have hM (i : Fin (r + 1)) (n : ℕ) : 0 ≤ M i n := ENNReal.toReal_nonneg
  have hMs (i) : Summable (M i) := ENNReal.summable_toReal (ne_of_lt (hK i))
  have hMt (i) : (∑' n, M i n) = ((J i).normAt κ b s).toReal :=
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (ne_of_lt (hK i)))).symm
  let c := fun (d : Fin (r + 1) → ℕ) i =>
    (((b ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ)
  let mass := fun (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (color : JetKernelOneStepColorFiber d e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) d e.val S color).inputMass J κ s (c d)
  have hpartition (d) (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, M i (d i) := by
    by_cases hEven : ∀ i, Even (d i + 2)
    · apply (jetKernelOneStepColorFiber_input_partition (by omega) d e.val S
        J κ b s hK hb hs (c d)).trans_eq
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [M, c]
      rw [jetKernelOneStep_input_engineering _ (hEven i) b s hb hs,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      push_cast
      rfl
    · haveI : IsEmpty (JetKernelOneStepColorFiber d e.val S) :=
        ⟨fun b => hEven b.property.2.2⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.prod_nonneg (fun i _ => hM i _)
  have hh := jetKernelOneStep_shifted_color_branching_norm hr
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ)
    (by positivity) (by positivity) hlam hreserve M hM hMs
    jetKernelOneStepRetainedBox (fun _ => Finset.Subset.refl _)
    (fun d e S => JetKernelOneStepColorFiber d e.val S) mass hpartition
    (fun d e S b => JetKernelOneStepColorDatum.joinedUnitData (jetKernelOneStepDatumOfFiber (by omega) d e.val S b) P hb hκ K hJoined (c d))
  simp only [hMt, J, c, wickJoinedReweight_normAt _ κ b s hs.le] at hh
  exact hh

/-- The normalized branching mass on the actual canonical color data,
with the incoming spatial weight and outgoing degree and jet weights. -/
theorem wickJoined_canonical_branching_pretrim_estimate_of_finite
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ)
    {r : ℕ} (hr : 2 ≤ r + 1) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤) :
    (∑' z : JetKernelOneStepColorDatum (r + 1),
      (wickJoinedReweight (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, wickJoinedNormAt (K i) κ b s := by
  letI shellNormedGroup := P.normedGroup
  letI shellInnerSpace := P.innerSpace
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg P.line_pos.le P.gram_pos.le
  let data := fun (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (color : JetKernelOneStepColorFiber d e.val S) =>
      JetKernelOneStepColorDatum.joinedUnitData (jetKernelOneStepDatumOfFiber (by omega) d e.val S color) P hb hκ K hK
        (fun i => (((b ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ))
  have hh := plainBranching_joinedUnitData_sum_le P hb hκ ζ hr hreserve K hK
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / b
  have hn d e S b : 0 ≤ (data d e S b).norm a τ :=
    (data d e S b).norm_nonneg a τ (by dsimp [a]; positivity) (by dsimp [τ]; positivity)
  have hpoint (z : JetKernelOneStepColorDatum (r + 1)) :
      (wickJoinedReweight (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
        ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ) := by
    have hz := JetKernelOneStepColorDatum.normalized_joinedPretrim_le z P hb hκ ζ hζ K hK
    have hc : (fun i => (((b ^ (z.family.words i).length *
        (Real.sqrt s) ^ (z.family.words i).length : ℝ)) : ℂ)) =
        (fun i => (((b ^ (z.degree i + 2) * (Real.sqrt s) ^ (z.degree i + 2) : ℝ)) : ℂ)) := by
      funext i
      rw [z.length]
    rw [hc] at hz
    exact hz
  have henum :
      (∑' z : JetKernelOneStepColorDatum (r + 1),
        ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
          ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ)) =
      ∑' d, ∑ e, ∑ S, ∑ b, ENNReal.ofReal ((data d e S b).norm a τ) := by
    rw [← (jetKernelOneStepCanonicalEquiv (by omega : 0 < r + 1)).symm.tsum_eq]
    change (∑' z : JetKernelOneStepCanonicalIndex (r + 1),
      ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ)) = _
    simp only [JetKernelOneStepCanonicalIndex, ENNReal.tsum_sigma']
    simp only [tsum_fintype]
  have hfinite (d) :
      (∑ e, ∑ S, ∑ b, ENNReal.ofReal ((data d e S b).norm a τ)) =
      ENNReal.ofReal (∑ e, ∑ S, ∑ b, (data d e S b).norm a τ) := by
    symm
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => hn d e S b)))]
    apply Finset.sum_congr rfl
    intro e _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hn d e S b))]
    apply Finset.sum_congr rfl
    intro S _
    exact ENNReal.ofReal_sum_of_nonneg (fun b _ => hn d e S b)
  calc
    _ ≤ ∑' z : JetKernelOneStepColorDatum (r + 1),
        ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
          ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ) := ENNReal.tsum_le_tsum hpoint
    _ = _ := henum
    _ = ENNReal.ofReal (∑' d, ∑ e, ∑ S, ∑ b, (data d e S b).norm a τ) := by
      simp_rw [hfinite]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun d => Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
          Finset.sum_nonneg (fun b _ => hn d e S b)))) hh.1).symm
    _ ≤ ENNReal.ofReal ((4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, (wickJoinedNormAt (K i) κ b s).toReal) := ENNReal.ofReal_le_ofReal hh.2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      apply Finset.prod_congr rfl
      intro i _
      exact ENNReal.ofReal_toReal (ne_of_lt (hK i))

end TiltedIsing.Impl.RG.Packet3
