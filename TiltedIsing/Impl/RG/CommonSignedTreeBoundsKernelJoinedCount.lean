-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf

import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalBranchingEstimate
import Mathlib.Tactic

/-! # Summing the canonical colors and selected occurrences in the joined weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators InnerProductSpace

private theorem wickJoined_canonical_branching_norm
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

/-- The joined branching mass summed over every actual canonical datum. -/
theorem wickJoined_canonical_branching_estimate_of_finite
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ)
    {r : ℕ} (hr : 2 ≤ r + 1) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤) :
    (∑' z : JetKernelOneStepColorDatum (r + 1),
      wickJoinedNormAt (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ b (s / 2)) ≤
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
  have hh := wickJoined_canonical_branching_norm P hb hκ ζ hr hreserve K hK
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / b
  have hn d e S b : 0 ≤ (data d e S b).norm a τ :=
    (data d e S b).norm_nonneg a τ (by dsimp [a]; positivity) (by dsimp [τ]; positivity)
  have hpoint (z : JetKernelOneStepColorDatum (r + 1)) :
      wickJoinedNormAt (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ b (s / 2) ≤
      ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
        ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ) := by
    have hz := JetKernelOneStepColorDatum.normalized_joinedNormAt_le z P hb hκ ζ hζ K hK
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

private theorem wickJoined_canonical_self_norm
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ)
    (hζ : ‖ζ - 1‖ ≤ (1 / 96 : ℝ))
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (V : JetKernel p) (hJoined : wickJoinedNormAt V κ b s < ⊤) :
    letI shellNormedGroup := P.normedGroup
    letI shellInnerSpace := P.innerSpace
    let data := fun (f : ℕ) (c : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val))
      (color : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S) =>
        JetKernelOneStepColorDatum.joinedUnitData (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c.val) S color) P hb hκ (fun _ => V) (fun _ => hJoined)
          (fun _ => (((b ^ (f + 2) * (Real.sqrt s) ^ (f + 2) : ℝ)) : ℂ))
    Summable (fun f => ∑ c, ∑ S, ∑ color,
      (data f c S color).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b)) ∧
    (∑' f, ∑ c, ∑ S, ∑ color,
      (data f c S color).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b)) ≤
      4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * (wickJoinedNormAt V κ b s).toReal := by
  letI shellNormedGroup := P.normedGroup
  letI shellInnerSpace := P.innerSpace
  have hs := P.scale_pos
  have hlam := div_nonneg P.line_pos.le P.gram_pos.le
  let J := wickJoinedReweight V κ s
  have hV : J.FiniteAt κ b s := by
    change (wickJoinedReweight V κ s).normAt κ b s < ⊤
    rwa [wickJoinedReweight_normAt V κ b s hs.le]
  dsimp only
  let M := fun n : ℕ =>
    (ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) * J.degreeNorm κ s n).toReal
  have hM (n) : 0 ≤ M n := ENNReal.toReal_nonneg
  have hMs : Summable M := ENNReal.summable_toReal (ne_of_lt hV)
  have hMt : (∑' n, M n) = (J.normAt κ b s).toReal :=
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (ne_of_lt hV))).symm
  let c := fun f (_ : Fin 1) => (((b ^ (f + 2) * (Real.sqrt s) ^ (f + 2) : ℝ)) : ℂ)
  let mass := fun (f : ℕ) (c' : {c // c ∈ Finset.range (f + 1)})
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val))
    (color : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c'.val) S) =>
      (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c'.val) S color).inputMass
        (fun _ => J) κ s (c f)
  have hpartition (f) (c' : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c'.val)) :
      (∑ b, mass f c' S b 0) ≤ M f := by
    by_cases hf : Even (f + 2)
    · have hp := jetKernelOneStepColorFiber_input_partition (by omega : 0 < 1)
        (fun _ => f) (fun _ => f - c'.val) S (fun _ => J) κ b s
        (fun _ => hV) hb hs (c f)
      simp only [Fin.prod_univ_one] at hp
      apply hp.trans_eq
      dsimp only [M, c]
      rw [jetKernelOneStep_input_engineering _ hf b s hb hs,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      push_cast <;> rfl
    · haveI : IsEmpty (JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => f - c'.val) S) :=
        ⟨fun b => hf (b.property.2.2 0)⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact hM f
  have hh := jetKernelOneStep_color_self_family_norm
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ)
    (by positivity) (by positivity) hlam
    (jetKernelOneStep_history_self_reserve_of_branching ζ (1 / 96) _ le_rfl hζ hreserve)
    M hM hMs (fun f => Finset.range (f + 1)) (fun _ => Finset.Subset.refl _)
    (fun f c' S => JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c'.val) S)
    mass (fun f c' S b => by dsimp [mass, JetKernelOneStepColorDatum.inputMass]; positivity)
    hpartition
    (fun f c' S b => JetKernelOneStepColorDatum.joinedUnitData (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c'.val) S b) P hb hκ (fun _ => V) (fun _ => hJoined) (c f))
  simp only [hMt, J, c, wickJoinedReweight_normAt V κ b s hs.le] at hh
  exact hh

/-- The joined unary mass summed over the actual self-contraction indices. -/
theorem wickJoined_canonical_self_pretrim_estimate_of_finite
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ)
    (hζ : ‖ζ - 1‖ ≤ (1 / 96 : ℝ))
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (V : JetKernel p) (hV : wickJoinedNormAt V κ b s < ⊤) :
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
      (wickJoinedReweight ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ)
        κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) *
        wickJoinedNormAt V κ b s := by
  letI shellNormedGroup := P.normedGroup
  letI shellInnerSpace := P.innerSpace
  let data := fun (f : ℕ) (c : {c // c ∈ Finset.range (f + 1)})
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val))
    (color : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S) =>
      JetKernelOneStepColorDatum.joinedUnitData (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c.val) S color) P hb hκ (fun _ => V) (fun _ => hV)
        (fun _ => (((b ^ (f + 2) * (Real.sqrt s) ^ (f + 2) : ℝ)) : ℂ))
  have hh := wickJoined_canonical_self_norm P hb hκ ζ hζ hreserve V hV
  have hne : ζ ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / b
  have hn f c S b : 0 ≤ (data f c S b).norm a τ :=
    (data f c S b).norm_nonneg a τ (by dsimp [a]; positivity) (by dsimp [τ]; positivity)
  have hpoint (z : JetKernelOneStepCanonicalSelfIndex) :
      (wickJoinedReweight ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ)
        κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ) := by
    have hz := JetKernelOneStepColorDatum.normalized_joinedPretrim_le z.datum P hb hκ ζ hne
      (fun _ => V) (fun _ => hV)
    have hc : (fun i => (((b ^ (z.datum.family.words i).length *
        (Real.sqrt s) ^ (z.datum.family.words i).length : ℝ)) : ℂ)) =
        (fun _ : Fin 1 => (((b ^ (z.1 + 2) * (Real.sqrt s) ^ (z.1 + 2) : ℝ)) : ℂ)) := by
      funext i
      rw [z.datum.length]
      rfl
    rw [hc] at hz
    dsimp only at hz
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, JetKernel.oneStep_smul_one] at hz
    exact hz
  have henum :
      (∑' z : JetKernelOneStepCanonicalSelfIndex,
        ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ)) =
      ∑' f, ∑ c, ∑ S, ∑ b, ENNReal.ofReal ((data f c S b).norm a τ) := by
    simp only [JetKernelOneStepCanonicalSelfIndex, ENNReal.tsum_sigma']
    simp only [tsum_fintype]
  have hfinite (f) :
      (∑ c, ∑ S, ∑ b, ENNReal.ofReal ((data f c S b).norm a τ)) =
      ENNReal.ofReal (∑ c, ∑ S, ∑ b, (data f c S b).norm a τ) := by
    symm
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => hn f c S b)))]
    apply Finset.sum_congr rfl
    intro c _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hn f c S b))]
    apply Finset.sum_congr rfl
    intro S _
    exact ENNReal.ofReal_sum_of_nonneg (fun b _ => hn f c S b)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  calc
    _ ≤ ∑' z : JetKernelOneStepCanonicalSelfIndex,
        ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ) := ENNReal.tsum_le_tsum hpoint
    _ = _ := henum
    _ = ENNReal.ofReal (∑' f, ∑ c, ∑ S, ∑ b, (data f c S b).norm a τ) := by
      simp_rw [hfinite]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun f => Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun S _ =>
          Finset.sum_nonneg (fun b _ => hn f c S b)))) hh.1).symm
    _ ≤ ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 *
        (wickJoinedNormAt V κ b s).toReal) := ENNReal.ofReal_le_ofReal hh.2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (ne_of_lt hV)]

/-- The joined unary outgoing mass follows by decreasing the spatial
scale in the pre-trim estimate. -/
theorem wickJoined_canonical_self_estimate_of_finite
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ)
    (hζ : ‖ζ - 1‖ ≤ (1 / 96 : ℝ))
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (V : JetKernel p) (hV : wickJoinedNormAt V κ b s < ⊤) :
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
      wickJoinedNormAt ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ) κ b (s / 2)) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) *
        wickJoinedNormAt V κ b s := by
  refine (ENNReal.tsum_le_tsum (fun _ => wickJoinedNormAt_half_le_reweight_pretrim _ κ b s
    hκ P.scale_pos)).trans ?_
  exact wickJoined_canonical_self_pretrim_estimate_of_finite P hb hκ ζ hζ hreserve V hV

end TiltedIsing.Impl.RG.Packet3
