-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningRetained
import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # Contracted single-input bounds in the fixed-tuple field norm -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The self-contracted Taylor rows are linear in the fixed-tuple
input. The canonical self index forces at least one contracted pair.
The normalizing inverse length gives half of the ordinary
scale-change coefficient (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickDatumMass_self_le_of_fixedRows
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hCpoint : 0 ≤ Cpoint) (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {m : ℕ} {E : Finset CoefficientRgEdge} (rootMark : Fin m) (e : Fin m → E) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    U.FiniteAt κ ρ s →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ n m (e : Fin m → CoefficientRgEdge), 2 ≤ n → 0 < m →
      let full := T.runningSourceFixedRow j κ (n := n) (fun _ => True) e
      Summable full ∧ (∑' z, full z) ≤ (n.factorial : ℝ) * B n m e) →
    T.prescription.normalization j ≠ 0 →
    let a := 1 / Real.sqrt (2 * ‖T.prescription.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    a + τ ≤ 4 / 5 →
    let count (o : Fin m → Fin 1) (i : Fin 1) := Fintype.card {k : Fin m // o k = i}
    let o : Fin m → Fin 1 := fun _ => 0
    ∀ (labels : ∀ (o : Fin m → Fin 1) i, Fin (count o i) ≃ {k : Fin m // o k = i}),
    let A (d : ℕ) := s⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
      B (d + 2) (count o 0) (fun k => (e (labels o 0 k).val).val)
    Summable A →
    let mass (z : JetKernelOneStepCanonicalSelfIndex) :=
      T.runningSourceWickDatumMass j κ ρ (r := 0) z.datum e
    Summable mass ∧ (∑' z, mass z) ≤
      (2 * jetKernelOneStepSelfConstant * τ ^ 2) * ∑' d, A d := by
  classical
  intro s U hU hAnalytic hB hζ a τ hReserve count o labels A hA mass
  have hs := G.scale_pos
  have hci := G.line_pos
  have hcg := G.gram_pos
  have hmarked : Finset.univ.image o = (Finset.univ : Finset (Fin 1)) := by
    ext i
    exact iff_of_true (Finset.mem_image.mpr ⟨rootMark, Finset.mem_univ _, Subsingleton.elim _ _⟩)
      (Finset.mem_univ _)
  have hcount : count o 0 = m := by
    let E' : {k : Fin m // o k = 0} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun k => ⟨k, rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [count, Fintype.card_fin] using Fintype.card_congr E'
  have hm : count o 0 ≠ 0 := by rw [hcount]; exact Nat.ne_of_gt (Nat.zero_lt_of_lt rootMark.isLt)
  have hA₀ (d : ℕ) : 0 ≤ A d := by
    unfold A
    apply mul_nonneg (by positivity)
    have hb := (hB (d + 2) (count o 0) (fun l => (e (labels o 0 l).val).val)
      (by omega) (Nat.pos_of_ne_zero hm)).2
    have hsum : 0 ≤ (∑' z, T.runningSourceFixedRow j κ
        (n := d + 2) (fun _ => True) (fun l => (e (labels o 0 l).val).val) z) :=
      tsum_nonneg fun z => T.runningSourceFixedRow_nonneg j κ _ _ z
    exact nonneg_of_mul_nonneg_right (hsum.trans hb)
      (show (0 : ℝ) < (d + 2).factorial by positivity)
  let F (d : ℕ) :=
    Σ c : {c // c ∈ Finset.range (d + 1)},
      Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => d + 2) (fun _ => d - c.val),
        JetKernelOneStepColorFiber (fun _ => d) (fun _ => d - c.val) S
  let total (d : ℕ) := ∑ c : {c // c ∈ Finset.range (d + 1)}, ∑ S, ∑ b,
    mass (⟨d, c, S, b⟩ : JetKernelOneStepCanonicalSelfIndex)
  have hmass (z : JetKernelOneStepCanonicalSelfIndex) : 0 ≤ mass z :=
    T.runningSourceWickDatumMass_nonneg j κ hρ.le z.datum e
  have hT (d : ℕ) : total d ≤ (jetKernelOneStepCountedSelf d a τ) * A d / 2 := by
    let deg : Fin 1 → ℕ := fun _ => d
    have hterm (c : {c // c ∈ Finset.range (d + 1)}) :
        (∑ S, ∑ b, mass ⟨d, c, S, b⟩) ≤
          2 * ((d + 2).choose (c.val + 2) : ℝ) * a ^ (d - c.val) * τ ^ (c.val + 2) * A d := by
      let ret : {e // e ∈ jetKernelOneStepRetainedBox deg} := ⟨fun _ => d - c.val, by
        apply Fintype.mem_piFinset.mpr
        intro i
        exact Finset.mem_range.mpr (show d - c.val < d + 2 + 1 by omega)⟩
      have hc : c.val ≤ d := by have := Finset.mem_range.mp c.property; omega
      have hret : d + 2 - (d - c.val) = c.val + 2 := by omega
      have hchoose : (d + 2).choose (d - c.val) = (d + 2).choose (c.val + 2) := by
        rw [← hret]
        exact (Nat.choose_symm (by omega)).symm
      have h := T.runningSourceWickDatumMass_retained_le_of_fixedRows j σ hσ hMarked
        hρ G hpoint hCpoint B deg ret rootMark e hU hAnalytic hB hζ labels
      let N : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => c.val + 2))
      have hN : N ≤ 1 := by
        unfold N
        exact_mod_cast jetKernelOneStep_single_assignment_count (fun _ : Fin 1 => c.val + 2)
      have h' : (∑ S, ∑ b, mass ⟨d, c, S, b⟩) ≤
          2 * N * (((d + 2).choose (c.val + 2) : ℝ) * a ^ (d - c.val) * τ ^ (c.val + 2)) * A d := by
        change (∑ S, ∑ b, mass ⟨d, c, S, b⟩) ≤
          (2 * (Cint / Cgram) ^ (0 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => d + 2 - (d - c.val))) : ℝ) *
          (∏ _ : Fin 1, ((d + 2).choose (d - c.val) : ℝ) * a ^ (d - c.val) *
            τ ^ (d + 2 - (d - c.val))) *
          ∑ p : Fin m → Fin 1, ((∏ i, ((count p i).factorial : ℝ)) / (m.factorial : ℝ)) *
            ((Cpoint / Cint) * s) ^ ((Finset.univ.image p).card - 1) *
            ∏ i, (if i ∈ Finset.univ.image p then s⁻¹ else (s ^ 2)⁻¹) *
              ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
                (if count p i = 0 then (U.degreeNorm κ s d).toReal
                 else B (d + 2) (count p i) (fun l => (e (labels p i l).val).val)) at h
        have hsingle (f : (Fin m → Fin 1) → ℝ) : (∑ x, f x) = f o := by
          apply Finset.sum_eq_single o
          · intro b _ hb
            exact (hb (Subsingleton.elim _ _)).elim
          · intro ho
            exact (ho (Finset.mem_univ _)).elim
        rw [hsingle] at h
        simpa only [hret, hchoose, hmarked, Fin.prod_univ_one, Finset.card_univ, Fintype.card_fin,
          Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
          Finset.mem_univ, ite_true, ite_eq_right hm, div_self (show (m.factorial : ℝ) ≠ 0 by positivity),
          show ((count o 0).factorial : ℝ) = (m.factorial : ℝ) by rw [hcount], N, A] using h
      refine h'.trans ?_
      have hp : 0 ≤ ((d + 2).choose (c.val + 2) : ℝ) * a ^ (d - c.val) * τ ^ (c.val + 2) := by
        unfold a τ
        positivity
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 2))
          hp) (hA₀ d)
      convert he using 1 <;> ring
    unfold total
    refine (Finset.sum_le_sum fun c _ => hterm c).trans_eq ?_
    trans ∑ c ∈ Finset.range (d + 1),
      2 * ((d + 2).choose (c + 2) : ℝ) * a ^ (d - c) * τ ^ (c + 2) * A d
    · exact Finset.sum_coe_sort (Finset.range (d + 1)) (fun c : ℕ =>
        2 * ((d + 2).choose (c + 2) : ℝ) * a ^ (d - c) * τ ^ (c + 2) * A d)
    simp only [jetKernelOneStepCountedSelf, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hCount := jetKernelOneStep_counted_self_norm a τ (by unfold a; positivity) (by unfold τ; positivity)
    hReserve A hA₀ hA
  have hT₀ (d : ℕ) : 0 ≤ total d := Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun b _ => hmass ⟨d, c, S, b⟩
  have hSumm := (hCount.1.div_const 2).of_nonneg_of_le hT₀ hT
  have hSumF (d : ℕ) : (∑' z : F d, mass ⟨d, z⟩) = total d := by
    rw [tsum_fintype, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_sigma]
  let grouped (p : Σ d, F d) := mass p
  have hg : Summable grouped := (summable_sigma_of_nonneg (fun p => hmass p)).mpr ⟨fun d => by
      have : Finite (F d) := by unfold F; infer_instance
      exact Summable.of_finite, by
      change Summable (fun d => ∑' u : F d, mass ⟨d, u⟩)
      simpa only [hSumF] using hSumm⟩
  refine ⟨hg, ?_⟩
  change (∑' p, grouped p) ≤ _
  rw [hg.tsum_sigma]
  change (∑' d, ∑' u : F d, mass ⟨d, u⟩) ≤ _
  simp_rw [hSumF]
  refine (hSumm.tsum_le_tsum hT (hCount.1.div_const 2)).trans ?_
  rw [tsum_div_const]
  exact (div_le_div_of_nonneg_right hCount.2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
