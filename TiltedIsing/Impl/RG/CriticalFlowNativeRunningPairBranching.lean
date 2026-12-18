-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairRetained
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Complete branching mass of a native source pair -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The signed absolute outgoing mass at fixed branching arity and
physical marks, summed over every field degree. The ordinary child
uses its sampled degree norm and the marked child is evaluated only at
its assigned physical tuple. The allocation factor is the full source
factorial average. The pinned-child powers survive the Wick count
(§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickDatumMass_branching_le_of_pairMerger
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCpoint : 0 ≤ Cpoint) {r : ℕ} (hr : 0 < r)
    {E : Finset CoefficientRgEdge} (rootMark : Fin 2) (e : Fin 2 → E)
    (B : (Fin 2 → Fin (r + 1)) → (n m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let split (o : Fin 2 → Fin (r + 1)) := 2 ≤ (Finset.univ.image o).card
    let rate (o : Fin 2 → Fin (r + 1)) := if split o then 2 * κ else κ
    let amp (o : Fin 2 → Fin (r + 1)) :=
      if split o then Real.exp (-(κ / Real.sqrt 2 * Real.sqrt
        (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e)))) else 1
    (∀ o, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) (rate o) s Cint Cgram) →
    (∀ o (l b : JetLeg × (ℤ × ℤ)),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight (rate o) s (l.2 - b.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + b.1.2.order))) →
    (∀ o, U.FiniteAt (rate o) ρ s) →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ o n m (t : Fin m → CoefficientRgEdge), 2 ≤ n → 0 < m →
      let full := T.runningSourceFixedRow j (rate o) (n := n) (fun _ => True) t
      Summable full ∧ (∑' z, full z) ≤ (n.factorial : ℝ) * B o n m t) →
    T.prescription.normalization j ≠ 0 →
    let a := 1 / Real.sqrt (2 * ‖T.prescription.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    a + 4 * τ ≤ 1 →
    let ec := Subtype.val ∘ e
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin 2 // o k = i}
    ∀ (labels : ∀ (o : Fin 2 → Fin (r + 1)) i, Fin (count o i) ≃ {k : Fin 2 // o k = i}),
    let marked (o : Fin 2 → Fin (r + 1)) := Finset.univ.image o
    let incoming (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) (d : ℕ) :=
      (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
        (if count o i = 0 then (U.degreeNorm (rate o) s d).toReal
         else B o (d + 2) (count o i) (fun l => ec (labels o i l).val))
    (∀ o i, Summable (incoming o i)) →
    let mass (d : JetKernelOneStepColorDatum (r + 1)) :=
      T.runningSourceWickDatumMass j κ ρ d e
    Summable mass ∧ (∑' d, mass d) ≤
      (2 / ((r + 1 : ℕ) * (r : ℝ)) * (Cint / Cgram) ^ r * (1 / 2 : ℝ) ^ (r + 1)) *
        ∑ o : Fin 2 → Fin (r + 1), ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o *
          ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, ∑' d, incoming o i d := by
  classical
  intro s U split rate amp G hpoint hU hAnalytic hB hζ a τ hReserve ec count labels marked incoming hIncoming mass
  let o₀ : Fin 2 → Fin (r + 1) := fun _ => 0
  have hs := (G o₀).scale_pos
  have hc := (G o₀).gram_pos
  have hi := (G o₀).line_pos
  let alloc (o : Fin 2 → Fin (r + 1)) :=
    ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o *
      ((Cpoint / Cint) * s) ^ ((marked o).card - 1)
  have ha (o : Fin 2 → Fin (r + 1)) : 0 ≤ alloc o := by unfold alloc amp; split_ifs <;> positivity
  have hA (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) (d : ℕ) : 0 ≤ incoming o i d := by
    unfold incoming
    apply mul_nonneg (by split_ifs <;> positivity)
    split_ifs with hcount
    · exact ENNReal.toReal_nonneg
    · have hb := (hB o (d + 2) (count o i) (fun l => ec (labels o i l).val)
        (by omega) (Nat.pos_of_ne_zero hcount)).2
      have hsum : 0 ≤ (∑' z, T.runningSourceFixedRow j (rate o)
          (n := d + 2) (fun _ => True) (fun l => ec (labels o i l).val) z) :=
        tsum_nonneg fun z => T.runningSourceFixedRow_nonneg j (rate o) _ _ z
      exact nonneg_of_mul_nonneg_right (hsum.trans hb)
        (show (0 : ℝ) < (d + 2).factorial by positivity)
  let C := 2 / ((r + 1 : ℕ) * (r : ℝ)) * (Cint / Cgram) ^ r * (1 / 2 : ℝ) ^ (r + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  let G₀ (degree : Fin (r + 1) → ℕ) := ∑ o, alloc o * ∏ i, incoming o i (degree i)
  have hProd (o : Fin 2 → Fin (r + 1)) := jetKernelOneStep_fintype_product_rows
    (incoming o) (fun i => ∑' d, incoming o i d) (hA o) (hIncoming o) (fun _ => le_rfl)
  have hG : Summable G₀ :=
    summable_sum fun o _ => (hProd o).1.mul_left _
  let K (n : Fin (r + 1) → ℕ) := Σ v : {v // v ∈ jetKernelOneStepRetainedBox n},
    Σ S : JetKernelOneStepSelections (fun i => n i + 2) v.val,
      JetKernelOneStepColorFiber n v.val S
  let Eidx : JetKernelOneStepColorDatum (r + 1) ≃ (Σ n, K n) :=
    jetKernelOneStepCanonicalEquiv (Nat.succ_pos r)
  let terms (degree : Fin (r + 1) → ℕ) :=
    ∑ v : {v // v ∈ jetKernelOneStepRetainedBox degree},
      ∑ S, ∑ b, mass (jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree v.val S b)
  have hNonneg (d : JetKernelOneStepColorDatum (r + 1)) : 0 ≤ mass d :=
    T.runningSourceWickDatumMass_nonneg j κ hρ.le d e
  have hDegree (degree : Fin (r + 1) → ℕ) : terms degree ≤ C * G₀ degree := by
    let term (v : Fin (r + 1) → ℕ) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - v i)) : ℝ) *
        ∏ i, ((degree i + 2).choose (v i) : ℝ) * a ^ (v i) * τ ^ (degree i + 2 - v i)
    let datum (v : {v // v ∈ jetKernelOneStepRetainedBox degree})
        (S : JetKernelOneStepSelections (fun i => degree i + 2) v.val)
        (b : JetKernelOneStepColorFiber degree v.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree v.val S b
    let F := 2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)
    have hterm (v : {v // v ∈ jetKernelOneStepRetainedBox degree}) :
        ∑ S, ∑ b, mass (datum v S b) ≤ F * term v.val * G₀ degree := by
      have h := T.runningSourceWickDatumMass_retained_le_of_pairMerger j σ hσ hMarked
        hκ hρ hCpoint degree v rootMark e B G hpoint hU hAnalytic hB hζ labels
      simpa only [F, term, G₀, alloc, mass, ← mul_assoc] using h
    change (∑ v : {v // v ∈ jetKernelOneStepRetainedBox degree}, ∑ S, ∑ b,
      mass (datum v S b)) ≤ _
    refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    have hfactor : F * (∑ v : {v // v ∈ jetKernelOneStepRetainedBox degree}, term v.val) =
        jetKernelOneStepCountedBranching (fun i => degree i + 2) a τ (Cint / Cgram) / 2 := by
      rw [Finset.sum_coe_sort]
      unfold jetKernelOneStepCountedBranching
      change F * (∑ v ∈ jetKernelOneStepRetainedBox degree, term v) =
        (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ) *
          ∑ v ∈ jetKernelOneStepRetainedBox degree, term v) / 2
      unfold F
      ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun o _ =>
      mul_nonneg (ha o) (Finset.prod_nonneg fun i _ => hA o i _))
    have hb := jetKernelOneStep_counted_branching_reserve (fun i => degree i + 2)
      (show 2 ≤ r + 1 by omega) a τ (Cint / Cgram) (by unfold a; positivity)
      (by unfold τ; positivity) (by positivity) hReserve
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine hb.trans_eq ?_
    simp only [show r + 1 - 1 = r by omega]
    unfold C
    ring
  have ht := (hG.mul_left C).of_nonneg_of_le (fun degree => Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun b _ => hNonneg _) hDegree
  have hSumF (degree : Fin (r + 1) → ℕ) :
      (∑' u : K degree, mass (Eidx.symm ⟨degree, u⟩)) = terms degree := by
    change (∑' u :
        Σ v : {v // v ∈ jetKernelOneStepRetainedBox degree},
          Σ S : JetKernelOneStepSelections (fun i => degree i + 2) v.val,
            JetKernelOneStepColorFiber degree v.val S,
        mass (Eidx.symm ⟨degree, u⟩)) = _
    rw [tsum_fintype]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.sum_sigma]
    rfl
  have hSum : Summable mass := Eidx.symm.summable_iff.mp
    ((summable_sigma_of_nonneg (fun d => hNonneg (Eidx.symm d))).mpr
      ⟨fun d => by
        have : Finite (K d) := by unfold K; infer_instance
        exact Summable.of_finite,
        by simpa only [hSumF] using ht⟩)
  refine ⟨hSum, ?_⟩
  calc
    _ = ∑' degree, terms degree := by
      rw [← Eidx.symm.tsum_eq mass]
      change (∑' d, (mass ∘ Eidx.symm) d) = _
      rw [(Eidx.symm.summable_iff.mpr hSum).tsum_sigma]
      exact tsum_congr hSumF
    _ ≤ ∑' degree, C * G₀ degree := ht.tsum_le_tsum hDegree (hG.mul_left C)
    _ ≤ _ := by
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ hC
      unfold G₀
      rw [Summable.tsum_finsetSum (fun o _ => (hProd o).1.mul_left _)]
      apply Finset.sum_le_sum
      intro o _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hProd o).2 (ha o)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
