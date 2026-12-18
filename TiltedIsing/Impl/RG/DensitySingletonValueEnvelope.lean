-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialReadout
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWeightedDisc
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import TiltedIsing.Impl.RG.NativeFixedMarkBudget
import TiltedIsing.Impl.RG.NativeFieldReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing

/-! # The corrected singleton value envelope at shell zero -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped NNReal

private theorem singletonDiscWeight_le_fixedMarkWeight
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (r : Fin 3) {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    hmsosSampledSourceDiscWeight κ ρ s 0 ⟨n, α, x⟩ ≤
      (s ^ 2)⁻¹ * sourceRGFixedMarkWordWeight (2 * (κ * Real.sqrt s / 2))
        (ρ * Real.sqrt s) 1 (fun _ : Fin m => ((0, r) : CoefficientRgEdge))
        ⟨⟨n, hn⟩, fun i => (α i, x i)⟩ := by
  have hDiameter :
      (jetPositionDiameter (Fin.cons 0 x) : ℝ) =
        Metric.diam (Set.range (fun k => rgIntegerDisplacement (x k)) ∪
          Set.range (fun _ : Fin m => rgIntegerDisplacement (selectedPatchFourierCoord 0))) := by
    rw [jetKernelOneStep_diameter_eq_range]
    congr 1
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun l => ?_) i
      · exact Or.inr ⟨⟨0, hm⟩, by simp [selectedPatchFourierCoord, rgIntegerDisplacement]⟩
      · exact Or.inl ⟨l, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i.succ, by simp⟩
      · exact ⟨0, by simp [selectedPatchFourierCoord, rgIntegerDisplacement]⟩
  have hExp : κ * Real.sqrt (s * (jetPositionDiameter (Fin.cons 0 x) : ℝ)) =
      2 * (κ * Real.sqrt s / 2) * Real.sqrt (jetPositionDiameter (Fin.cons 0 x) : ℝ) := by
    rw [Real.sqrt_mul hs.le]
    ring
  simp only [hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, jetPositionWeight,
    sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight, Real.one_rpow, one_pow,
    mul_one, one_mul, ← hDiameter, hExp]
  have hsOrder : s ^ jetWordOrder α ≤ 1 := pow_le_one₀ hs.le hs₁
  have hNonneg : 0 ≤ (ρ * Real.sqrt s) ^ n / (n.factorial : ℝ) := by positivity
  calc
    _ ≤ ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ) * 1) *
        ((s ^ 2)⁻¹ * Real.exp (2 * (κ * Real.sqrt s / 2) *
          Real.sqrt (jetPositionDiameter (Fin.cons 0 x) : ℝ))) := by
      gcongr
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- The joint mass bounds the complete singleton value envelope.
The degree-zero coefficient uses its own absolutely convergent Taylor
series, and odd field degrees vanish in the corrected field. -/
theorem Packet8NativeTrajectoryAt.singletonValueEnvelope_of_corrected
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) {a c K : P188.Pos} {R : ℝ≥0}
    (hR : 0 < R) (hCorrected : P188.Corrected T a c K R)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hSpace : κ * Real.sqrt s ≤ a.val) (hDegree : ρ * Real.sqrt s ≤ c.val) (r : Fin 3) :
    HmsosSampledSourceValueEnvelope
      (fun t => T.sourceField (E := {(0, r)}) (fun _ => t)) ((R : ℝ) / 4)
      (hmsosSampledSourceDiscWeight κ ρ s 0) := by
  classical
  let e : CoefficientRgEdge := (0, r)
  let E : Finset CoefficientRgEdge := {e}
  let e₀ : E := ⟨e, Finset.mem_singleton_self e⟩
  let : Unique E := ⟨⟨e₀⟩, fun i => Subtype.ext (Finset.mem_singleton.mp i.property)⟩
  have hDefault : ((default : E) : CoefficientRgEdge) = e :=
    Finset.mem_singleton.mp (default : E).property
  let t₀ := (R : ℝ) / 4
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have ht₀ : 0 < t₀ := by positivity
  have htR : t₀ < (R : ℝ) := by dsimp [t₀]; linarith
  let c₀ (m : ℕ) (i : HmsosSampledSourceCoefficient) :=
    T.correctedSource (List.ofFn (fun _ : Fin (m + 1) => e)) i.1 i.2.1 i.2.2
  let weight := hmsosSampledSourceDiscWeight κ ρ s 0
  let a₀ (m : ℕ) (i : HmsosSampledSourceCoefficient) := ‖c₀ m i‖ * t₀ ^ m
  have hSum (i : HmsosSampledSourceCoefficient) (t : ℂ) (ht : ‖t‖ < (R : ℝ)) :
      HasSum (fun m => c₀ m i * t ^ (m + 1)) (T.sourceField (E := E) (fun _ => t) i.1 i.2.1 i.2.2) := by
    have hNorm : ‖(fun _ : E => t)‖ < (R : ℝ) :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr (fun _ => le_rfl)) ht
    have h := (hCorrected.2.2.2.1 i.1 i.2.1 i.2.2).hasSum_orders (fun _ : E => t) hNorm
    simpa [coefficientRgSourceTaylorSum, c₀, hDefault, Fintype.sum_unique,
      Finset.prod_const] using h
  have hSeries (i : HmsosSampledSourceCoefficient) : Summable (fun m => a₀ m i) := by
    have h := (hSum i (t₀ : ℂ) (by simpa [abs_of_pos ht₀] using htR)).summable.norm
    have h' := h.mul_right t₀⁻¹
    simpa [a₀, norm_mul, norm_pow, abs_of_pos ht₀, pow_succ, mul_assoc, ht₀.ne'] using h'
  let u (m : ℕ) (i : HmsosSampledSourceCoefficient) :=
    if 2 ≤ i.1 then weight i * a₀ m i else 0
  let v (i : {i : HmsosSampledSourceCoefficient // 2 ≤ i.1}) : SourceRGFixedMarkWord :=
    ⟨⟨i.val.1, i.property⟩, fun j => (i.val.2.1 j, i.val.2.2 j)⟩
  have hv : Function.Injective v := by
    rintro ⟨⟨n, α, x⟩, hn⟩ ⟨⟨n', α', x'⟩, hn'⟩ h
    have he : n = n' := congrArg (fun z : SourceRGFixedMarkWord => z.1.val) h
    subst n'
    have hf := eq_of_heq (Sigma.mk.inj h).2
    have hα : α = α' := funext fun i => congrArg Prod.fst (congrFun hf i)
    have hx : x = x' := funext fun i => congrArg Prod.snd (congrFun hf i)
    subst α'
    subst x'
    rfl
  let Q := max 1 (K.val * (d + (R / 2 : ℝ)))
  let L := (R / 2 : ℝ)⁻¹
  have hL : 0 < L := by dsimp [L]; positivity
  have hRows (m : ℕ) : Summable (u m) ∧
      (∑' i, u m i) ≤ ((s ^ 2)⁻¹ * Q * L) * (1 / 2 : ℝ) ^ m := by
    let ev : Fin (m + 1) → CoefficientRgEdge := fun _ => e
    let f (i : SourceRGFixedMarkWord) :=
      sourceRGFixedMarkWordWeight (2 * (κ * Real.sqrt s / 2)) (ρ * Real.sqrt s) 1 ev i *
        ‖T.correctedSource (List.ofFn ev) i.1.val (fun j => (i.2 j).1) (fun j => (i.2 j).2)‖
    have hSpace' : 2 * (κ * Real.sqrt s / 2) * Real.sqrt 1 ≤ a.val := by
      rw [Real.sqrt_one, mul_one]
      linarith only [hSpace]
    have hBudget := T.fixedMarkWordBudget_of_P188Corrected hCorrected hR
      (by positivity : 0 ≤ κ * Real.sqrt s / 2) (by positivity : 0 < ρ * Real.sqrt s)
      hDegree zero_lt_one le_rfl hSpace' (Nat.succ_ne_zero m) ev
    have hRead (i : SourceRGFixedMarkWord) :=
      T.sourceField_tupleReadout_eq_correctedSource hCorrected hR (Nat.succ_pos m)
        ev (lt_of_lt_of_le (by decide : 0 < 2) i.1.property) (fun j => (i.2 j).1) (fun j => (i.2 j).2)
    dsimp only at hBudget
    simp_rw [hRead] at hBudget
    have hB : Summable f ∧ ∑' i, f i ≤ Q * L ^ (m + 1) := hBudget
    let B := (s ^ 2)⁻¹ * t₀ ^ m
    have hMajor := (hB.1.comp_injective hv).mul_left B
    have hTerm (i : {i : HmsosSampledSourceCoefficient // 2 ≤ i.1}) :
        u m i.val ≤ B * f (v i) := by
      simp only [u, ite_eq_left i.property, a₀, B, f, v, c₀, ev]
      have hW := singletonDiscWeight_le_fixedMarkWeight (κ := κ) hρ hs hs₁ r
        (Nat.succ_pos m) i.property i.val.2.1 i.val.2.2
      dsimp only [weight, e]
      calc
        _ ≤ ((s ^ 2)⁻¹ * _) * (‖c₀ m i.val‖ * t₀ ^ m) :=
          mul_le_mul_of_nonneg_right hW (by positivity)
        _ = _ := by dsimp only [c₀, e]; ring
    have hSub : Summable (fun i : {i : HmsosSampledSourceCoefficient // 2 ≤ i.1} => u m i.val) :=
      hMajor.of_nonneg_of_le (fun i => by
        simp only [u, ite_eq_left i.property, a₀]
        unfold weight hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
        positivity) hTerm
    have hSumU : Summable (u m) := by
      let I : Set HmsosSampledSourceCoefficient := {i | 2 ≤ i.1}
      have hRestr : Summable (u m ∘ (Subtype.val : I → _)) := hSub
      have hIndicator : Summable (I.indicator (u m)) :=
        summable_subtype_iff_indicator.mp hRestr
      exact hIndicator.congr (fun i => by by_cases hi : 2 ≤ i.1 <;> simp [I, u, Set.indicator, hi])
    refine ⟨hSumU, ?_⟩
    have hSupport : Function.support (u m) ⊆ {i : HmsosSampledSourceCoefficient | 2 ≤ i.1} := by
      intro i hi
      by_contra hn
      exact hi (ite_eq_right hn)
    rw [← tsum_subtype_eq_of_support_subset hSupport]
    calc
      _ ≤ ∑' i : {i : HmsosSampledSourceCoefficient // 2 ≤ i.1}, B * f (v i) :=
        hSub.tsum_le_tsum hTerm hMajor
      _ ≤ ∑' i, B * f i := hMajor.tsum_le_tsum_of_inj v hv
        (fun i _ => by unfold B f sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight; positivity)
        (fun _ => le_rfl) (hB.1.mul_left B)
      _ ≤ B * (Q * L ^ (m + 1)) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hB.2 (by positivity)
      _ = _ := by
        have hHalf : t₀ * L = 1 / 2 := by dsimp [t₀, L]; field_simp <;> norm_num
        rw [← hHalf, mul_pow, pow_succ]
        dsimp only [B]
        ring
  have hu (m : ℕ) (i : HmsosSampledSourceCoefficient) : 0 ≤ u m i := by
    unfold u weight a₀ hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    split <;> positivity
  have hGeometric : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hJoint : Summable (fun p : ℕ × HmsosSampledSourceCoefficient => u p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => hu p.1 p.2)).mpr
      ⟨fun m => (hRows m).1, (hGeometric.mul_left ((s ^ 2)⁻¹ * Q * L)).of_nonneg_of_le
          (fun m => tsum_nonneg (hu m)) (fun m => (hRows m).2)⟩
  let A (i : HmsosSampledSourceCoefficient) := ∑' m, a₀ m i
  have hA (i : HmsosSampledSourceCoefficient) : 0 ≤ A i := tsum_nonneg (fun _ => by positivity)
  have hHigh : Summable (fun i => if 2 ≤ i.1 then weight i * A i else 0) := by
    refine ((summable_prod_of_nonneg (fun p => hu p.2 p.1)).mp hJoint.prod_symm).2.congr ?_
    intro i
    by_cases hi : 2 ≤ i.1
    · simp only [u, hi, ite_true, A, tsum_mul_left]
    · simp [u, hi]
  have hLow : Summable (fun i => if 2 ≤ i.1 then 0 else weight i * A i) := by
    let empty : HmsosSampledSourceCoefficient := ⟨0, Fin.elim0, Fin.elim0⟩
    refine summable_of_ne_finset_zero (s := {empty}) fun i hi => ?_
    by_cases hn : 2 ≤ i.1
    · simp [hn]
    rcases i with ⟨n, α, x⟩
    change ¬ 2 ≤ n at hn
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact (hi (Finset.mem_singleton.mpr (by
        congr 1
        exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))).elim
    · have hOdd (m : ℕ) : c₀ m ⟨1, α, x⟩ = 0 := by
        dsimp [c₀]
        rw [List.ofFn_succ]
        exact T.correctedSource_cons_eq_zero_of_odd e _ (by decide) α x
      simp [A, a₀, hOdd]
  refine ⟨A, hA, (hHigh.add hLow).congr (fun i => ?_), ?_⟩
  · change (if 2 ≤ i.1 then weight i * A i else 0) +
      (if 2 ≤ i.1 then 0 else weight i * A i) = weight i * A i
    by_cases hi : 2 ≤ i.1 <;> simp [hi]
  intro i t ht
  have ht' : ‖t‖ < t₀ := by simpa [Metric.mem_ball, dist_zero_right, t₀] using ht
  change ‖T.sourceField (E := E) (fun _ => t) i.1 i.2.1 i.2.2‖ ≤ (∑' m, a₀ m i) * ‖t‖
  rw [← (hSum i t (ht'.trans htR)).tsum_eq]
  refine (norm_tsum_le_tsum_norm (hSum i t (ht'.trans htR)).summable.norm).trans ?_
  rw [← tsum_mul_right]
  refine ((hSum i t (ht'.trans htR)).summable.norm).tsum_le_tsum
    (fun m => ?_) ((hSeries i).mul_right ‖t‖)
  rw [norm_mul, norm_pow, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht'.le _) (norm_nonneg _))
    (norm_nonneg _)

end TiltedIsing.Impl.RG
