-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedEngineering
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

private noncomputable def incomingBilinearTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ s : ℝ) (V U : SourceRGRawKernel)
    {r : ℕ} (f : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (q : SourceRGBilinearOutgoingSector f)
    (i : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)) : ℂ :=
  ((r + 1).factorial : ℂ)⁻¹ *
    ((jetPositionWeight κ s (Fin.cons 0 i.2) * s ^ jetWordOrder i.1 : ℝ) *
      sourceRGRawNormalize ζ
        (sourceRGRawColorContraction g (r + 1) q.datum (Function.update (fun _ => V) root U))
        2 i.1 i.2)

set_option backward.isDefEq.respectTransparency false in
private theorem incomingBilinearBlock
    {κ : ℝ} {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {s c₁ cΓ ρ : ℝ}
      (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
      {r : ℕ} (d : Fin (r + 1) → ℕ) (root : Fin (r + 1))
      (pivot : ∀ i, Fin (d i + 2)) (U : Fin (r + 1) → SourceRGRawKernel)
      (hU : ∀ i, i ≠ root → ∀ α x t,
        ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖)
      (ζ : ℂ) (E : Finset (Fin (r + 1) → ℕ))
      (k q : (Fin (r + 1) → ℕ) → ℕ)
      (hE : ∀ e ∈ E, (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 * k e + 2 ∧
        (∑ i, (d i + 2)) = 2 * q e + (2 * k e + 2) ∧ r ≤ q e) :
      let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s 0 (U i)
      (∀ i, Summable (mass i)) →
      let Sel (e : E) := JetKernelOneStepSelections (fun i => d i + 2) e.val
      let datum (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
        jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c
      let T (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) (i : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)) :=
        ((r + 1).factorial : ℂ)⁻¹ *
          ((jetPositionWeight κ s (Fin.cons 0 i.2) * s ^ jetWordOrder i.1 : ℝ) *
            sourceRGRawNormalize ζ (sourceRGRawColorContraction g (r + 1) (datum e S c) U)
              2 i.1 i.2)
      (∀ e S c, Summable (fun i => ‖T e S c i‖)) ∧
        (∑ e : E, ∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T e S c i‖) ≤
          (s / ρ ^ 2) * jetKernelOneStepCountedBranching (fun i => d i + 2)
            (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, mass i y := by
  intro mass hmass Sel datum T
  let M i := ∑' y, mass i y
  have hM i : 0 ≤ M i := by
    apply tsum_nonneg
    intro y
    unfold mass sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  let lam := c₁ / cΓ
  let A i := (ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ) * M i
  let W (Z : SourceRGRawKernel) (n : ℕ)
      (y : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 y.2 *
      (s ^ jetWordOrder y.1 * ‖Z n y.1 y.2‖) / (n.factorial : ℝ)
  let B (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
    W (sourceRGRawColorContraction g (r + 1) (datum e S c) U) (datum e S c).external
  have hB (e : E) := sourceRGBranchingAnchoredColorSum_le_of_completeDegreeMass
    G d e.val root pivot U hU hmass
  let factor (e : E) := (4 * s / ρ ^ 2) *
    ((a * (ρ * Real.sqrt s)) ^ (2 * k e.val + 2) / ((r + 1).factorial : ℝ))
  have hs := G.scale_pos
  have hfactor (e : E) : 0 ≤ factor e := by dsimp only [factor, a]; positivity
  have hrow (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :
      Summable (fun i => ‖T e S c i‖) ∧ (∑' i, ‖T e S c i‖) ≤ factor e * ∑' y, B e S c y := by
    let D := datum e S c
    let Z := sourceRGRawColorContraction g (r + 1) D U
    have hn : D.external = 2 * k e.val + 2 := D.external_eq.trans (hE e e.property).2.1
    by_cases hTwo : D.external = 2
    · have hDegree : 2 * k e.val + 2 = 2 := hn.symm.trans hTwo
      let total : ℝ := ∑' y, B e S c y
      have hraw : Summable (W Z D.external) ∧ (∑' y, W Z D.external y) ≤ total :=
        ⟨(hB e).1 S c, le_rfl⟩
      rw [hTwo] at hraw
      have he (i : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)) :
          ‖T e S c i‖ = factor e * W Z 2 i := by
        have hw : 0 ≤ jetPositionWeight κ s (Fin.cons 0 i.2) * s ^ jetWordOrder i.1 :=
          mul_nonneg (Real.exp_pos _).le (pow_nonneg hs.le _)
        change ‖((r + 1).factorial : ℂ)⁻¹ *
          ((↑(jetPositionWeight κ s (Fin.cons 0 i.2) * s ^ jetWordOrder i.1) : ℂ) *
            sourceRGRawNormalize ζ Z 2 i.1 i.2)‖ = _
        rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hw]
        simp only [factor, hDegree, W, sourceRGRawNormalize, sourceAnchoredAreaWeight, norm_mul, a,
          show (2 : ℕ) / 2 = 1 by decide, pow_one, mul_pow,
          Real.sq_sqrt (show 0 ≤ ‖ζ⁻¹‖ / 2 by positivity), Real.sq_sqrt hs.le,
          show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat]
        field_simp [hs.ne', hρ.ne'] <;> ring
      simp_rw [he]
      rw [tsum_mul_left]
      exact ⟨hraw.1.mul_left _, mul_le_mul_of_nonneg_left hraw.2 (hfactor e)⟩
    · have hz (i : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)) : T e S c i = 0 := by
        have hy : Z 2 i.1 i.2 = 0 := dite_eq_right (Ne.symm hTwo)
        change ((r + 1).factorial : ℂ)⁻¹ *
          ((↑(jetPositionWeight κ s (Fin.cons 0 i.2) * s ^ jetWordOrder i.1) : ℂ) *
            sourceRGRawNormalize ζ Z 2 i.1 i.2) = 0
        simp only [sourceRGRawNormalize, hy, mul_zero]
      refine ⟨by simp [hz], ?_⟩
      simp only [hz, norm_zero, tsum_zero]
      exact mul_nonneg (hfactor e) (tsum_nonneg fun y => by
        dsimp only [B, W]
        unfold sourceAnchoredAreaWeight jetPositionWeight
        positivity [hs])
  refine ⟨fun e S c => (hrow e S c).1, ?_⟩
  let X (e : Fin (r + 1) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)
  let Y := (4 * s / ρ ^ 2) * (lam ^ r / ((r + 1).factorial : ℝ)) * ∏ i, A i
  have hfinite (e : E) :
      (∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T e S c i‖) ≤ Y * X e := by
    have he := hE e e.property
    have hq : ((∑ i, (d i + 2)) - ∑ i, e.val i) / 2 = q e := by rw [he.2.1, he.2.2.1]; omega
    have h := (hB e).2
    rw [hq] at h
    refine (Finset.sum_le_sum (fun S _ => Finset.sum_le_sum (fun c _ => (hrow e S c).2))).trans ?_
    simp only [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h (hfactor e)).trans_eq ?_
    have heng := sourceRGBranchingAnchored_selection_engineering
      (k := k e.val + 1) (q := q e) d e.val he.1 (by omega) (by omega)
      he.2.2.2 M a ρ s c₁ cΓ hρ hs G.gram_pos
    rw [show 2 * (k e.val + 1) = 2 * k e.val + 2 by omega] at heng
    dsimp only [factor, Y, X, A, lam, τ]
    simp only [div_eq_mul_inv] at heng ⊢
    linear_combination (4 * s * (ρ ^ 2)⁻¹) * heng
  have hsubset : E ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)) :=
    fun e he => Fintype.mem_piFinset.mpr (fun i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hE e he).1 i)))
  have hX (e : Fin (r + 1) → ℕ) : 0 ≤ X e := by dsimp only [X, a, τ]; positivity
  have hY : 0 ≤ Y := by
    have hA i : 0 ≤ A i := mul_nonneg (by positivity) (hM i)
    dsimp only [Y, lam]
    exact mul_nonneg (by positivity [G.line_pos, G.gram_pos])
      (Finset.prod_nonneg fun i _ => hA i)
  calc
    _ ≤ ∑ e : E, Y * X e := Finset.sum_le_sum fun e _ => hfinite e
    _ = Y * ∑ e ∈ E, X e := by
      rw [← Finset.mul_sum, Finset.sum_subtype E (fun _ => Iff.rfl)]
    _ ≤ Y * ∑ e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)), X e :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun e _ _ => hX e)) hY
    _ = _ := by
      let L := ∑ e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)), X e
      have hCount : jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam =
          (4 * lam ^ r / ((r + 1).factorial : ℝ)) * L := by
        unfold jetKernelOneStepCountedBranching
        simp only [Nat.add_sub_cancel]
        rfl
      rw [hCount]
      change (4 * s / ρ ^ 2 * (lam ^ r / ((r + 1).factorial : ℝ)) * ∏ i, A i) * L =
        (s / ρ ^ 2) * ((4 * lam ^ r / ((r + 1).factorial : ℝ)) * L) * ∏ i, A i
      ring

private theorem incomingBilinearBlock_of_ordinaryFiniteAt
    {κ : ℝ} {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s c₁ cΓ ρ : ℝ}
      (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
      (ζ : ℂ) (V : JetKernel p) (U : SourceRGRawKernel) (hV : V.FiniteAt κ ρ s) :
    let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
    let P (n : ℕ) := if 2 ≤ n then
      s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
        ∑' y, mass (n - 2) y) else 0
    (∀ n, Summable (mass n)) →
    ∀ {r : ℕ} (f : Fin (r + 1) → ℕ) (root : Fin (r + 1)),
    (∀ i, 2 ≤ f i ∧ Even (f i)) →
    let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let N := V.oneStepInputDegreeMass κ ρ s
    let T (u : SourceRGBilinearOutgoingSector f × ((Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ))) :=
      incomingBilinearTerm g ζ κ s V.value U f root u.1 u.2
    Summable (fun u => ‖T u‖) ∧
      (∑' u, ‖T u‖) ≤ (1 / ρ ^ 2) * (jetKernelOneStepCountedBranching f a
        (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ l, Function.update (fun _ : Fin (r + 1) => N) root P l (f l)) := by
  intro mass P hmass r f root hf a N T
  let d i := f i - 2
  have hd i : d i + 2 = f i := Nat.sub_add_cancel (hf i).1
  let W := Function.update (fun _ : Fin (r + 1) => V.value) root U
  let pivot (i : Fin (r + 1)) : Fin (d i + 2) := 0
  let m i := sourceRGChildMassTerm (i = root) (pivot i) κ s 0 (W i)
  let P₀ (n : ℕ) := if 2 ≤ n then
    ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
      ∑' y, mass (n - 2) y else 0
  have ht (i : Fin (r + 1)) (hi : i ≠ root) :
      ∀ α x t, ‖W i (d i + 2) α (fun l => x l + t)‖ = ‖W i (d i + 2) α x‖ := by
    intro α x t
    rw [show W i = V.value from Function.update_of_ne hi ..]
    exact V.norm_translate _ α x t
  have hm₁ i : Summable (m i) := by
    by_cases hi : i = root
    · subst i
      simpa only [m, W, Function.update_self, eq_self, pivot] using hmass (d root)
    · simpa only [m, W, hi, Function.update_of_ne hi] using
        (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ G.scale_pos 0 (d i) (pivot i)).1
  have hm₂ i : ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
      (∑' y, m i y) = Function.update (fun _ : Fin (r + 1) => N) root P₀ i (f i) := by
    by_cases hi : i = root
    · subst i
      simp only [m, W, Function.update_self, eq_self, pivot, P₀, (hf root).1, ite_true, d, mass]
    · have h := sourceRGChildMassTerm_ordinary_weighted_of_finiteAt hV hρ G.scale_pos 0 (d i)
        ((hd i).symm ▸ (hf i).2) (pivot i)
      conv at h => rhs; rw [hd i]
      simpa only [m, W, hi, Function.update_of_ne hi, mul_pow, N] using h
  let E := sourceRGBilinearOutgoingRetained d
  let k (e : Fin (r + 1) → ℕ) := (∑ i, e i) / 2 - 1
  let q (e : Fin (r + 1) → ℕ) := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
  have hE (e) (he : e ∈ E) := sourceRGBilinearOutgoingRetained_spec
    (fun i => (hd i).symm ▸ (hf i).2) he
  obtain ⟨hSum, hBound⟩ := incomingBilinearBlock G hρ d root pivot W ht ζ E k q hE hm₁
  have hRow (z : SourceRGBilinearOutgoingSector f) : Summable (fun i => ‖T (z, i)‖) :=
    hSum z.1 z.2.1 z.2.2
  have hSummable : Summable (fun u => ‖T u‖) :=
    (summable_prod_of_nonneg (fun u => norm_nonneg (T u))).mpr
      ⟨hRow, Summable.of_finite⟩
  refine ⟨hSummable, ?_⟩
  rw [hSummable.tsum_prod]
  have hFiber (e : E) :
      (∑' z : Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T (⟨e, z⟩, i)‖) =
      ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T (⟨e, ⟨S, c⟩⟩, i)‖ := by
    rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
    exact Finset.sum_congr rfl fun S _ => tsum_fintype _
  dsimp only [SourceRGBilinearOutgoingSector]
  rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
  refine (le_of_eq (Finset.sum_congr rfl (fun e _ => hFiber e))).trans (hBound.trans_eq ?_)
  change (s / ρ ^ 2) * jetKernelOneStepCountedBranching (fun i => d i + 2)
    (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
    (∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, m i y) = _
  simp_rw [hm₂]
  have hcount := congrArg (fun degrees => jetKernelOneStepCountedBranching degrees
    (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ))
    (show (fun i => d i + 2) = f from funext hd)
  rw [hcount]
  have hprod (R : ℕ → ℝ) :
      (∏ i, Function.update (fun _ : Fin (r + 1) => N) root R i (f i)) =
        R (f root) * ∏ i ∈ Finset.univ.erase root, N (f i) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => Function.update (fun _ : Fin (r + 1) => N) root R i (f i))
      (Finset.mem_univ root), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod P₀, hprod P]
  simp only [P, P₀, (hf root).1, ite_true, a, div_self hρ.ne', one_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem activeIncomingBilinearMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let X := (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)
    let w (u : X) := jetPositionWeight κ s (Fin.cons 0 u.2) * s ^ jetWordOrder u.1
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V.value U
    Summable (fun z : X × SourceRGRawActiveOutgoingDatum => w z.1 * ‖C z.2 2 z.1.1 z.1.2‖) := by
  intro X w C
  let B := 1 / ρ ^ 2
  have hB : 0 ≤ B := by positivity
  obtain ⟨hmass, hPsum, _⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let P (n : ℕ) := if 2 ≤ n then
    s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y)
    else 0
  have hP : Summable P := by
    refine (hPsum.mul_left s).congr ?_
    intro n
    split_ifs with hn <;> simp [P, mass, hn]
  have hP₀ (n : ℕ) : 0 ≤ P n := by
    unfold P
    split
    · have hmass' : 0 ≤ ∑' y, mass (n - 2) y := tsum_nonneg fun y => by
        unfold mass sourceRGChildMassTerm jetPositionWeight
        simp only [ite_true]
        positivity
      positivity [G.scale_pos]
    · exact le_rfl
  let N := V.oneStepInputDegreeMass κ ρ s
  let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  let lam := c₁ / cΓ
  let Y (z : HmsosSampledSourceBranchIndex) :=
    SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2 × X
  let T (q : Σ z, Y z) : ℂ :=
    if ∀ l, 2 ≤ q.1.2.2 l ∧ Even (q.1.2.2 l) then
      incomingBilinearTerm g ζ κ s V.value U q.1.2.2 q.1.2.1 q.2.1 q.2.2
    else 0
  let F (z : HmsosSampledSourceBranchIndex) := ∑' u, ‖T ⟨z, u⟩‖
  have hN₀ := V.oneStepInputDegreeMass_nonneg κ ρ s
  have hlam : 0 ≤ lam := div_nonneg G.line_pos.le G.gram_pos.le
  have hFiber (z : HmsosSampledSourceBranchIndex) :
      Summable (fun u => ‖T ⟨z, u⟩‖) ∧
      F z ≤ B * (jetKernelOneStepCountedBranching z.2.2 a τ lam *
        ∏ l, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P l (z.2.2 l)) := by
    by_cases hz : ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
    · have he (u : Y z) :
          T ⟨z, u⟩ = incomingBilinearTerm g ζ κ s V.value U
            z.2.2 z.2.1 u.1 u.2 := ite_eq_left hz
      simp_rw [F, he]
      exact incomingBilinearBlock_of_ordinaryFiniteAt G hρ ζ V U hV hmass z.2.2 z.2.1 hz
    · have hprod (l : Fin (z.1 + 2)) :
          0 ≤ Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P l (z.2.2 l) := by
        by_cases hl : l = z.2.1
        · subst l
          rw [Function.update_self]
          exact hP₀ _
        · rw [Function.update_of_ne hl]
          exact hN₀ _
      have hn : 0 ≤ jetKernelOneStepCountedBranching z.2.2 a τ lam := by
        unfold jetKernelOneStepCountedBranching a τ
        positivity
      simp only [F, T, ite_eq_right hz,
        norm_zero, summable_zero, tsum_zero, true_and]
      exact mul_nonneg hB (mul_nonneg hn (Finset.prod_nonneg fun l _ => hprod l))
  have hsmall' : lam * (∑' n, N n) ≤ 1 / 2 := by
    rw [hV.tsum_oneStepInputDegreeMass]
    exact hSmall
  have ha : 0 ≤ a := by unfold a; positivity
  have hτ : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hreserve' : a + 4 * τ ≤ 1 := by simpa only [a, τ, div_self hρ.ne', one_mul] using hReserve
  have hnorm (z : HmsosSampledSourceBranchIndex) : ‖(F z : ℂ)‖ = F z :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _))
  have hCount := (sourceFlowBranchingSeries_of_counted_bound ha hτ hlam hB hreserve'
    hN₀ hP₀ hV.oneStepInputDegreeMass_summable hP hsmall'
    (fun r root f => (F ⟨r, root, f⟩ : ℂ))
    (fun r root f => (hnorm ⟨r, root, f⟩).trans_le (hFiber ⟨r, root, f⟩).2)).1
  have hsum : Summable F := by simpa only [hnorm] using hCount
  have hT : Summable (fun z => ‖T z‖) :=
    (summable_sigma_of_nonneg (fun z => norm_nonneg (T z))).mpr
      ⟨fun z => (hFiber z).1, hsum⟩
  let pack (z : X × SourceRGRawValidOutgoingDatum) : Σ t, Y t := ⟨z.2.1.val, z.2.2, z.1⟩
  have hpack : Function.Injective pack := by
    rintro ⟨i, ⟨t, q⟩⟩ ⟨i', ⟨t', q'⟩⟩ hEq
    have ht : t = t' := Subtype.ext (congrArg Sigma.fst hEq)
    subst t'
    have hq : (q, i) = (q', i') := (Sigma.mk.inj hEq).2.eq
    cases hq
    rfl
  let E := Equiv.prodCongr (Equiv.refl X) sourceRGRawActiveOutgoingDatum_equiv
  refine ((hT.comp_injective hpack).comp_injective E.injective).congr ?_
  rintro ⟨u, v⟩
  let b := sourceRGRawActiveOutgoingDatum_counted v
  have hb := b.1.property
  have hv : sourceRGRawValidOutgoingDatum_canonical b = v :=
    sourceRGRawActiveOutgoingDatum_leftInverse v
  have hw (u : X) : 0 ≤ w u := by dsimp [w, jetPositionWeight]; positivity [G.scale_pos]
  change ‖T (pack (u, b))‖ = w u * ‖C v 2 u.1 u.2‖
  rw [← congrArg (fun a => C a 2 u.1 u.2) hv]
  let c := ((b.1.val.1 + 2).factorial : ℂ)⁻¹
  let Z := sourceRGRawColorContraction g (b.1.val.1 + 2) b.2.datum
    (Function.update (fun _ => V.value) b.1.val.2.1 U) 2 u.1 u.2
  have hTrow : T (pack (u, b)) = c * ((w u : ℂ) * (ζ⁻¹ ^ ((2 : ℕ) / 2) * Z)) := by
    simp only [T, pack, ite_eq_left hb, incomingBilinearTerm, sourceRGRawNormalize, c, Z, w]
  have hCrow : C (sourceRGRawValidOutgoingDatum_canonical b) 2 u.1 u.2 =
      ζ⁻¹ ^ ((2 : ℕ) / 2) * (c * Z) := rfl
  rw [hTrow, hCrow, mul_left_comm c, ← mul_assoc c, mul_comm c, mul_assoc,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw u)]

set_option backward.isDefEq.respectTransparency false in
private theorem incomingBilinear_eq_activeSum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) :
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V U
    Summable (fun a : SourceRGRawActiveOutgoingDatum => C a 2 α x) →
    sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V U) 2 α x =
      ∑' a : SourceRGRawActiveOutgoingDatum, C a 2 α x := by
  intro C h
  let J := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
  let F (a : J) :=
    ζ⁻¹ ^ (2 / 2) * ((a.1 + 2).factorial : ℂ)⁻¹ *
      sourceRGRawColorContraction g (a.1 + 2) a.2.1
        (Function.update (fun _ => V) a.2.2 U) 2 α x
  have hFval (a : SourceRGRawActiveOutgoingDatum) : F a.val = C a 2 α x := by
    simp only [F, C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize, mul_assoc]
  have hzero (a : J)
      (ha : ¬(Even a.2.1.external ∧ 2 ≤ a.2.1.external ∧ a.1 + 1 ≤ a.2.1.pairs)) :
      F a = 0 := by
    by_cases hd : (2 : ℕ) = a.2.1.external
    · have hq : a.2.1.pairs < a.1 + 1 := by
        by_contra! hq
        exact ha ⟨hd ▸ (by decide : Even 2), hd ▸ le_rfl, hq⟩
      simp only [F, sourceRGRawColorContraction_eq_zero_of_pairs_lt g a.2.1 hq,
        Pi.zero_apply, mul_zero]
    · have hz : sourceRGRawColorContraction g (a.1 + 2) a.2.1
          (Function.update (fun _ => V) a.2.2 U) 2 α x = 0 := dite_eq_right hd
      simp only [F, hz, mul_zero]
  have hext : Function.extend (Subtype.val : SourceRGRawActiveOutgoingDatum → J)
      (fun a => C a 2 α x) 0 = F := by
    funext a
    by_cases ha : Even a.2.1.external ∧ 2 ≤ a.2.1.external ∧ a.1 + 1 ≤ a.2.1.pairs
    · exact (Subtype.val_injective.extend_apply _ _ (⟨a, ha⟩ : SourceRGRawActiveOutgoingDatum)).trans
        (hFval ⟨a, ha⟩).symm
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨b, hb⟩, rfl⟩; exact ha hb)]
      exact (hzero a ha).symm
  have hsum := h.hasSum
  rw [← hasSum_extend_zero Subtype.val_injective, hext] at hsum
  rw [← hsum.tsum_eq, hsum.summable.tsum_sigma]
  simp only [sourceRGRawNormalize, sourceRGRawPositiveBranching, ← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro r
  have hr : Summable (fun u : Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2) =>
      F ⟨r, u⟩) :=
    hsum.summable.comp_injective (fun _ _ hEq => (Sigma.mk.inj hEq).2.eq)
  rw [hr.tsum_sigma]
  apply tsum_congr
  intro d
  rw [tsum_fintype, Finset.mul_sum]

/-- The normalized branching contraction retains the incoming
bilinear spatial and jet mass. Only its degree-two output is used
for the trim, and the count keeps the signed active data. -/
theorem sourceRGRawNormalizedBranching_incomingBilinearMass_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    Summable (fun u : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ) =>
      jetPositionWeight κ s (Fin.cons 0 u.2) * s ^ jetWordOrder u.1 *
        ‖sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U) 2 u.1 u.2‖) := by
  let X := (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)
  let w (u : X) := jetPositionWeight κ s (Fin.cons 0 u.2) * s ^ jetWordOrder u.1
  let C := sourceRGRawActiveOutgoingBranchKernel g ζ V.value U
  have hw (u : X) : 0 < w u := by dsimp [w, jetPositionWeight]; positivity [G.scale_pos]
  have hIn := activeIncomingBilinearMass G hρ ζ hReserve V hV hSmall U hU
  refine hIn.prod.of_nonneg_of_le (fun u => mul_nonneg (hw u).le (norm_nonneg _)) ?_
  intro u
  have hm : Summable (fun a : SourceRGRawActiveOutgoingDatum => ‖C a 2 u.1 u.2‖) :=
    (summable_mul_left_iff (hw u).ne').mp (hIn.prod_factor u)
  change w u * ‖sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U) 2 u.1 u.2‖ ≤
    ∑' z, w u * ‖C z 2 u.1 u.2‖
  rw [incomingBilinear_eq_activeSum g ζ V.value U u.1 u.2 hm.of_norm, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hm) (hw u).le

end TiltedIsing.Impl.RG
