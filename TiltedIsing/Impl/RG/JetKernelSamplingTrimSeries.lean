-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeTrimTsum
import Mathlib.Tactic

/-! # Trimming a normally summable kernel family

Sampling-independent versions of the Taylor Fubini identities. -/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A uniform absolute Taylor row bound pays the sampling factor in a
normally summable kernel family. -/
theorem jetKernelSampling_joint_taylor_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 2))
    (m : JetMultiIndex) (c : ℂ) (y : ℤ × ℤ) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val * jetTaylorMonomial (ix.2.val j) m * c *
        jetTaylorSampling D k m.order (ix.2.val j) y‖) := by
  obtain ⟨C, hC, hb⟩ := jetTaylorSampling_norm_bound
  have hm := jetKernelTree_joint_moment_summable K κ ρ s hκ hρ hs hK n a m.order m.property
  apply (hm.mul_right (‖c‖ * C)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro ix
  simp only [norm_mul]
  have hmon := jetTaylorMonomial_norm_le_diameter ix.2 j m
  have hsam := hb D k hd m.order (ix.2.val j) y
  have hh := mul_le_mul hmon hsam (norm_nonneg _)
    (by positivity : 0 ≤ (jetPositionDiameter ix.2.val : ℝ) ^ m.order)
  calc
    _ = ‖(K ix.1).value (n + 2) a ix.2.val‖ * ‖c‖ *
        (‖jetTaylorMonomial (ix.2.val j) m‖ *
          ‖jetTaylorSampling D k m.order (ix.2.val j) y‖) := by ring
    _ ≤ ‖(K ix.1).value (n + 2) a ix.2.val‖ * ‖c‖ *
        ((jetPositionDiameter ix.2.val : ℝ) ^ m.order * C) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Quadratic Taylor coefficients commute with a normal tree sum. -/
theorem JetKernel.quadraticTrimCoefficient_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    Summable (fun i => (K i).quadraticTrimCoefficient D k a y) ∧
      (JetKernel.tsum K).quadraticTrimCoefficient D k a y =
        ∑' i, (K i).quadraticTrimCoefficient D k a y := by
  let P := fun (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) =>
    (∑ i, (b i).order) < 2 ∧ m.order = 2 - ∑ i, (b i).order ∧
      (a 0).2 = b 0 ∧ (a 1).2.val = (b 1).val + m.val
  let F := fun (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) (i : I) (z : ℤ × ℤ) =>
    (K i).value 2 (fun j => ((a j).1, b j)) ![0,z] * jetTaylorMonomial z m *
      (Nat.factorial m.order : ℂ) * jetTaylorSampling D k m.order z y
  have hJ (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) :
      Summable (Function.uncurry (F b m)) := by
    have hh := jetKernelSampling_joint_taylor_summable K κ ρ s hκ hρ hs hK D k hd
      0 (fun j => ((a j).1, b j)) 1 m (Nat.factorial m.order : ℂ) y
    have he := hh.comp_injective
      (Equiv.prodCongr (Equiv.refl I) jetQuadraticRelativeEquiv.symm).injective
    exact he.of_norm
  have hterm (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) :
      Summable (fun i => if P b m then ∑' z, F b m i z else 0) := by
    by_cases hp : P b m
    · simpa only [if_pos hp, Function.uncurry] using (hJ b m).prod
    · simp only [if_neg hp]; exact summable_zero
  have hsum : Summable (fun i => ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
      if P b m then ∑' z, F b m i z else 0) :=
    summable_sum (fun b _ => summable_sum (fun m _ => hterm b m))
  refine ⟨hsum, ?_⟩
  change (JetKernel.tsum K).quadraticTrimCoefficient D k a y =
    ∑' i, ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
      if P b m then ∑' z, F b m i z else 0
  rw [Summable.tsum_finsetSum
    (fun b _ => summable_sum (fun m _ => hterm b m))]
  unfold JetKernel.quadraticTrimCoefficient
  apply Finset.sum_congr rfl
  intro b _
  rw [Summable.tsum_finsetSum (fun m _ => hterm b m)]
  apply Finset.sum_congr rfl
  intro m _
  change (if P b m then _ else 0) = _
  by_cases hp : P b m
  · simp only [if_pos hp]
    calc
      _ = ∑' z, ∑' i, F b m i z := by
        apply tsum_congr
        intro z
        simp only [JetKernel.tsum, F, tsum_mul_right]
      _ = _ := (hJ b m).tsum_comm
  · simp [hp]

set_option backward.isDefEq.respectTransparency false in
/-- Quartic Taylor coefficients commute with a normal tree sum, with
the same ordered telescope support and zero-jet input words. -/
theorem JetKernel.quarticTrimCoefficient_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    Summable (fun i => (K i).quarticTrimCoefficient D k a x) ∧
      (JetKernel.tsum K).quarticTrimCoefficient D k a x =
        ∑' i, (K i).quarticTrimCoefficient D k a x := by
  let P := fun (j : Fin 3) (e : Fin 2) =>
    ∀ i : Fin 4, (a i).2 = if i = j.succ then JetMultiIndex.unit e else JetMultiIndex.zero
  let F := fun (j : Fin 3) (e : Fin 2) (i : I) (z : RGAnchoredPositionTuple 3) =>
    if jetQuarticTelescopeSupport j x z then
      (K i).value 4 (fun v => ((a v).1, JetMultiIndex.zero)) z.val *
        jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0
  have hJ (j : Fin 3) (e : Fin 2) : Summable (Function.uncurry (F j e)) := by
    have he : (JetMultiIndex.unit e).order = 1 := by
      fin_cases e <;> simp [JetMultiIndex.unit, JetMultiIndex.order]
    have hh := jetKernelSampling_joint_taylor_summable K κ ρ s hκ hρ hs hK D k hd
      2 (fun v => ((a v).1, JetMultiIndex.zero)) j.succ (JetMultiIndex.unit e) 1 (x j.succ)
    simp only [he, mul_one] at hh
    apply hh.of_norm_bounded
    intro iz
    dsimp [F, Function.uncurry]
    split_ifs <;> simp only [norm_zero, le_refl, norm_nonneg]
  have hterm (j : Fin 3) (e : Fin 2) :
      Summable (fun i => if P j e then ∑' z, F j e i z else 0) := by
    by_cases hp : P j e
    · simpa only [if_pos hp, Function.uncurry] using (hJ j e).prod
    · simp only [if_neg hp]; exact summable_zero
  have hsum : Summable (fun i => ∑ j : Fin 3, ∑ e : Fin 2,
      if P j e then ∑' z, F j e i z else 0) :=
    summable_sum (fun j _ => summable_sum (fun e _ => hterm j e))
  refine ⟨hsum, ?_⟩
  change (JetKernel.tsum K).quarticTrimCoefficient D k a x =
    ∑' i, ∑ j : Fin 3, ∑ e : Fin 2, if P j e then ∑' z, F j e i z else 0
  rw [Summable.tsum_finsetSum
    (fun j _ => summable_sum (fun e _ => hterm j e))]
  unfold JetKernel.quarticTrimCoefficient
  apply Finset.sum_congr rfl
  intro j _
  rw [Summable.tsum_finsetSum (fun e _ => hterm j e)]
  apply Finset.sum_congr rfl
  intro e _
  change (if P j e then _ else 0) = _
  by_cases hp : P j e
  · simp only [if_pos hp]
    calc
      _ = ∑' z, ∑' i, F j e i z := by
        apply tsum_congr
        intro z
        by_cases hz : jetQuarticTelescopeSupport j x z
        · simp only [F, if_pos hz, JetKernel.tsum, tsum_mul_right]
        · simp [F, hz]
      _ = _ := (hJ j e).tsum_comm
  · simp [hp]

/-- Trimming commutes with the signed sum of any normally summable kernel family. -/
theorem JetKernel.trim_tsum_of_sum_normAt_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k) :
    (JetKernel.tsum K).trim D k = JetKernel.tsum (fun i => (K i).trim D k) := by
  have hrel (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      Summable (fun i => (K i).trimRelativeCoefficients D k n a x) ∧
        (JetKernel.tsum K).trimRelativeCoefficients D k n a x =
          ∑' i, (K i).trimRelativeCoefficients D k n a x := by
    rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
    · exact ⟨summable_zero, tsum_zero.symm⟩
    · split_ifs
      · exact JetKernel.quadraticTrimCoefficient_tsum K κ ρ s hκ hρ hs hK D k hd a _
      · exact ⟨summable_zero, tsum_zero.symm⟩
    · exact ⟨summable_zero, tsum_zero.symm⟩
    · split_ifs
      · exact JetKernel.quarticTrimCoefficient_tsum K κ ρ s hκ hρ hs hK D k hd a _
      · exact ⟨summable_zero, tsum_zero.symm⟩
    · exact ⟨summable_zero, tsum_zero.symm⟩
  obtain ⟨hrem, herem⟩ := jetKernelTree_ofRelative_tsum p
    (fun i => (K i).trimRelativeCoefficients D k) (fun n a x => (hrel n a x).1)
  have hret (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      Summable (fun i => (K i).retainIrrelevant.value n a x) := by
    change Summable (fun i => if jetIrrelevantWord a then (K i).value n a x else 0)
    split_ifs
    · rcases n with _ | _ | n
      · have hz : ∀ i, (K i).value 0 a x = 0 := fun i => (K i).support 0 a (by omega) x
        simp only [hz]; exact summable_zero
      · have hz : ∀ i, (K i).value 1 a x = 0 := fun i => (K i).support 1 a (by omega) x
        simp only [hz]; exact summable_zero
      · exact JetKernel.coefficient_summable_of_sum_normAt_lt_top K κ ρ s hρ hs hK n a x
    · exact summable_zero
  have hfun : (JetKernel.tsum K).trimRelativeCoefficients D k =
      fun n a x => ∑' i, (K i).trimRelativeCoefficients D k n a x := by
    funext n a x
    exact (hrel n a x).2
  unfold JetKernel.trim
  rw [hfun, herem]
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then ∑' i, (K i).value n a x else 0) +
    (∑' i, (JetKernel.ofRelative p ((K i).trimRelativeCoefficients D k)).value n a x) =
    ∑' i, ((K i).retainIrrelevant.value n a x +
      (JetKernel.ofRelative p ((K i).trimRelativeCoefficients D k)).value n a x)
  rw [(hret n a x).tsum_add (hrem n a x)]
  congr 1
  change (if jetIrrelevantWord a then ∑' i, (K i).value n a x else 0) =
    ∑' i, if jetIrrelevantWord a then (K i).value n a x else 0
  split_ifs <;> simp

end TiltedIsing.Impl.RG
