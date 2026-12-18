-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfReadout
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingSeries
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
import Mathlib.Tactic

/-! # Paying the centered quadratic displacement on each source column -/

public section

namespace TiltedIsing.Impl.RG

/-- Choose the auxiliary displacement exponent after the marked
column is selected. The resulting factor is uniform in its positions
and the shell. The enlarged exponential and the factor `2 / b ^ 2`
of the centered contraction together cost just the first moment
already present in the zero-jet quadratic source norm
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawQuadraticColumn_displacementReserve
    {κ s : ℝ} (hs : 0 < s) {n : ℕ} (x : Fin n → ℤ × ℤ) (hx : x ≠ 0) :
    ∃ b > 0,
      (2 / b ^ 2) * jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 x) ≤
        (4 * Real.exp 1 * Real.sqrt 2) * (s * ∑ i, ‖rgIntegerDisplacement (x i)‖) *
          jetPositionWeight κ s (Fin.cons 0 x) := by
  let y : Fin (n + 1) → ℤ × ℤ := Fin.cons 0 x
  let m := ∑ i, ‖rgIntegerDisplacement (x i)‖
  let δ := (jetPositionDiameter y : ℝ)
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnorm (i : Fin (n + 1)) : ‖rgIntegerDisplacement (y i)‖ ≤ m := by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [y, rgIntegerDisplacement] using hm
    · simpa only [y, Fin.cons_succ] using
        Finset.single_le_sum (f := fun i => ‖rgIntegerDisplacement (x i)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  have hδm : δ ≤ 2 * m := by
    have h : jetPositionDiameter y ≤ (⟨2 * m, by positivity⟩ : NNReal) := by
      unfold jetPositionDiameter
      apply Finset.sup_le
      intro ij _
      change ‖rgIntegerDisplacement (y ij.1 - y ij.2)‖ ≤ 2 * m
      rw [rgIntegerDisplacement_sub']
      exact (norm_sub_le _ _).trans (by linarith [hnorm ij.1, hnorm ij.2])
    exact h
  have hδ : 0 < δ := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    have hi' : rgIntegerDisplacement (x i) ≠ 0 := by
      intro h
      apply hi
      have h₁ : ((x i).1 : ℝ) = 0 := congrArg Prod.fst h
      have h₂ : ((x i).2 : ℝ) = 0 := congrArg Prod.snd h
      exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    have h : ‖rgIntegerDisplacement (x i)‖₊ ≤ jetPositionDiameter y := by
      calc
        _ = ‖rgIntegerDisplacement (y i.succ - y 0)‖₊ := by simp [y]
        _ ≤ _ := Finset.le_sup (s := Finset.univ)
          (f := fun ij : Fin (n + 1) × Fin (n + 1) =>
            ‖rgIntegerDisplacement (y ij.1 - y ij.2)‖₊)
          (b := (i.succ, 0)) (Finset.mem_univ _)
    exact (norm_pos_iff.mpr hi').trans_le h
  let t := Real.sqrt (Real.sqrt 2) * Real.sqrt (s * δ)
  have ht : 0 < t := by dsimp only [t]; positivity
  let b := t⁻¹
  refine ⟨b, inv_pos.mpr ht, ?_⟩
  have hb : b * t = 1 := inv_mul_cancel₀ ht.ne'
  have ht₂ : t ^ 2 = Real.sqrt 2 * (s * δ) := by
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg 2), Real.sq_sqrt (mul_nonneg hs.le hδ.le)]
  have hweight : jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s y =
      jetPositionWeight κ s y * Real.exp 1 := by
    unfold jetPositionWeight
    change Real.exp ((κ + b * Real.sqrt (Real.sqrt 2)) * Real.sqrt (s * δ)) =
      Real.exp (κ * Real.sqrt (s * δ)) * Real.exp 1
    rw [add_mul, mul_assoc b, ← show t = Real.sqrt (Real.sqrt 2) * Real.sqrt (s * δ) from rfl,
      hb, Real.exp_add]
  change 2 / b ^ 2 * jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s y ≤
    (4 * Real.exp 1 * Real.sqrt 2) * (s * m) * jetPositionWeight κ s y
  rw [hweight, show 2 / b ^ 2 = 2 * t ^ 2 by simp [b, inv_pow, div_inv_eq_mul], ht₂]
  calc
    _ = (2 * Real.exp 1 * Real.sqrt 2 * s) * δ * jetPositionWeight κ s y := by ring
    _ ≤ (2 * Real.exp 1 * Real.sqrt 2 * s) * (2 * m) * jetPositionWeight κ s y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδm (by positivity))
        (Real.exp_nonneg _)
    _ = _ := by ring

/-- The displacement estimate of the centered bilinear costs a common
constant on each unit coordinate of the marked remainder space. It
retains the original marked input engineering factor and applies at
the same degree weight as the branching output
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawQuadraticColumn_markedMass_of_displacementReserve
    {κ ρ s : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (α : Fin 2 → JetLeg) (hjet : jetWordOrder α = 0)
    (x : Fin 2 → ℤ × ℤ) (hx : x ≠ 0) :
    ∃ b > 0,
      let i : SourceRGRawSourceIndex := ⟨0, α, x⟩
      let M := sourceRGChildMassTerm True (0 : Fin 2) κ s b
        (sourceRGRawWeightedCoordinateKernel κ ρ s i)
      Summable M ∧
        (s * (ρ * Real.sqrt s) ^ 2 / 2) * ((2 / b ^ 2) * ∑' y, M y) ≤
          4 * Real.exp 1 * Real.sqrt 2 := by
  obtain ⟨b, hb, hr⟩ := sourceRGRawQuadraticColumn_displacementReserve (κ := κ) hs x hx
  refine ⟨b, hb, ?_⟩
  intro i M
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ s i
  let m := ∑ j, ‖rgIntegerDisplacement (x j)‖
  let W := jetPositionWeight κ s (Fin.cons 0 x)
  let Wb := jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 x)
  let C := 4 * Real.exp 1 * Real.sqrt 2
  have hW : 0 < W := Real.exp_pos _
  have hWb : 0 < Wb := Real.exp_pos _
  have hCm : 0 < C * (s * m) * W :=
    (mul_pos (by positivity : 0 < 2 / b ^ 2) hWb).trans_le hr
  have hm : 0 < m := by
    by_contra! hm
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    exact (not_le_of_gt hCm) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hC (mul_nonpos_of_nonneg_of_nonpos hs.le hm)) hW.le)
  have hw : w = (ρ ^ 2 / 2) * (s * m) * W := by
    simp only [w, i, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
      sourceRGRawSourceWeight, hjet, zero_add, zero_mul, pow_zero, mul_one, ite_true,
      jetPositionWeight, Real.exp_zero, W, m]
    norm_num [Nat.factorial, Fin.sum_univ_two] <;>
      exact Or.inl (Or.inl (Fin.sum_univ_two _))
  have hw₀ : 0 < w := by rw [hw]; positivity
  let z₀ (j : Fin 2) := (α j, x j)
  let m₀ := Wb * ((s ^ 2)⁻¹ * w⁻¹)
  have hM (z : Fin 2 → JetLeg × (ℤ × ℤ)) : M z = if z = z₀ then m₀ else 0 := by
    have he : ((fun j => (z j).1) = α ∧ (fun j => (z j).2) = x) ↔ z = z₀ := by
      constructor
      · rintro ⟨ha, hb⟩
        exact funext fun j => Prod.ext (congrFun ha j) (congrFun hb j)
      · rintro rfl
        exact ⟨rfl, rfl⟩
    have hz : sourceRGRawWeightedCoordinateKernel κ ρ s i 2 (fun j => (z j).1)
        (fun j => (z j).2) = if z = z₀ then (w : ℂ)⁻¹ else 0 := by
      change sourceRGRawSector (n := 2) (fun a y =>
        if a = α ∧ y = x then (w : ℂ)⁻¹ else 0) 2 _ _ = _
      rw [sourceRGRawSector, dite_eq_left rfl]
      change (if (fun j => (z j).1) = α ∧ (fun j => (z j).2) = x then (w : ℂ)⁻¹ else 0) = _
      simp only [he]
    by_cases hz₀ : z = z₀
    · subst z
      simp only [M, sourceRGChildMassTerm, ite_true, hz, z₀, hjet, pow_zero, one_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hw₀.le, m₀, Wb]
    · simp only [M, sourceRGChildMassTerm, ite_true, hz, ite_eq_right hz₀, mul_zero, norm_zero]
  have hsum : HasSum M m₀ := by
    simpa only [hM z₀, ite_true] using
      (hasSum_single (f := M) z₀ fun z hz => by rw [hM, ite_eq_right hz])
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  change _ ≤ C
  calc
    _ = (ρ ^ 2 / 2) * ((2 / b ^ 2) * Wb) * w⁻¹ := by
      dsimp only [m₀]
      rw [mul_pow, Real.sq_sqrt hs.le]
      field_simp [hs.ne', hb.ne', hw₀.ne'] <;> ring
    _ ≤ (ρ ^ 2 / 2) * (C * (s * m) * W) * w⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
    _ = C := by rw [hw]; field_simp [hρ.ne', hs.ne', hm.ne', hW.ne'] <;> ring

end TiltedIsing.Impl.RG
