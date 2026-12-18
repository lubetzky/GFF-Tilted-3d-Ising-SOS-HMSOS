-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFourierDerivative
public import TiltedIsing.Impl.RG.JetKernelLocalization
import Mathlib.Tactic

/-!
# The polynomial jet factors of the symbol

§5.4.1 [`sec:infrared-scales`]. The momentum symbol
contains the derivative labels of every leg. At zero momentum only
the zero derivative word survives. Along a momentum line a word is
homogeneous of its total derivative order.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Zero total derivative order means every coordinate is zero. -/
theorem JetMultiIndex.order_eq_zero_iff (m : JetMultiIndex) :
    m.order = 0 ↔ m = JetMultiIndex.zero := by
  constructor
  · intro h
    apply Subtype.ext
    funext a
    have hh := Finset.single_le_sum (fun i _ => Nat.zero_le (m.val i))
      (Finset.mem_univ a)
    change m.val a = 0
    change ∑ i, m.val i = 0 at h
    omega
  · rintro rfl
    simp [JetMultiIndex.order, JetMultiIndex.zero]

/-- At zero momentum the derivative multiplier is the selector of the
undifferentiated leg. -/
theorem jetLegMultiplier_at_zero (α : Fin 4) (m : JetMultiIndex) :
    jetLegMultiplier α m 0 = if m = JetMultiIndex.zero then 1 else 0 := by
  by_cases h : m = JetMultiIndex.zero
  · simp [h]
  · rw [if_neg h]
    have hn : ∃ a, m.val a ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply h
      apply Subtype.ext
      funext a
      exact hn a
    obtain ⟨a, ha⟩ := hn
    unfold jetLegMultiplier
    exact Finset.prod_eq_zero (Finset.mem_univ a)
      (by simp [jetMomentumCoordinate, ha])

/-- The full jet multiplier selects just the zero word at momentum zero. -/
theorem jetWordMultiplier_at_zero {n : ℕ} (α : Fin n → Fin 4)
    (m : Fin n → JetMultiIndex) :
    jetWordMultiplier α m 0 = if m = (fun _ => JetMultiIndex.zero) then 1 else 0 := by
  by_cases h : m = (fun _ => JetMultiIndex.zero)
  · simp [jetWordMultiplier, h]
  · rw [if_neg h]
    have hn : ∃ i, m i ≠ JetMultiIndex.zero := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [jetLegMultiplier_at_zero, hi])

/-- The constant symbol is the true zero-jet coefficient sum. This
identity is algebraic, so the subsequent norm argument supplies its
summability without assuming an independent symbol representation. -/
theorem JetKernel.symbol_at_zero {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) :
    K.symbol n α 0 = ∑' x : RGAnchoredPositionTuple n,
      K.value (n + 1) (fun i => (α i, JetMultiIndex.zero)) x.val := by
  simp [JetKernel.symbol, jetWordMultiplier_at_zero, jetMomentumCoordinate,
    momentumPairing, sourceMomentumDot]

/-- A coordinate momentum scales linearly. -/
theorem jetMomentumCoordinate_smul (q : ℝ × ℝ) (a : Fin 2) (t : ℝ) :
    jetMomentumCoordinate (t • q) a = t * jetMomentumCoordinate q a := by
  by_cases h : a = 0 <;> simp [jetMomentumCoordinate, h]

/-- Each leg multiplier is homogeneous of its derivative order. -/
theorem jetLegMultiplier_smul (α : Fin 4) (m : JetMultiIndex)
    (q : ℝ × ℝ) (t : ℝ) :
    jetLegMultiplier α m (t • q) = (t : ℂ) ^ m.order * jetLegMultiplier α m q := by
  unfold jetLegMultiplier JetMultiIndex.order
  simp only [jetMomentumCoordinate_smul, Complex.ofReal_mul]
  have he (a : Fin 2) :
      (Complex.I * ((jetLabelSign α : ℂ) * ((t : ℂ) * (jetMomentumCoordinate q a : ℂ)))) ^ m.val a =
      (t : ℂ) ^ m.val a *
        (Complex.I * ((jetLabelSign α : ℂ) * (jetMomentumCoordinate q a : ℂ))) ^ m.val a := by
    rw [← mul_pow]
    congr 1
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The full multiplier has exactly the total derivative order. -/
theorem jetWordMultiplier_smul {n : ℕ} (α : Fin n → Fin 4)
    (m : Fin n → JetMultiIndex) (q : Fin n → ℝ × ℝ) (t : ℝ) :
    jetWordMultiplier α m (fun i => t • q i) =
      (t : ℂ) ^ (∑ i, (m i).order) * jetWordMultiplier α m q := by
  simp only [jetWordMultiplier, jetLegMultiplier_smul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

set_option backward.isDefEq.respectTransparency false in
/-- The full symbol derivative includes both the first spatial moment
and the derivative of the polynomial jet factor. -/
theorem JetKernel.symbolLine_hasDerivAt_zero {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hc : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple n =>
        ‖K.value (n + 1) (fun i => (α i, m i)) x.val‖))
    (hv : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple n =>
        ‖K.value (n + 1) (fun i => (α i, m i)) x.val‖ *
          |jetFourierDirection α q x.val|)) :
    HasDerivAt (fun t : ℝ => K.symbol n α (fun i => t • q i))
      (∑ m : Fin (n + 1) → JetMultiIndex,
        ((∑' x : RGAnchoredPositionTuple n,
            K.value (n + 1) (fun i => (α i, m i)) x.val *
              (Complex.I * (jetFourierDirection α q x.val : ℂ))) *
            (0 : ℂ) ^ (∑ i, (m i).order) +
          (∑' x : RGAnchoredPositionTuple n,
            K.value (n + 1) (fun i => (α i, m i)) x.val) *
            ((∑ i, (m i).order : ℕ) : ℂ) *
            (0 : ℂ) ^ ((∑ i, (m i).order) - 1)) * jetWordMultiplier α m q) 0 := by
  have hd (m : Fin (n + 1) → JetMultiIndex) :=
    jetFourier_hasDerivAt
      (fun x : RGAnchoredPositionTuple n =>
        K.value (n + 1) (fun i => (α i, m i)) x.val)
      (fun x => jetFourierDirection α q x.val) (hc m) (hv m) 0
  have hp (m : Fin (n + 1) → JetMultiIndex) :
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (∑ i, (m i).order))
        (((∑ i, (m i).order : ℕ) : ℂ) *
          (0 : ℂ) ^ ((∑ i, (m i).order) - 1)) 0 := by
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_pow (∑ i, (m i).order) (0 : ℝ)) using 1
    · funext t
      simp
    · simp
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
    ((hd m).mul (hp m)).mul_const (jetWordMultiplier α m q))
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_zero,
    mul_assoc] at hs
  convert hs using 1
  · funext t
    unfold JetKernel.symbol
    apply Finset.sum_congr rfl
    intro m _
    rw [jetWordMultiplier_smul]
    have he (x : RGAnchoredPositionTuple n) :
        (∑ i, (jetLabelSign (α i) : ℂ) *
          (momentumPairing (t • q i) (rgIntegerDisplacement (x.val i)) : ℂ)) =
          (jetFourierDirection α (fun i => t • q i) x.val : ℂ) := by
      simp [jetFourierDirection]
    simp_rw [he]
    change (∑' x : RGAnchoredPositionTuple n,
      K.value (n + 1) (fun i => (α i, m i)) x.val *
        Complex.exp (Complex.I *
          (jetFourierDirection α (fun i => t • q i) x.val : ℂ))) *
        ((t : ℂ) ^ (∑ i, (m i).order) * jetWordMultiplier α m q) = _
    simp_rw [jetFourierDirection_smul]
    exact (mul_assoc _ _ _).symm
  · apply Finset.sum_congr rfl
    intro m _
    ring

/-- When the two low-degree coefficient series vanish, the jet symbol
has zero first derivative. This is the polynomial part of L = 0 on
irrelevant kernels; convergence is discharged separately by the norm. -/
theorem JetKernel.IsIrrelevant.quadratic_symbolLine_hasDerivAt_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsIrrelevant)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hc : ∀ m : Fin 2 → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple 1 =>
        ‖K.value 2 (fun i => (α i, m i)) x.val‖))
    (hv : ∀ m : Fin 2 → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple 1 =>
        ‖K.value 2 (fun i => (α i, m i)) x.val‖ *
          |jetFourierDirection α q x.val|)) :
    HasDerivAt (fun t : ℝ => K.symbol 1 α (fun i => t • q i)) 0 0 := by
  convert K.symbolLine_hasDerivAt_zero 1 α q hc hv using 1
  symm
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : (∑ i, (m i).order) < 2
  · have hz (x : RGAnchoredPositionTuple 1) :
        K.value 2 (fun i => (α i, m i)) x.val = 0 :=
      hK.2.1 (fun i => (α i, m i)) hm x.val
    simp only [hz, zero_mul, tsum_zero, mul_zero, add_zero]
  · have h0 : (∑ i, (m i).order) ≠ 0 := by omega
    have h1 : (∑ i, (m i).order) - 1 ≠ 0 := by omega
    rw [zero_pow h0, zero_pow h1]
    simp only [mul_zero, zero_add, zero_mul]

/-- Irrelevant kernels have zero constant quadratic symbol. -/
theorem JetKernel.IsIrrelevant.quadratic_symbol_zero {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) (α : Fin 2 → Fin 4) :
    K.symbol 1 α 0 = 0 := by
  rw [K.symbol_at_zero]
  have hz (x : RGAnchoredPositionTuple 1) :
      K.value 2 (fun i => (α i, JetMultiIndex.zero)) x.val = 0 := by
    apply hK.2.1
    simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  simp only [hz, tsum_zero]

/-- Irrelevant kernels have zero constant quartic symbol. -/
theorem JetKernel.IsIrrelevant.quartic_symbol_zero {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) (α : Fin 4 → Fin 4) :
    K.symbol 3 α 0 = 0 := by
  rw [K.symbol_at_zero]
  have hz (x : RGAnchoredPositionTuple 3) :
      K.value 4 (fun i => (α i, JetMultiIndex.zero)) x.val = 0 := by
    apply hK.2.2
    simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  simp only [hz, tsum_zero]

end TiltedIsing.Impl.RG
