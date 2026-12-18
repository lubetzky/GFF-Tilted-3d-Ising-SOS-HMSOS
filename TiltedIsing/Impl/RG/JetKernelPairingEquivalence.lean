-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowSymbolBoundary
public import TiltedIsing.Impl.RG.JetKernelAlignedMomentum
import Mathlib.Tactic

/-! # The form equivalence on the closed physical carrier

§5.4.1 [`sec:infrared-scales`]. The physical separation is
part of W. The small chart assumption is the standing choice (S),
written as radius < pi/2. The form relation retains its original
definition and is proved equivalent to equality of full jet symbols.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Symbols outside the balanced even nonconstant carrier vanish. -/
theorem JetKernel.symbol_eq_zero_of_not_supported {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (hn : ¬ (2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels α)) :
    K.symbol n α q = 0 := by
  unfold symbol
  apply Finset.sum_eq_zero
  intro m _
  have hz (z : RGAnchoredPositionTuple n) :
      K.value (n + 1) (fun i => (α i, m i)) z.val = 0 := K.support _ _ hn _
  simp only [hz, zero_mul, tsum_zero]

/-- Completely aligned injective physical words lie at zero momentum
in the source's small chart. Repeated words are treated by Pauli instead. -/
theorem jetPhysicalCarrier_aligned_injective_zero
    (W : RenormalizedQuasiparticleInteraction) (hsmall : W.radius < Real.pi / 2)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℂ)
    (hq : JetPhysicalCarrier W.fermiPoint W.radius α (fun i => ((q i).re, (q i).im)))
    (hb : InfraredBalancedLabels α) (heven : Even (n + 2))
    (hinj : Function.Injective α)
    (halign : ∀ i j, jetSignedComplex (α i) (q i) = jetSignedComplex (α j) (q j)) :
    q 0 = 0 := by
  let r := jetSignedComplex (α 0) (q 0)
  have hp := jetPhysicalCarrier_injective_fermiMomentum W n α
    (fun i => ((q i).re, (q i).im)) hq hb heven hinj
  have hcard : n + 2 ≤ 4 := by simpa using Fintype.card_le_of_injective α hinj
  have hsum : (∑ i, jetSignedComplex (α i) (q i)) = (n + 2 : ℝ) • r := by
    simp_rw [halign _ 0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simpa only [r, Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ (n + 2) r).symm
  have hc := hq.2
  rw [jetPhysicalMomentum_sum, hp, zero_add, jetQuasiMomentum_complex, hsum] at hc
  have hr : ‖r‖ ≤ W.radius := by
    simpa only [r, jetSignedComplex_norm, ← jetComplexCoordinates_norm, Complex.eta]
      using hq.1 0
  have hNr : ‖(n + 2 : ℝ) • r‖ ≤ 4 * W.radius := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnreal : (n + 2 : ℝ) ≤ 4 := by exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right hnreal (norm_nonneg r)).trans
      (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hz := jetReciprocal_eq_zero_of_small_coordinates
    (((n + 2 : ℝ) • r).re, ((n + 2 : ℝ) • r).im) hc
    ((Complex.abs_re_le_norm _).trans hNr |>.trans_lt (by linarith))
    ((Complex.abs_im_le_norm _).trans hNr |>.trans_lt (by linarith))
  have hscalar : (n + 2 : ℝ) • r = 0 := by
    apply Complex.ext
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz
  have hrzero : r = 0 := (smul_eq_zero.mp hscalar).resolve_left (by positivity)
  have hh := congrArg (jetSignedComplex (α 0)) hrzero
  change jetSignedComplex (α 0) (jetSignedComplex (α 0) (q 0)) =
    jetSignedComplex (α 0) 0 at hh
  rw [jetSignedComplex_self] at hh
  simpa only [jetSignedComplex, smul_zero] using hh

/-- The reconstruction implication, including every closed-ball
boundary point. Physical separation is data of W, rather than a flavor
conservation assumption on either kernel. -/
theorem JetKernel.LowEquivalent.symbolEquivalent_of_finiteAt
    (W : RenormalizedQuasiparticleInteraction) (hsmall : W.radius < Real.pi / 2)
    {K L : JetKernel W.fermiPoint} {κ ρ s : ℝ}
    (h : K.LowEquivalent W.radius L)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) : K.SymbolEquivalent W.radius L := by
  intro d α q hq
  have hRπ : W.radius < Real.pi := by linarith [Real.pi_pos]
  by_cases hv : 2 ≤ d + 1 ∧ Even (d + 1) ∧ InfraredBalancedLabels α
  · cases d with
    | zero => omega
    | succ n =>
      let qc := fun i : Fin (n + 2) => (⟨(q i).1, (q i).2⟩ : ℂ)
      have hqc : JetPhysicalCarrier W.fermiPoint W.radius α
          (fun i => ((qc i).re, (qc i).im)) := hq
      change K.symbol (n + 1) α (fun i => ((qc i).re, (qc i).im)) =
        L.symbol (n + 1) α (fun i => ((qc i).re, (qc i).im))
      by_cases hne : ∃ i j,
          jetSignedComplex (α i) (qc i) ≠ jetSignedComplex (α j) (qc j)
      · exact h.symbol_eq_of_signed_ne W.radius_pos hRπ hK hL hκ hρ hs n α qc hqc hne
      · have halign : ∀ i j, jetSignedComplex (α i) (qc i) =
            jetSignedComplex (α j) (qc j) := by simpa only [not_exists, not_not] using hne
        by_cases hinj : Function.Injective α
        · have hz := jetPhysicalCarrier_aligned_injective_zero W hsmall n α qc hqc hv.2.2 hv.2.1 hinj halign
          exact h.symbol_eq_of_first_interior W.radius_pos hRπ hK hL hκ hρ hs n α qc hqc
            (by rw [hz, norm_zero]; exact W.radius_pos)
        · have hdup : ∃ i j, α i = α j ∧ i ≠ j := by
            simpa only [Function.Injective, not_forall, not_imp, exists_prop] using hinj
          obtain ⟨i, j, ha, hij⟩ := hdup
          have he : qc i = qc j := by
            have hh := halign i j
            rw [ha] at hh
            have hh' := congrArg (jetSignedComplex (α j)) hh
            simpa only [jetSignedComplex_self] using hh'
          have hcoords : ((qc i).re, (qc i).im) = ((qc j).re, (qc j).im) := by rw [he]
          have hc := hqc.2
          rw [jetPhysicalMomentum_sum] at hc
          rw [K.symbol_eq_zero_of_repeated (n + 1) α _ hc i j hij ha hcoords,
            L.symbol_eq_zero_of_repeated (n + 1) α _ hc i j hij ha hcoords]
  · rw [K.symbol_eq_zero_of_not_supported d α q hv,
      L.symbol_eq_zero_of_not_supported d α q hv]

/-- Equality of the actual normalized low forms is equivalent
to equality of their full symbols on every closed physical carrier. -/
theorem JetKernel.lowEquivalent_iff_symbolEquivalent_of_finiteAt
    (W : RenormalizedQuasiparticleInteraction) (hsmall : W.radius < Real.pi / 2)
    {K L : JetKernel W.fermiPoint} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    K.LowEquivalent W.radius L ↔ K.SymbolEquivalent W.radius L := by
  constructor
  · intro h
    exact h.symbolEquivalent_of_finiteAt W hsmall hK hL hκ hρ hs
  · intro h
    exact h.lowEquivalent_of_finiteAt W.radius_pos (by linarith [Real.pi_pos])
      hK hL hκ hρ hs

end TiltedIsing.Impl.RG
