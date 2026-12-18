-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeStep

import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Ordered bilinear coefficients relative to a fixed source -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Coefficients with the source fixed at zero, indexed by the ordered
colors and derivatives of the two field occurrences. -/
abbrev SourceBilinearKernel :=
  (Fin 2 → Fin 4) → (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ

/-- The same normalized exterior projection as the common finite step,
with the source kept fixed. -/
@[expose] noncomputable def sourceBilinearAlternating (K : SourceBilinearKernel) : SourceBilinearKernel :=
  fun α m x => jetKernelOneStepAlternating (fun a y => K (fun i => (a i).1) (fun i => (a i).2) y)
    (fun i => (α i, m i)) x

/-- Exterior signs act by simultaneous transport of field occurrences,
including both derivative and position slots. -/
theorem sourceBilinearAlternating_comp (K : SourceBilinearKernel) (α : Fin 2 → Fin 4)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) (π : Equiv.Perm (Fin 2)) :
    sourceBilinearAlternating K (α ∘ π) (m ∘ π) (x ∘ π) =
      (Equiv.Perm.sign π : ℂ) * sourceBilinearAlternating K α m x :=
  jetKernelOneStepAlternating_comp _ (fun i => (α i, m i)) x π

private theorem sourceBilinearAnchor_weight_comp (κ s : ℝ) (x : Fin 2 → ℤ × ℤ)
    (π : Equiv.Perm (Fin 2)) :
    jetPositionWeight κ s (sourceBilinearAnchor (x ∘ π)).val =
      jetPositionWeight κ s (sourceBilinearAnchor x).val := by
  let τ : Equiv.Perm (Fin 3) :=
    (finSuccEquiv 2).trans ((Equiv.optionCongr π).trans (finSuccEquiv 2).symm)
  have he : (sourceBilinearAnchor (x ∘ π)).val = (sourceBilinearAnchor x).val ∘ τ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sourceBilinearAnchor, τ, Function.comp_apply]
    · simp [sourceBilinearAnchor, τ, Function.comp_apply]
  rw [he]
  exact congrArg (fun d : NNReal => Real.exp (κ * Real.sqrt (s * d)))
    (jetPositionDiameter_permute (sourceBilinearAnchor x).val τ)

private abbrev BilinearSlot := ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → ℤ × ℤ)

private noncomputable def sourceBilinearWeight (κ s : ℝ) (u : BilinearSlot) : ℝ :=
  s ^ (∑ i, (u.1.2 i).order) * jetPositionWeight κ s (sourceBilinearAnchor u.2).val

/-- Source-anchored spatial mass summed over all ordered field sectors
and retained derivative words of one bilinear. -/
@[expose] noncomputable def sourceBilinearMass (κ s : ℝ) (K : SourceBilinearKernel) : ENNReal :=
  ∑' u : ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → ℤ × ℤ),
    ENNReal.ofReal (s ^ (∑ i, (u.1.2 i).order) *
      jetPositionWeight κ s (sourceBilinearAnchor u.2).val) * ‖K u.1.1 u.1.2 u.2‖ₑ

private def bilinearPermute (π : Equiv.Perm (Fin 2)) : BilinearSlot ≃ BilinearSlot :=
  ((jetOccurrencePermute π).prodCongr (jetOccurrencePermute π)).prodCongr (jetOccurrencePermute π)

private theorem sourceBilinearWeight_permute (κ s : ℝ) (u : BilinearSlot)
    (π : Equiv.Perm (Fin 2)) :
    sourceBilinearWeight κ s (bilinearPermute π u) = sourceBilinearWeight κ s u := by
  have he : (∑ i, ((u.1.2 ∘ π) i).order) = ∑ i, (u.1.2 i).order :=
    Equiv.sum_comp π (fun i => (u.1.2 i).order)
  change s ^ (∑ i, ((u.1.2 ∘ π) i).order) *
    jetPositionWeight κ s (sourceBilinearAnchor (u.2 ∘ π)).val = _
  rw [he, sourceBilinearAnchor_weight_comp]
  rfl

private theorem sourceBilinearAlternating_enorm_le (K : SourceBilinearKernel) (u : BilinearSlot) :
    ‖sourceBilinearAlternating K u.1.1 u.1.2 u.2‖ₑ ≤
      ((2 : ℕ).factorial : ENNReal)⁻¹ *
        ∑ π : Equiv.Perm (Fin 2), ‖K (u.1.1 ∘ π) (u.1.2 ∘ π) (u.2 ∘ π)‖ₑ := by
  let f : JetCoefficients := sourceRGRawSector (fun a x =>
    K (fun i => (a i).1) (fun i => (a i).2) x)
  have h := jetAntisymmetrize_enorm_le f 2 (fun i => (u.1.1 i, u.1.2 i)) u.2
  simpa only [jetAntisymmetrize, f, sourceRGRawSector, dite_true, Function.comp_def,
    sourceBilinearAlternating, jetKernelOneStepAlternating] using h

/-- Alternation has cost one in the source-anchored norm. The
permutation average keeps both output orders even at coincident sites. -/
theorem sourceBilinearAlternating_mass_le (K : SourceBilinearKernel) (κ s : ℝ) :
    sourceBilinearMass κ s (sourceBilinearAlternating K) ≤ sourceBilinearMass κ s K := by
  let F (u : BilinearSlot) := ENNReal.ofReal (sourceBilinearWeight κ s u) * ‖K u.1.1 u.1.2 u.2‖ₑ
  let c := ((2 : ℕ).factorial : ENNReal)⁻¹
  calc
    _ ≤ ∑' u : BilinearSlot, c * ∑ π : Equiv.Perm (Fin 2), F (bilinearPermute π u) := by
      apply ENNReal.tsum_le_tsum
      intro u
      change ENNReal.ofReal (sourceBilinearWeight κ s u) * ‖sourceBilinearAlternating K u.1.1 u.1.2 u.2‖ₑ ≤ _
      refine (mul_le_mul' le_rfl (sourceBilinearAlternating_enorm_le K u)).trans_eq ?_
      rw [← mul_assoc, mul_comm _ c, mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      change _ = ENNReal.ofReal (sourceBilinearWeight κ s (bilinearPermute π u)) *
        ‖K (bilinearPermute π u).1.1 (bilinearPermute π u).1.2 (bilinearPermute π u).2‖ₑ
      rw [sourceBilinearWeight_permute]
      rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp_rw [Equiv.tsum_eq (bilinearPermute _) F]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc]
      have hc : c * ((2 : ℕ).factorial : ENNReal) = 1 :=
        ENNReal.inv_mul_cancel (by norm_num [Nat.factorial_two]) (by norm_num)
      rw [hc, one_mul]
      rfl

/-- Simultaneously permuting the field coefficients and their Fourier
arguments is an exact reindexing of the ordered source symbol. -/
theorem sourceBilinearSymbol_comp (K : SourceBilinearKernel)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (π : Equiv.Perm (Fin 2)) :
    sourceBilinearSymbol α (fun m x => K (α ∘ π) (m ∘ π) (x ∘ π)) q =
      sourceBilinearSymbol (α ∘ π) (K (α ∘ π)) (q ∘ π) := by
  unfold sourceBilinearSymbol
  conv_rhs => rw [← (jetOccurrencePermute (A := JetMultiIndex) π).sum_comp]
  apply Finset.sum_congr rfl
  intro m _
  have he : jetWordMultiplier (α ∘ π) (m ∘ π) (q ∘ π) = jetWordMultiplier α m q :=
    Equiv.prod_comp π (fun i => jetLegMultiplier (α i) (m i) (q i))
  change _ = (∑' x, K (α ∘ π) (m ∘ π) x * jetSymbolPhase (α ∘ π) (q ∘ π) x) *
    jetWordMultiplier (α ∘ π) (m ∘ π) (q ∘ π)
  rw [he]
  congr 1
  rw [← (jetOccurrencePermute (A := ℤ × ℤ) π).tsum_eq
    (fun x => K (α ∘ π) (m ∘ π) x * jetSymbolPhase (α ∘ π) (q ∘ π) x)]
  apply tsum_congr
  intro x
  change _ = K (α ∘ π) (m ∘ π) (x ∘ π) * jetSymbolPhase (α ∘ π) (q ∘ π) (x ∘ π)
  rw [jetSymbolPhase_permute]

/-- The normalized alternating sum of source-relative coefficients
gives the corresponding normalized signed average of their symbols. -/
theorem sourceBilinearAlternating_symbol_of_summable
    (K : SourceBilinearKernel) (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hK : ∀ β m, Summable (fun x => ‖K β m x‖)) :
    sourceBilinearSymbol α (sourceBilinearAlternating K α) q =
      (((2 : ℕ).factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin 2),
        (Equiv.Perm.sign π : ℂ) * sourceBilinearSymbol (α ∘ π) (K (α ∘ π)) (q ∘ π) := by
  let c := (((2 : ℕ).factorial : ℂ))⁻¹
  let A (π : Equiv.Perm (Fin 2)) := (Equiv.Perm.sign π : ℂ)
  let F (π : Equiv.Perm (Fin 2)) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) :=
    K (α ∘ π) (m ∘ π) (x ∘ π) * jetSymbolPhase α q x
  let M (m : Fin 2 → JetMultiIndex) := jetWordMultiplier α m q
  have hφ (x : Fin 2 → ℤ × ℤ) : ‖jetSymbolPhase α q x‖ = 1 := by
    simp only [jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_exp_I_mul_ofReal]
  have hF (π : Equiv.Perm (Fin 2)) (m : Fin 2 → JetMultiIndex) : Summable (F π m) := by
    apply Summable.of_norm
    simpa only [F, norm_mul, hφ, mul_one, Function.comp_def, jetOccurrencePermute,
      Equiv.coe_fn_mk] using
      (hK (α ∘ π) (m ∘ π)).comp_injective (jetOccurrencePermute (A := ℤ × ℤ) π).injective
  have hsum (m : Fin 2 → JetMultiIndex) :
      (∑' x, sourceBilinearAlternating K α m x * jetSymbolPhase α q x) =
        c * ∑ π : Equiv.Perm (Fin 2), A π * ∑' x, F π m x := by
    calc
      _ = ∑' x, c * ∑ π : Equiv.Perm (Fin 2), A π * F π m x := by
        apply tsum_congr
        intro x
        simp only [sourceBilinearAlternating, jetKernelOneStepAlternating, c, A, F,
          Finset.sum_mul, mul_assoc, Function.comp_def]
      _ = _ := by
        rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => (hF π m).mul_left (A π))]
        simp only [tsum_mul_left]
  calc
    _ = ∑ m, (c * ∑ π : Equiv.Perm (Fin 2), A π * ∑' x, F π m x) * M m := by
      simp only [sourceBilinearSymbol, hsum, M]
    _ = c * ∑ π : Equiv.Perm (Fin 2), A π * (∑ m, (∑' x, F π m x) * M m) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      refine congrArg (c * ·) (Finset.sum_congr rfl fun π _ => ?_)
      exact congrArg (A π * ·) (sourceBilinearSymbol_comp K α q π)

end TiltedIsing.Impl.RG.Packet3
