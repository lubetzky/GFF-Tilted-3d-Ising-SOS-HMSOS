-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
import TiltedIsing.Impl.RG.JetKernelRelativeMass
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Exterior projection of the ordered reference symbol -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The plane-wave test of a signed ordered row, before exterior
projection. The first position is pinned and all retained derivative
labels are summed using the actual leg multipliers. -/
@[expose] noncomputable def coefficientRgOrderedSymbol {n : ℕ}
    (F : (Fin (n + 1) → JetLeg) → (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ) : ℂ :=
  ∑ m : Fin (n + 1) → JetMultiIndex,
    (∑' x : RGAnchoredPositionTuple n,
      F (fun i => (α i, m i)) x.val * jetSymbolPhase α u x.val) *
        jetWordMultiplier α m u

/-- On the reciprocal carrier the two translation characters cancel.
Exterior projection is the factorial-normalized average of the
ordered symbols with the actual occurrence signs. Every permutation
reanchors at its first retained occurrence, without a degree factor
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgOrderedSymbol_alternating
    {p : Fin 2 → ℝ × ℝ} {n : ℕ}
    (F : (Fin (n + 1) → JetLeg) → (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (hF : ∀ a x t, F a (fun i => x i + t) =
      F a x * renormalizedLatticeCharacter (jetWordMomentum p a) t)
    (hs : ∀ a, Summable (fun x : RGAnchoredPositionTuple n => ‖F a x.val‖))
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum
      (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α u)) :
    coefficientRgOrderedSymbol (jetKernelOneStepAlternating F) α u =
      ((n + 1).factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℂ) *
          coefficientRgOrderedSymbol F (α ∘ π) (u ∘ π) := by
  classical
  let a (m : Fin (n + 1) → JetMultiIndex) (i : Fin (n + 1)) : JetLeg := (α i, m i)
  let Q (π : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1) → JetMultiIndex)
      (x : RGAnchoredPositionTuple n) :=
    F (a m ∘ π) (x.val ∘ π) * jetSymbolPhase α u x.val
  let R (π : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1) → JetMultiIndex)
      (x : RGAnchoredPositionTuple n) :=
    F (a m ∘ π) x.val * jetSymbolPhase (α ∘ π) (u ∘ π) x.val
  have hR (π : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1) → JetMultiIndex) :
      Summable (R π m) := by
    apply Summable.of_norm
    apply (hs (a m ∘ π)).congr
    intro x
    simp [R, jetSymbolPhase, Complex.norm_exp]
  have hQR (π : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1) → JetMultiIndex)
      (x : RGAnchoredPositionTuple n) : Q π m x = R π m (jetRelativePermute π x) := by
    let y := jetRelativePermute π x
    let t := x.val (π 0)
    have hx : (fun i => y.val i + t) = x.val ∘ π := by
      funext i
      exact sub_add_cancel _ _
    have hm : InfraredReciprocalMomentum
        (jetWordMomentum p (a m ∘ π) + jetQuasiMomentum (α ∘ π) (u ∘ π)) := by
      rwa [jetWordMomentum_comp, jetQuasiMomentum_permute]
    have hχ := renormalizedLatticeCharacter_eq_one_of_reciprocal hm t
    rw [jetLatticeCharacter_momentum_add] at hχ
    change F (a m ∘ π) (x.val ∘ π) * jetSymbolPhase α u x.val =
      F (a m ∘ π) y.val * jetSymbolPhase (α ∘ π) (u ∘ π) y.val
    rw [← jetSymbolPhase_permute α u x.val π, ← hx, hF, jetSymbolPhase_translate,
      mul_mul_mul_comm, hχ, mul_one]
  have hQ (π : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1) → JetMultiIndex) :
      Summable (Q π m) :=
    ((hR π m).comp_injective (jetRelativePermute π).injective).congr
      (fun x => (hQR π m x).symm)
  have hrow (m : Fin (n + 1) → JetMultiIndex) :
      (∑' x : RGAnchoredPositionTuple n,
        jetKernelOneStepAlternating F (a m) x.val * jetSymbolPhase α u x.val) =
        ((n + 1).factorial : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℂ) * ∑' x, R π m x := by
    simp only [jetKernelOneStepAlternating, mul_assoc, Finset.sum_mul, tsum_mul_left]
    change _ * (∑' x, ∑ π, (Equiv.Perm.sign π : ℂ) * Q π m x) = _
    congr 1
    rw [Summable.tsum_finsetSum (fun π _ => (hQ π m).mul_left _)]
    apply Finset.sum_congr rfl
    intro π _
    rw [tsum_mul_left]
    congr 1
    exact (tsum_congr (hQR π m)).trans ((jetRelativePermute π).tsum_eq (R π m))
  have hsum (π : Equiv.Perm (Fin (n + 1))) :
      (∑ m, (∑' x, R π m x) * jetWordMultiplier α m u) =
        coefficientRgOrderedSymbol F (α ∘ π) (u ∘ π) := by
    unfold coefficientRgOrderedSymbol
    conv_rhs => rw [← (jetOccurrencePermute (A := JetMultiIndex) π).sum_comp]
    apply Finset.sum_congr rfl
    intro m _
    change (∑' x, R π m x) * jetWordMultiplier α m u =
      (∑' x, R π m x) * jetWordMultiplier (α ∘ π) (m ∘ π) (u ∘ π)
    rw [show jetWordMultiplier (α ∘ π) (m ∘ π) (u ∘ π) = jetWordMultiplier α m u from
      Equiv.prod_comp π (fun i => jetLegMultiplier (α i) (m i) (u i))]
  change (∑ m, (∑' x : RGAnchoredPositionTuple n,
    jetKernelOneStepAlternating F (a m) x.val * jetSymbolPhase α u x.val) *
      jetWordMultiplier α m u) = _
  simp_rw [hrow]
  calc
    _ = ((n + 1).factorial : ℂ)⁻¹ * ∑ m, ∑ π,
        ((Equiv.Perm.sign π : ℂ) * ∑' x, R π m x) * jetWordMultiplier α m u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      simp only [mul_assoc, ← Finset.mul_sum, hsum]

/-- The actual masked contraction has the projected plane-wave
symbol on the closed physical carrier. The input for exchanging sums
is absolute spatial summability of the ordered rows at this datum.
(§5.4.1 [`sec:infrared-scales`].) -/
theorem JetKernel.oneStepMaskedContraction_symbol_eq_of_pinned
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ i, Even (A.words i).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (g : JetKernelOneStepPairingData p)
    {R : ℝ} (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (hu : JetPhysicalCarrier p R α u) :
    let F := jetKernelOneStepNormalizedContraction A g.value (jetKernelOneStepMaskedInput A mask K)
    (∀ a, Summable (fun x : RGAnchoredPositionTuple (n + 1) => ‖F a x.val‖)) →
    (JetKernel.oneStepMaskedContraction g A (by omega) heven mask K).symbol (n + 1) α u =
      ((n + 2).factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
          coefficientRgOrderedSymbol F (α ∘ π) (u ∘ π) := by
  intro F hs
  have ht (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) (t : ℤ × ℤ) :
      F a (fun i => x i + t) = F a x * renormalizedLatticeCharacter (jetWordMomentum p a) t := by
    let χ : JetLeg → ℂ := fun l => renormalizedLatticeCharacter
      (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t
    have hK (i : Fin r) (b : Fin (A.words i).length → JetLeg)
        (y : Fin (A.words i).length → ℤ × ℤ) :
        jetKernelOneStepMaskedInput A mask K i b (fun j => y j + t) =
          jetKernelOneStepMaskedInput A mask K i b y * ∏ j, χ (b j) := by
      rw [jetKernelOneStepMaskedInput_translate]
      simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, χ]
    change jetKernelOneStepNormalizedContraction A g.value (jetKernelOneStepMaskedInput A mask K)
      a (fun i => x i + t) = _
    unfold jetKernelOneStepNormalizedContraction
    rw [jetKernelOneStepContraction_translate A heven g.value t χ (g.translate t) (g.phase t)
      _ hK a x, ← mul_assoc]
    simp only [F, jetKernelOneStepNormalizedContraction, jetWordMomentum,
      renormalizedLatticeCharacter_sum, χ]
  have hc := hu.2
  rw [jetPhysicalMomentum_sum] at hc
  calc
    _ = coefficientRgOrderedSymbol (jetKernelOneStepAlternating F) α u := by
      unfold JetKernel.symbol coefficientRgOrderedSymbol
      simp only [JetKernel.oneStepMaskedContraction_value, jetKernelOneStepAlternatingContraction,
        F, jetSymbolPhase]
    _ = _ := coefficientRgOrderedSymbol_alternating F ht hs α u hc

end TiltedIsing.Impl.RG
