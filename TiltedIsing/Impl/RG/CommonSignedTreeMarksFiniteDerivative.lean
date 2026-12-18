-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickSignedConfiguration
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShell

import Mathlib.Tactic

/-! # Signed differentiation of the finite canonical color row

The primitive variation of a connected Wick coefficient is the sum of
one distinguished child, one selected line or one residual entry.
The internal configuration cutoff is held fixed when differentiating.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open Grassmann
open scoped BigOperators

/-- The history carries a choice of either one selected tree line or one
ordered residual matrix entry. -/
abbrev WickPrimitiveMark (l r : ℕ) := Fin l ⊕ Fin r × Fin r

/-- Evaluate one marked occurrence using the undifferentiated factors
of the same history and the signed cofactor of a residual entry. -/
@[expose] noncomputable def wickPrimitiveMarkValue {l : ℕ}
    (g dg : Fin l → ℂ) : {r : ℕ} → (A dA : Matrix (Fin r) (Fin r) ℂ) →
      WickPrimitiveMark l r → ℂ
  | _, A, _, .inl i => ((∏ e ∈ Finset.univ.erase i, g e) * dg i) * A.det
  | 0, _, _, .inr (i, _) => i.elim0
  | _ + 1, A, dA, .inr (i, j) => (∏ e, g e) * jetGramEntryMark A dA i j

/-- The finite sum over the actual distinguished occurrences is the
signed Wick derivative at fixed interpolation parameters. -/
theorem wickPrimitiveMarkValue_sum_eq_signedMarks {l r : ℕ}
    (g dg : Fin l → ℂ) (A dA : Matrix (Fin r) (Fin r) ℂ) :
    (∑ a, wickPrimitiveMarkValue g dg A dA a) = jetBBFSignedMarks g dg A dA := by
  rw [Fintype.sum_sum_type]
  cases r with
  | zero => simp [wickPrimitiveMarkValue, jetBBFSignedMarks]
  | succ r =>
    simp only [wickPrimitiveMarkValue, jetBBFSignedMarks, Fintype.sum_prod_type, add_right_inj]
    rw [Finset.sum_comm]

/-- Signed product with one child differentiated. The cumulant is
unchanged, and coincident child values still occupy separate slots. -/
@[expose] noncomputable def wickMarkedChildCoefficient
    {L X : Type*} {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K dK : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (y : Fin (q + q + n) → L × X) : ℂ :=
  let z := fun i : Fin (q + q) => y (Fin.castAdd n i)
  ∑ i : Fin s, jetKernelOneStepInputProduct a (Function.update K i (dK i)) y *
    renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)

/-- One complete configuration differentiates to the original marked
child slots and the integrated signed line and cofactor terms. -/
theorem wickComplete_hasDerivAt_child_and_covariance_marks
    {L X : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g dg : (L × X) → (L × X) → ℂ)
    (K : ℝ → (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (dK : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (y : Fin (q + q + n) → L × X)
    (hK : ∀ i l x, HasDerivAt (fun θ => K θ i l x) (dK i l x) 0) :
    let z := fun i : Fin (q + q) => y (Fin.castAdd n i)
    let G (θ : ℝ) (l m : L × X) := g l m + (θ : ℂ) * dg l m
    HasDerivAt (fun θ => jetKernelOneStepInputProduct a (K θ) y *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (G θ) z))
      (wickMarkedChildCoefficient a g (K 0) dK y +
        jetWickCompleteSignedMarks a g dg (K 0) y) 0 := by
  intro z G
  let lab (i : Fin s) (j : Fin (a.words i).length) := (y ((a.words i).get j)).1
  let pos (i : Fin s) (j : Fin (a.words i).length) := (y ((a.words i).get j)).2
  let U (θ : ℝ) := jetKernelOneStepInputProduct a (K θ) y
  let D (θ : ℝ) := renormalizedVertexCumulant a (jetKernelOneStepCovariance (G θ) z)
  have hprod (i : Fin s) :
      jetKernelOneStepInputProduct a (Function.update (K 0) i (dK i)) y =
      (∏ j ∈ Finset.univ.erase i, K 0 j (lab j) (pos j)) * dK i (lab i) (pos i) := by
    unfold jetKernelOneStepInputProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hU : HasDerivAt U
      (∑ i, jetKernelOneStepInputProduct a (Function.update (K 0) i (dK i)) y) 0 := by
    simp_rw [hprod]
    simpa only [U, jetKernelOneStepInputProduct, smul_eq_mul, lab, pos] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hK i (lab i) (pos i)))
  let one : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ :=
    fun _ _ _ => 1
  have hOne : jetKernelOneStepInputProduct a one y = 1 := by
    simp [jetKernelOneStepInputProduct, one]
  have hD : HasDerivAt D (jetWickCompleteSignedMarks a g dg one y) 0 := by
    simpa only [D, G, z, hOne, one_mul] using
      jetWickComplete_hasDerivAt_signedMarks a heven g dg one y
  have hCov : U 0 * jetWickCompleteSignedMarks a g dg one y =
      jetWickCompleteSignedMarks a g dg (K 0) y := by
    simp only [jetWickCompleteSignedMarks, hOne, one_mul, U, mul_assoc]
  have hD0 : D 0 = renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) := by
    simp only [D, G, Complex.ofReal_zero, zero_mul, add_zero]
  have h := hU.mul hD
  rw [hD0, hCov, Finset.sum_mul] at h
  exact h

/-- The actual canonical coefficient with a finite internal cutoff.
The color mask, field-factorial conversion and exterior average are
those of the full coefficient. The supplied `c` can be the original
branch sibling factorial inverse, or one in the unary channel. -/
theorem canonicalColorFinite_hasDerivAt_signedMarks
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (g dg : JetKernelOneStepPairingData p)
    (K : ℝ → Fin r → JetKernel p) (dK : Fin r → JetKernel p)
    (hK : ∀ (i : Fin r) n l x, HasDerivAt (fun θ => (K θ i).value n l x) ((dK i).value n l x) 0)
    (Z : Finset (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)))
    (l : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) (c : ℂ) :
    let M θ := jetKernelOneStepMaskedInput d.family d.mask (K θ)
    let dM := jetKernelOneStepMaskedInput d.family d.mask dK
    let c₀ := c * jetKernelOneStepDatumNormalization d.family
    HasDerivAt (fun θ : ℝ => c₀ * jetKernelOneStepAlternating (fun α y =>
      ∑ z ∈ Z, jetKernelOneStepInputProduct d.family (M θ)
        (jetKernelOneStepOccurrences z α y) * renormalizedVertexCumulant d.family
          (jetKernelOneStepCovariance (g.perturb dg (θ : ℂ)).value z)) l x)
      (c₀ * jetKernelOneStepAlternating (fun α y =>
        ∑ z ∈ Z,
          let w := jetKernelOneStepOccurrences z α y
          wickMarkedChildCoefficient d.family g.value (M 0) dM w +
            jetWickCompleteSignedMarks d.family g.value dg.value (M 0) w) l x) 0 := by
  intro M dM c₀
  letI slots : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  have hM (i : Fin r) (l : Fin (d.family.words i).length → JetLeg) (x : Fin (d.family.words i).length → ℤ × ℤ) :
      HasDerivAt (fun θ => M θ i l x) (dM i l x) 0 := by
    dsimp only [M, dM, jetKernelOneStepMaskedInput]
    split_ifs
    · exact hK i _ l x
    · exact hasDerivAt_const _ _
  apply HasDerivAt.const_mul
  unfold jetKernelOneStepAlternating
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro π _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro z _
  have heven (i : Fin r) : Even (d.family.words i).length := (d.length i).symm ▸ d.even i
  have h := wickComplete_hasDerivAt_child_and_covariance_marks
    (q := d.pairs) (n := d.external) d.family heven
    g.value dg.value M dM (jetKernelOneStepOccurrences z (l ∘ π) (x ∘ π)) hM
  have hz : (fun i : Fin (d.pairs + d.pairs) =>
      (jetKernelOneStepOccurrences z (l ∘ π) (x ∘ π)) (Fin.castAdd d.external i)) = z := by
    funext i
    exact Fin.append_left _ _ _
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
  exact congrArg (fun w => jetKernelOneStepInputProduct d.family (M θ)
    (jetKernelOneStepOccurrences z (l ∘ π) (x ∘ π)) *
      renormalizedVertexCumulant d.family
        (jetKernelOneStepCovariance (fun u v => g.value u v + (θ : ℂ) * dg.value u v) w)) hz.symm

end TiltedIsing.Impl.RG.Packet3
