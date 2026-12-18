-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingMarkedAllocations
import Mathlib.Tactic

/-! # Allocating the logarithmic sources in the actual outgoing Wick term -/

public section

namespace TiltedIsing.Impl.RG

/-- The Wick terms of the sourced mixed input are analytic on any ball
on which the incoming coordinates have power series. In particular
the same ball works for all internal coordinates of the datum. -/
theorem sourceRGOutgoingWickTerm_analyticOnNhd_of_running
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} {R : ℝ}
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (u : SourceRGOutgoingWickIndex d) :
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    (∀ n a y, AnalyticOnNhd ℂ (fun A => δ A n a y) (Metric.ball 0 R)) →
    AnalyticOnNhd ℂ (fun A => sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
      (fun _ => sourceRGRawAdd U (δ A)) α x u) (Metric.ball 0 R) := by
  intro δ U hδ A hA
  rcases u with ⟨π, z, h⟩
  simp only [sourceRGOutgoingWickTerm, jetKernelOneStepInputProduct]
  refine analyticAt_const.fun_mul (analyticAt_const.fun_mul (AnalyticAt.fun_mul ?_ analyticAt_const))
  apply Finset.analyticAt_fun_prod
  intro i _
  simp only [sourceRGRawMaskedInput, sourceRGRawAdd]
  split_ifs
  · exact analyticAt_const.fun_add (hδ _ _ _ A hA)
  · exact analyticAt_const

/-- At Taylor order zero the raw Wick term is exactly its sampled
ordinary term. This uses the vanishing initial source difference and
the same prescribed history through the entire prefix. -/
theorem sourceRGOutgoingWickTerm_taylorReadout_zero
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (e : Fin 0 → E)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (u : SourceRGOutgoingWickIndex d) :
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    coefficientRgSourceTaylorReadout
      (fun A => sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
        (fun _ => sourceRGRawAdd U (δ A)) α x u) e =
      sourceRGOutgoingWickTerm (sourceRGPairing D g j) d (fun _ => U) α x u := by
  intro δ U
  have hδ : δ 0 = fun _ _ _ => 0 :=
    sourceRGSourceFieldDifference_zero D g H V _ (coefficientRgFirstStepSourceField_zero w _ E) j
  have hU : sourceRGRawAdd U (δ 0) = U := by
    funext n a y
    rw [hδ, sourceRGRawAdd]
    exact add_zero _
  simp only [coefficientRgSourceTaylorReadout, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedFDeriv_zero_apply, one_mul, hU]

set_option backward.isDefEq.respectTransparency false in
/-- The signed Taylor coefficients of the mixed Wick term are the
sum over source allocations. The empty allocation is exactly the
ordinary sampled row. Positive orders distribute over the marked
children and the retained permutation acts on their external word. -/
theorem sourceRGOutgoingWickTerm_taylorReadout_eq_allocations_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} {m r : ℕ} (e : Fin m → E)
    (d : JetKernelOneStepColorDatum (r + 1))
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) :
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let G := sourceRGPairing D g j
    ∀ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
    ∃ labels : ∀ (owner : Fin m → Fin (r + 1)) i,
      Fin (Fintype.card {l : Fin m // owner l = i}) ≃ {l : Fin m // owner l = i},
    ∀ (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
      (π : Equiv.Perm (Fin d.external)) (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)),
      let X := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
      let C := jetKernelOneStepCovariance G.value z
      let B := jetKernelOneStepDatumNormalization d.family *
        renormalizedVertexBBFChannel d.family C h.1.val h.2.val
      coefficientRgSourceTaylorReadout
        (fun A => sourceRGOutgoingWickTerm G d (fun _ => sourceRGRawAdd U (δ A)) α x (π, z, h)) e =
        ((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
          ((m.factorial : ℂ)⁻¹ * B * ∑ owner, ∏ i,
            ((Fintype.card {l : Fin m // owner l = i}).factorial : ℂ) *
              sourceRGMixedRunningChild D g H V w j (d.mask i)
                (fun l => (X ((d.family.words i).get l)).1) (fun l => (X ((d.family.words i).get l)).2)
                (fun l => (e (labels owner i l).val).val)) := by
  classical
  intro δ U G h
  by_cases hm₀ : m = 0
  · subst m
    let labels (owner : Fin 0 → Fin (r + 1)) (i : Fin (r + 1)) :=
      (Fintype.equivFin {l : Fin 0 // owner l = i}).symm
    refine ⟨labels, ?_⟩
    intro α x π z X C B
    rw [sourceRGOutgoingWickTerm_taylorReadout_zero D g H V w j e d α x (π, z, h)]
    have hc (owner : Fin 0 → Fin (r + 1)) (i : Fin (r + 1)) :
        Fintype.card {l : Fin 0 // owner l = i} = 0 :=
      Fintype.card_eq_zero_iff.mpr inferInstance
    have hprod (owner : Fin 0 → Fin (r + 1)) :
        (∏ i, ((Fintype.card {l : Fin 0 // owner l = i}).factorial : ℂ) *
          sourceRGMixedRunningChild D g H V w j (d.mask i)
            (fun l => (X ((d.family.words i).get l)).1) (fun l => (X ((d.family.words i).get l)).2)
            (fun l => (e (labels owner i l).val).val)) =
        jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask (fun _ => U)) X := by
      unfold jetKernelOneStepInputProduct
      apply Finset.prod_congr rfl
      intro i _
      rw [show ((Fintype.card {l : Fin 0 // owner l = i}).factorial : ℂ) = 1 by
        simp only [hc, Nat.factorial_zero, Nat.cast_one]]
      simp only [one_mul, sourceRGMixedRunningChild, hc owner i, ite_true, sourceRGRawMaskedInput, U]
    simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_mul]
    dsimp only [sourceRGOutgoingWickTerm, X, C, B]
    ring
  have hm := Nat.pos_of_ne_zero hm₀
  obtain ⟨count, labels, hAlign⟩ := sourceRGOutgoingRow_markedTaylorSum_eq_allocations_of_analytic
    D g H V w j (q := d.pairs) (n := d.external) d.family d.mask h hm e hAnalytic
  have hCount : count = fun owner i => Fintype.card {l : Fin m // owner l = i} := by
    funext owner i
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels owner i)
  subst count
  refine ⟨labels, ?_⟩
  intro α x π z X C B
  let S := Finset.univ.filter (Finset.Nonempty : Finset (Fin (r + 1)) → Prop)
  let K (M : Finset (Fin (r + 1))) (A : CoefficientRgFiniteSource E) :=
    fun i => if i ∈ M then δ A else U
  let row (M : Finset (Fin (r + 1))) (A : CoefficientRgFiniteSource E) :=
    B * jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask (K M A)) X
  let ordinary : ℂ :=
    B * jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask (fun _ => U)) X
  let scalar := (d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
  have hf : (fun A => sourceRGOutgoingWickTerm G d (fun _ => sourceRGRawAdd U (δ A)) α x (π, z, h)) =
      fun A => scalar • (ordinary + ∑ M ∈ S, row M A) := by
    funext A
    have he := sourceRGOutgoingRow_sub_eq_markedSum d.family d.mask X B U (δ A)
    dsimp only [sourceRGOutgoingWickTerm, scalar, smul_eq_mul, X, C, B, ordinary, row, S, K] at he ⊢
    have hh := (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
    rw [← hh]
    ring
  have ha (M : Finset (Fin (r + 1))) : AnalyticAt ℂ (row M) 0 := by
    dsimp only [row, jetKernelOneStepInputProduct]
    refine analyticAt_const.fun_mul ?_
    apply Finset.analyticAt_fun_prod
    intro i _
    simp only [sourceRGRawMaskedInput, K]
    split_ifs
    · exact hAnalytic _ _ _
    · exact analyticAt_const
    · exact analyticAt_const
  let marked (A : CoefficientRgFiniteSource E) := ∑ M ∈ S, row M A
  have hs : AnalyticAt ℂ marked 0 := Finset.analyticAt_fun_sum S fun M _ => ha M
  have hc : ContDiffAt ℂ m (fun _ : CoefficientRgFiniteSource E => ordinary) 0 :=
    contDiffAt_const
  have hn : m ≠ 0 := Nat.ne_of_gt hm
  have he : coefficientRgSourceTaylorReadout
      (fun A => sourceRGOutgoingWickTerm G d (fun _ => sourceRGRawAdd U (δ A)) α x (π, z, h)) e =
      scalar * ∑ M ∈ S, coefficientRgSourceTaylorReadout (row M) e := by
    rw [hf]
    unfold coefficientRgSourceTaylorReadout
    have hadd : iteratedFDeriv ℂ m (fun A => ordinary + marked A) 0 =
        iteratedFDeriv ℂ m (fun _ : CoefficientRgFiniteSource E => ordinary) 0 +
          iteratedFDeriv ℂ m marked 0 :=
      iteratedFDeriv_add_apply hc hs.contDiffAt
    have hsum : iteratedFDeriv ℂ m marked 0 = ∑ M ∈ S, iteratedFDeriv ℂ m (row M) 0 :=
      iteratedFDeriv_fun_sum_apply (fun M _ => (ha M).contDiffAt)
    change _ * iteratedFDeriv ℂ m (fun A => scalar • (ordinary + marked A)) 0 _ = _
    rw [iteratedFDeriv_const_smul_apply' (analyticAt_const.fun_add hs).contDiffAt,
      hadd, iteratedFDeriv_const_of_ne hn, hsum]
    simp only [Pi.zero_apply, zero_add, smul_apply, smul_eq_mul, sum_apply, ← Finset.mul_sum]
    ring
  rw [he]
  apply congrArg (scalar * ·)
  have hProj : (fun k => X (Fin.castAdd d.external k)) = z := by
    funext k
    simp [X, jetKernelOneStepOccurrences]
  have hInternal := hAlign X
  dsimp only at hInternal
  rw [hProj] at hInternal
  exact hInternal

end TiltedIsing.Impl.RG

end
