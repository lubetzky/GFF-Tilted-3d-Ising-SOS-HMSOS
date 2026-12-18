-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSelection
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickAllocation
import Mathlib.Tactic

/-! # Signed Wick Taylor coefficients at fixed physical marks -/

public section

namespace TiltedIsing.Impl.RG

/-- The outgoing spatial weight under one fixed ordering of the retained
fermions and physical source labels. -/
@[expose] noncomputable def sourceRGFixedMarkOutgoingWeight {n m : ℕ}
    (κ s : ℝ) (x : Fin n → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) : ℝ :=
  Real.exp (κ * Real.sqrt (s * Metric.diam
    (Set.range (fun k => rgIntegerDisplacement (x k)) ∪
      Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1)))))

set_option backward.isDefEq.respectTransparency false in
/-- A fixed tuple controls the signed Wick coefficient summed over all fields.
Permuting the retained word does not change its derivative power or joint
spatial weight. There is no sum over physical edge positions. -/
theorem sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_fixedRows
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r m : ℕ} {E : Finset CoefficientRgEdge} (e : Fin m → E)
    (d : JetKernelOneStepColorDatum (r + 1)) (π : Equiv.Perm (Fin d.external))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) :
    let s := infraredScale D.shell j
    let ec := Subtype.val ∘ e
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin m // o k = i}
    let alloc (o : Fin m → Fin (r + 1)) :=
      (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
    ∃ labels : ∀ (o : Fin m → Fin (r + 1)) i,
      Fin (count o i) ≃ {k : Fin m // o k = i},
    let row (o : Fin m → Fin (r + 1)) :=
      sourceRGOutgoingFixedMarkColorRow D g H V w j κ d o ec (count o) (labels o) h
    (∀ o, Summable (row o)) →
    let f (u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin d.external → JetLeg × (ℤ × ℤ))) :=
      let α := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
            (fun _ => sourceRGRawAdd U (δ t)) α x (π, u.1, h)) e‖
    Summable f ∧ (∑' u, f u) ≤ ∑ o, alloc o * ∑' z, row o z := by
  classical
  intro s ec δ U count alloc
  obtain ⟨labels, hAlloc⟩ := sourceRGOutgoingWickTerm_taylorReadout_eq_allocations_of_analytic
    D g H V w j e d hAnalytic h
  refine ⟨labels, ?_⟩
  intro row hRow f
  let Occ := JetLeg × (ℤ × ℤ)
  let I := (Fin (d.pairs + d.pairs) → Occ) × (Fin d.external → Occ)
  let reindex : I ≃ (Fin (d.pairs + d.pairs + d.external) → Occ) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr π.symm (Equiv.refl _))).trans
      (Fin.appendEquiv _ _)
  have hReindex (u : I) : reindex u =
      jetKernelOneStepOccurrences (q := d.pairs) u.1
        ((fun k => (u.2 k).1) ∘ π) ((fun k => (u.2 k).2) ∘ π) := by
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro l
      simp [reindex, jetKernelOneStepOccurrences]
      rfl
    · intro l
      simp [reindex, jetKernelOneStepOccurrences]
      rfl
  let major (u : I) := ∑ o, alloc o * row o (reindex u)
  have hMajor : Summable major := summable_sum fun o _ =>
    ((reindex.summable_iff.mpr (hRow o)).mul_left (alloc o))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hNonneg (u : I) : 0 ≤ f u := by unfold f sourceRGFixedMarkOutgoingWeight; positivity
  have hle (u : I) : f u ≤ major u := by
    let α : Fin d.external → JetLeg := fun k => (u.2 k).1
    let x : Fin d.external → ℤ × ℤ := fun k => (u.2 k).2
    let X := jetKernelOneStepOccurrences (q := d.pairs) u.1 (α ∘ π) (x ∘ π)
    let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value u.1
    let b := jetKernelOneStepDatumNormalization d.family *
      renormalizedVertexBBFChannel d.family C h.1.val h.2.val
    let K (o : Fin m → Fin (r + 1)) (i : Fin (r + 1))
        (a : Fin (d.family.words i).length → JetLeg) (v : Fin (d.family.words i).length → ℤ × ℤ) :=
      sourceRGMixedRunningChild D g H V w j (d.mask i) a v (fun k => ec (labels o i k).val)
    let P (o : Fin m → Fin (r + 1)) :=
      ∏ i, ((count o i).factorial : ℂ) * K o i
        (fun k => (X ((d.family.words i).get k)).1)
        (fun k => (X ((d.family.words i).get k)).2)
    let T := (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec
    let a := (d.external.factorial : ℝ)⁻¹
    let c := (m.factorial : ℝ)⁻¹
    have hT : 0 ≤ T := by unfold T sourceRGFixedMarkOutgoingWeight; positivity
    change T * ‖coefficientRgSourceTaylorReadout _ e‖ ≤ _
    rw [hAlloc α x π u.1]
    change T * ‖((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
      ((m.factorial : ℂ)⁻¹ * b * ∑ o, P o)‖ ≤ _
    simp only [norm_mul, norm_inv, Complex.norm_natCast, firstTree_unitSign_norm, mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ c * ‖b‖))
      (by positivity : 0 ≤ a)) hT).trans_eq ?_
    have hExt (k : Fin d.external) : X (sourceRetainedBlock d.pairs d.external k) = u.2 (π k) := by
      simp [X, jetKernelOneStepOccurrences, sourceRetainedBlock, α, x]
    have hIn (k : Fin (d.pairs + d.pairs)) : X (Fin.castAdd d.external k) = u.1 k := by
      simp [X, jetKernelOneStepOccurrences]
    have hRange : Set.range (fun k => rgIntegerDisplacement (x (π k))) =
        Set.range (fun k => rgIntegerDisplacement (x k)) :=
      π.surjective.range_comp (fun k => rgIntegerDisplacement (x k))
    simp only [major, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only [row, sourceRGOutgoingFixedMarkColorRow]
    rw [hReindex u]
    change _ = alloc o * ((s ^ 2) ^ r *
      sourceRGFixedMarkOutgoingWeight κ s (fun k => (X (sourceRetainedBlock d.pairs d.external k)).2) ec *
      (‖jetKernelOneStepDatumNormalization d.family *
        ((s : ℂ) ^ jetWordOrder (fun k => (X (sourceRetainedBlock d.pairs d.external k)).1) *
          (jetKernelOneStepInputProduct d.family (K o) X *
            renormalizedVertexBBFChannel d.family
              (jetKernelOneStepCovariance (sourceRGPairing D g j).value
                (fun k => X (Fin.castAdd d.external k))) h.1.val h.2.val))‖ /
        (d.external.factorial : ℝ)))
    simp only [hExt, hIn, sourceRGFixedMarkOutgoingWeight]
    have hOrder : jetWordOrder (fun k => (u.2 (π k)).1) = jetWordOrder α :=
      jetWordOrder_comp α π
    rw [hOrder]
    change _ = _ * (_ * Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range (fun k => rgIntegerDisplacement (x (π k))) ∪ _))) * _)
    rw [hRange]
    simp only [T, P, K, X, b, a, c, C, alloc, sourceRGFixedMarkOutgoingWeight,
      norm_mul, norm_prod, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, jetKernelOneStepInputProduct, Finset.prod_mul_distrib,
      div_eq_mul_inv]
    ring
  have hSum : Summable f := hMajor.of_nonneg_of_le hNonneg hle
  refine ⟨hSum, (hSum.tsum_le_tsum hle hMajor).trans_eq ?_⟩
  change (∑' u, ∑ o, alloc o * (row o ∘ reindex) u) = _
  rw [Summable.tsum_finsetSum (fun o _ => (reindex.summable_iff.mpr (hRow o)).mul_left (alloc o))]
  apply Finset.sum_congr rfl
  intro o _
  rw [tsum_mul_left]
  exact congrArg (alloc o * ·) (reindex.tsum_eq (row o))

end TiltedIsing.Impl.RG

end
