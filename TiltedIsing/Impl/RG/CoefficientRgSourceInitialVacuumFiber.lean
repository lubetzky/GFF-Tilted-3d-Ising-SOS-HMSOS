-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
import Mathlib.Tactic

/-! # The first running vacuum at fixed child degrees -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

/-- The fixed-degree sum of the actual vacuum Taylor rows uses the
ordinary degree masses, with color entropy paid only at the marked
children. The tree count pays the branching factorial and the labelled
allocation weights keep their Taylor factorials
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem movingFirstStepVacuumTaylorFiber_sum_le_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M₀ sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (r : ℕ) (degree : Fin (r + 1) → ℕ)
    (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E) :
    let s := infraredScale D.shell 0
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    let U := sourceRGSampledSourceFreeInput D shells H V 0
    let f (i : Fin (r + 1)) := degree i + 2
    let q := (∑ i, f i) / 2
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
    let count (o : S) (i : Fin (r + 1)) := Fintype.card {j : Fin m // o.val j = i}
    let N (o : S) (i : Fin (r + 1)) :=
      if i ∈ M.val then (2 : ℝ) ^ (f i) *
        (sourceRGInitialMarkedChildBudget c ρm B (f i) (count o i) / (f i).factorial)
      else (U.degreeNorm κ s (degree i)).toReal
    (∑ d : {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree}, ∑' z,
      ((s ^ 2) ^ r *
        Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (fun j => (e j).val)))) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) 0 A ⟨r, d.val, M, z⟩) e‖) ≤
      ((Cgram * s) ^ (q - r) *
        ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
        ∏ i, (4 : ℝ) ^ (f i)) *
      ∑ o : S, ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) * ∏ i, N o i := by
  intro s w U f q S count N
  let I := {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree}
  let A := (Cgram * s) ^ (q - r) *
    ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
    ∏ i, (4 : ℝ) ^ (f i)
  let alloc (o : S) := (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
  let marked (o : S) (i : Fin (r + 1)) :=
    sourceRGInitialMarkedChildBudget c ρm B (f i) (count o i) / (f i).factorial
  let mixed (d : I) (o : S) (i : Fin (r + 1)) :=
    if i ∈ M.val then marked o i else
      (U.maskedDegreeNorm κ s (d.val.degree i)
        (fun α => d.val.mask i (fun j => α (Fin.cast (d.val.length i) j)))).toReal
  have hs := G.scale_pos
  have hCg := G.gram_pos
  have hCi := G.line_pos
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have halloc (o : S) : 0 ≤ alloc o := by dsimp only [alloc]; positivity
  have hm (o : S) (i : Fin (r + 1)) : 0 ≤ marked o i := by
    dsimp only [marked]
    exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hc (d : I) (o : S) (i : Fin (r + 1)) : 0 ≤ mixed d o i := by
    dsimp only [mixed]
    split_ifs
    · exact hm o i
    · exact ENNReal.toReal_nonneg
  calc
    _ ≤ ∑ d : I, ∑ o : S, A * (alloc o * ∏ i, mixed d o i) := by
      apply Finset.sum_le_sum
      intro d _
      have hDegree (i) : (d.val.family.words i).length = f i := by
        rw [d.val.length, d.property]
      let qd := firstTreeRoleCount (jetKernelOneStepInputRole d.val.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.val.color i j))) .fastBlack
      have hq :
          firstTreeRoleCount (jetKernelOneStepInputRole d.val.selection
            (fun i j => jetKernelOneStepColorRepresentative (d.val.color i j))) .fastBlack = q := by
        change qd = q
        have hh : (∑ i, (d.val.degree i + 2)) = qd + qd := d.val.sum_degree_eq
        rw [d.property] at hh
        change (∑ i, f i) = _ at hh
        dsimp only [q]
        omega
      let Hist := JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex
      have hLength (h : Hist) : h.1.val.toList.length = r := by
        have hh := wickSpanningTrees_card h.1.property
        rw [Finset.length_toList]
        rw [Fintype.card_fin] at hh
        omega
      have hN (o : S) (i : Fin (r + 1)) :
          Fintype.card {j : Fin m // o.val j = i} = 0 ↔ i ∉ M.val := by
        rw [Fintype.card_eq_zero_iff]
        constructor
        · intro he hi
          obtain ⟨j, hj⟩ := ((Finset.mem_filter.mp o.property).2 i).mp hi
          exact he.false ⟨j, hj⟩
        · intro hi
          exact ⟨fun j => hi (((Finset.mem_filter.mp o.property).2 i).mpr ⟨j.val, j.property⟩)⟩
      have hd := (movingFirstStepVacuumTaylorRow_sum_le_of_budgets Q Kf L₀ M₀ sites y
        a₀ c ρm hρm B hB hMarked D shells H V hρ G hpoint hs₁ hScale hU r d.val M rootMark e).2
      dsimp only at hd
      refine hd.trans (Finset.sum_le_sum fun o _ => ?_)
      simp_rw [hDegree, hN o, ite_not, hLength, hq]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hHist : (Fintype.card Hist : ℝ) ≤ ((r + 1).factorial : ℝ) * ∏ i, (4 : ℝ) ^ f i := by
        have hh := sourceRGVacuumHistories_card_le d.val
        rw [Nat.card_eq_fintype_card] at hh
        have hprod : (∏ i, (4 : ℕ) ^ (d.val.degree i + 2)) = ∏ i, (4 : ℕ) ^ f i :=
          congrArg (fun deg : Fin (r + 1) → ℕ => ∏ i, (4 : ℕ) ^ (deg i + 2)) d.property
        exact_mod_cast hh.trans_eq (congrArg (((r + 1).factorial) * ·) hprod)
      have hweight : 0 ≤
          (Cgram * s) ^ (q - r) *
            ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
            ∏ i, mixed d o i := by
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hc d o i)
      have hfct : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [← div_div]
      change (alloc o / ((r + 1).factorial : ℝ)) * _ ≤ _
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hHist hweight)
        (div_nonneg (halloc o) (Nat.cast_nonneg _))).trans_eq ?_
      dsimp only [A]
      field_simp
    _ = A * ∑ o : S, alloc o * ∑ d : I, ∏ i, mixed d o i := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, ← mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply Finset.sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left _ (halloc o)
      exact sourceRGVacuumDegreeFiber_mixedColorMass_le degree U hU hρ hs M.val (marked o)
        (fun i _ => hm o i)

end TiltedIsing.Impl.RG

end
