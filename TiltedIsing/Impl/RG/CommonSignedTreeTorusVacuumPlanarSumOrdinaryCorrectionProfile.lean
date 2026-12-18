-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOrdinaryCountedTotal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedCorrectedLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionCountedSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSelf
import Mathlib.Tactic

/-! # Quantitative ordinary mass of the expanded cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- The normalized ordinary input degree in the original engineering units. -/
private noncomputable def vacuumPlanarOrdinaryDegree
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (κ ρ s : ℝ) (d : ℕ) : ℝ :=
  (s^2)⁻¹ * ρ^(d+2) * (Real.sqrt s)^(d+2) * (V.degreeNorm κ s d).toReal

private theorem vacuumPlanar_ordinaryDegree_mass {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (κ : ℝ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) :
    Summable (vacuumPlanarOrdinaryDegree V κ ρ s) ∧
      (∑' d, vacuumPlanarOrdinaryDegree V κ ρ s d) = (V.normAt κ ρ s).toReal := by
  let W (n : ℕ) := ENNReal.ofReal (ρ ^ (n+2) * s ^ ((n+2 : ℝ)/2-2)) * V.degreeNorm κ s n
  have hW : (∑' n, W n) ≠ ⊤ := hV.ne
  have hEq (n : ℕ) : (W n).toReal = vacuumPlanarOrdinaryDegree V κ ρ s n := by
    unfold W vacuumPlanarOrdinaryDegree
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      initialOutgoingEngineering_eq (n+2) hs]
    push_cast
    rfl
  exact ⟨(ENNReal.summable_toReal hW).congr hEq,
    (tsum_congr (fun n => (hEq n).symm)).trans
      (ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hW (ENNReal.le_tsum n))).symm⟩

private theorem vacuumPlanar_correctionOrdinaryRetained_le
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    {r : ℕ} (degree : Fin (r+1) → ℕ)
    (retained : {e // e ∈ jetKernelOneStepRetainedBox degree}) :
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    let A := vacuumPlanarOrdinaryDegree V κ ρ s
    let typ : Fin 0 → Fin 3 := fun j => j.elim0
    physicalUVCorrectionRetainedMass O V w κ ρ degree retained.val typ ≤
      (4 * ratio ^ r / ((r+1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained.val i)) : ℝ) *
        (∏ i, ((degree i + 2).choose (retained.val i) : ℝ) * a ^ retained.val i *
          τ ^ (degree i + 2 - retained.val i)) *
        ∏ i, A (degree i) := by
  intro s a τ ratio A typ
  have h := vacuumPlanar_correctionRetainedMass_le_of_unsignedOuterBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU degree retained typ
  simpa only [Finset.piAntidiag_zero, Finset.sum_singleton, Pi.zero_apply, ite_true,
    A, vacuumPlanarOrdinaryDegree] using h

private theorem vacuumPlanar_correctionOrdinaryBranchingProfile_le
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (r : ℕ) (d : Fin (r+2) → ℕ) :
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    let A := vacuumPlanarOrdinaryDegree V κ ρ s
    let typ : Fin 0 → Fin 3 := fun j => j.elim0
    (∑ e ∈ jetKernelOneStepRetainedBox d,
      physicalUVCorrectionRetainedMass O V w κ ρ d e typ) ≤
      jetKernelOneStepCountedBranching (fun i => d i+2) a τ ratio * ∏ i, A (d i) := by
  intro s a τ ratio A typ
  let C (e : Fin (r+2) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)
  let g := 4 * ratio^(r+1) / ((r+2).factorial : ℝ)
  calc
    _ ≤ ∑ e ∈ jetKernelOneStepRetainedBox d, (g * C e) * ∏ i, A (d i) := by
      apply Finset.sum_le_sum
      intro e he
      have h := vacuumPlanar_correctionOrdinaryRetained_le O V w hw a₀ c ρm hρm B hB
        hMarked hρ G hpoint hScale hs₁ hU d ⟨e,he⟩
      exact h.trans_eq (by dsimp only [g, C, A, s]; ring)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      unfold jetKernelOneStepCountedBranching
      have h : r+2-1 = r+1 := by omega
      rw [h]
      rfl

private theorem vacuumPlanar_correctionOrdinaryUnaryProfile_le
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (f : ℕ) :
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let A := vacuumPlanarOrdinaryDegree V κ ρ s
    let typ : Fin 0 → Fin 3 := fun j => j.elim0
    (∑ k ∈ Finset.range (f+1), physicalUVCorrectionRetainedMass O V w κ ρ
      (fun _ : Fin 1 => f) (fun _ => f-k) typ) ≤ jetKernelOneStepCountedSelf f a τ * A f := by
  intro s a τ A typ
  have hs := G.scale_pos
  have hτ := G.gram_pos
  have hA : 0 ≤ A f := by unfold A vacuumPlanarOrdinaryDegree; positivity
  have hbound (k : ℕ) (hk : k ∈ Finset.range (f+1)) :
      physicalUVCorrectionRetainedMass O V w κ ρ (fun _ : Fin 1 => f) (fun _ => f-k) typ ≤
        4 * (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) * A f := by
    let d : Fin 1 → ℕ := fun _ => f
    let e : {e // e ∈ jetKernelOneStepRetainedBox d} := ⟨fun _ => f - k, by
      apply Fintype.mem_piFinset.mpr
      intro i
      exact Finset.mem_range.mpr (show f - k < f + 2 + 1 by omega)⟩
    have hk' : k ≤ f := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have he : f + 2 - (f - k) = k + 2 := by omega
    have hchoose : (f+2).choose (f-k) = (f+2).choose (k+2) := by
      rw [← he]
      exact (Nat.choose_symm (by omega)).symm
    let T := (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => k+2)) : ℝ)
    have hT : T ≤ 1 := by
      dsimp only [T]
      exact_mod_cast jetKernelOneStep_single_assignment_count (fun _ : Fin 1 => k+2)
    have h := vacuumPlanar_correctionOrdinaryRetained_le O V w hw a₀ c ρm hρm B hB
      hMarked hρ G hpoint hScale hs₁ hU d e
    have hh : physicalUVCorrectionRetainedMass O V w κ ρ d e.val typ ≤
        4 * T * (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) * A f := by
      change _ ≤ (4 * (Cint/Cgram)^(0 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f+2-(f-k))) : ℝ) *
        (∏ _ : Fin 1, ((f+2).choose (f-k) : ℝ) * a^(f-k) * τ^(f+2-(f-k))) *
        ∏ _ : Fin 1, A f at h
      simpa only [T, he, hchoose, Fin.prod_univ_one, pow_zero, mul_one,
        Nat.factorial_one, Nat.cast_one, div_one] using h
    refine hh.trans ?_
    have hF : 0 ≤ (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) := by
      dsimp only [a, τ]
      positivity
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 4)) hF)
      hA).trans_eq (by rw [mul_one])
  refine (Finset.sum_le_sum fun k hk => hbound k hk).trans_eq ?_
  unfold jetKernelOneStepCountedSelf
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- The total ordinary branching correction mass before cancellation
is controlled by the selected input engineering norm. -/
theorem vacuumPlanar_ordinaryAllocatedBranching_total_le_of_outerBudgets
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
:
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    let S := (V.normAt κ ρ s).toReal
    let t := ratio * S / 2
    let typ : Fin 0 → Fin 3 := fun j => j.elim0
    let row (i : Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) :=
      vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.2 typ
    a + 4*τ ≤ 1 → t < 1 → Summable row ∧ (∑' i, row i) ≤ 2*S*t/(1-t) := by
  intro s a τ ratio S t typ row hreserve ht
  let A := vacuumPlanarOrdinaryDegree V κ ρ s
  let C (u : Σ r : ℕ, Fin (r+2) → ℕ) :=
    jetKernelOneStepCountedBranching (fun i => u.2 i+2) a τ ratio * ∏ i, A (u.2 i)
  have hA (n) : 0 ≤ A n := by
    unfold A vacuumPlanarOrdinaryDegree
    have hs := G.scale_pos
    positivity
  obtain ⟨hAs,hAT⟩ := vacuumPlanar_ordinaryDegree_mass V κ hρ.le G.scale_pos hU
  have ht' : ratio * (∑' n, A n) / 2 < 1 := by rw [show (∑' n, A n) = S from hAT]; exact ht
  have hc := vacuumPlanar_ordinaryBranchingCount_total_le A hA hAs
    (a := a) (τ := τ) (ratio := ratio) (by unfold a; positivity)
    (by unfold τ; have h := G.gram_pos; positivity)
    (by unfold ratio; exact div_nonneg G.line_pos.le G.gram_pos.le) hreserve ht'
  have hC : Summable C ∧ (∑' u, C u) ≤ 2*S*t/(1-t) := by
    refine ⟨hc.1,?_⟩
    have hAT' : (∑' n, A n) = S := hAT
    simpa only [hAT', t] using hc.2
  let e := Equiv.sigmaCongrRight (fun r => correctionBranchingDatumEquiv r)
  let R (i : Σ r : ℕ, Σ d, CorrectionDatumProfile r d) := row (e.symm i)
  let q : (Σ r : ℕ, Σ d, CorrectionDatumProfile r d) ≃
      Σ u : (Σ r : ℕ, Fin (r+2) → ℕ), CorrectionDatumProfile u.1 u.2 :=
    (Equiv.sigmaAssoc CorrectionDatumProfile).symm
  let F (u : Σ r : ℕ, Fin (r+2) → ℕ) :=
    ∑ v : CorrectionDatumProfile u.1 u.2, row ⟨u.1,(correctionBranchingDatumEquiv u.1).symm ⟨u.2,v⟩⟩
  have hs := G.scale_pos
  have hnn (i) : 0 ≤ row i :=
    vacuumPlanarExpandedAllocatedDatumMass_nonneg O V w κ hρ.le i.2 typ
  have hF (u) : F u ≤ C u := by
    rcases u with ⟨r,d⟩
    unfold F
    rw [Fintype.sum_sigma]
    apply le_trans _ (vacuumPlanar_correctionOrdinaryBranchingProfile_le
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU r d)
    rw [← Finset.sum_coe_sort (jetKernelOneStepRetainedBox d)
      (fun v => physicalUVCorrectionRetainedMass O V w κ ρ d v typ)]
    apply Finset.sum_le_sum
    intro v _
    rw [Fintype.sum_sigma]
    exact vacuumPlanar_expandedAllocatedDatumMass_sum_le_of_outerBudgets O V w hw
      a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d v.val typ
  have hf := hC.1.of_nonneg_of_le (fun u => Finset.sum_nonneg fun _ _ => hnn _) hF
  have hReg : Summable (R ∘ q.symm) := by
    apply (summable_sigma_of_nonneg (fun i => hnn (e.symm (q.symm i)))).mpr
    refine ⟨fun _ => Summable.of_finite, hf.congr fun u => ?_⟩
    rw [tsum_fintype]
    rfl
  have hS : Summable row := by
    have hR : Summable R := q.symm.summable_iff.mp hReg
    exact e.symm.summable_iff.mp hR
  refine ⟨hS,?_⟩
  calc
    _ = ∑' j, (R ∘ q.symm) j := ((e.trans q).symm.tsum_eq row).symm
    _ = ∑' u, F u := by
      rw [hReg.tsum_sigma]
      exact tsum_congr (fun u => by rw [tsum_fintype]; rfl)
    _ ≤ ∑' u, C u := hf.tsum_le_tsum hF hC.1
    _ ≤ _ := hC.2

/-- The ordinary unary correction spends two contracted field slots
and retains the whole family of selections. -/
theorem vacuumPlanar_ordinaryAllocatedUnary_total_le_of_outerBudgets
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
:
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let S := (V.normAt κ ρ s).toReal
    let typ : Fin 0 → Fin 3 := fun j => j.elim0
    let row (i : JetKernelOneStepCanonicalSelfIndex) :=
      vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.datum typ
    a + τ ≤ 4/5 →
    Summable row ∧ (∑' i, row i) ≤ 4 * jetKernelOneStepSelfConstant * τ^2 * S := by
  intro s a τ S typ row hreserve
  let A := vacuumPlanarOrdinaryDegree V κ ρ s
  let C (f : ℕ) := jetKernelOneStepCountedSelf f a τ * A f
  have hA (n) : 0 ≤ A n := by
    unfold A vacuumPlanarOrdinaryDegree
    have hs := G.scale_pos
    positivity
  obtain ⟨hAs,hAT⟩ := vacuumPlanar_ordinaryDegree_mass V κ hρ.le G.scale_pos hU
  have hC := jetKernelOneStep_counted_self_norm a τ (by unfold a; positivity)
    (by unfold τ; have h := G.gram_pos; positivity) hreserve A hA hAs
  let F (f : ℕ) := ∑ v : SelfFiber f, row ⟨f,v⟩
  have hnn (i) : 0 ≤ row i :=
    vacuumPlanarExpandedAllocatedDatumMass_nonneg O V w κ hρ.le i.datum typ
  have hF (f) : F f ≤ C f := by
    unfold F
    rw [Fintype.sum_sigma]
    apply le_trans _ (vacuumPlanar_correctionOrdinaryUnaryProfile_le
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU f)
    rw [← Finset.sum_coe_sort (Finset.range (f+1))
      (fun v => physicalUVCorrectionRetainedMass O V w κ ρ
        (fun _ : Fin 1 => f) (fun _ => f-v) typ)]
    apply Finset.sum_le_sum
    intro v _
    rw [Fintype.sum_sigma]
    exact vacuumPlanar_expandedAllocatedDatumMass_sum_le_of_outerBudgets O V w hw
      a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU (fun _ : Fin 1 => f) (fun _ => f-v.val) typ
  have hf := hC.1.of_nonneg_of_le (fun f => Finset.sum_nonneg fun _ _ => hnn _) hF
  have hR : Summable row := (summable_sigma_of_nonneg hnn).mpr
    ⟨fun _ => Summable.of_finite, hf.congr fun f => (tsum_fintype _).symm⟩
  refine ⟨hR,?_⟩
  calc
    _ = ∑' f, ∑' v : SelfFiber f, row ⟨f,v⟩ := hR.tsum_sigma
    _ = ∑' f, F f := tsum_congr (fun f => tsum_fintype _)
    _ ≤ ∑' f, C f := hf.tsum_le_tsum hF hC.1
    _ ≤ _ := hC.2.trans_eq (congrArg (_ * ·) hAT)

private theorem vacuumPlanar_ordinaryCorrectionCarry_total_le
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
:
    let s := infraredScale O.shell 0
    let typ : Fin 0 → Fin 3 := fun j => j.elim0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    (∑' z, correctionSectorRow U typ κ ρ (s/2) z) ≤ 4 * (V.normAt κ ρ s).toReal := by
  intro s typ U
  let A := vacuumPlanarOrdinaryDegree V κ ρ s
  have hs := G.scale_pos
  have hhalf : 0 ≤ s/2 := by positivity
  obtain ⟨hA,hAT⟩ := vacuumPlanar_ordinaryDegree_mass V κ hρ.le hs hU
  let row (n : ℕ) (z : CorrectionPositiveWord n 0) := correctionSectorRow U typ κ ρ (s/2) ⟨n,z⟩
  have hCarry : Summable (correctionSectorRow U typ κ ρ (s/2)) :=
    vacuumPlanar_correctionCarry_ordinary_summable O V w a₀ c ρm hρm
      B hB hMarked G.kappa_nonneg hρ hs₁ hScale hU typ
  have hle (n) : (∑' z, row n z) ≤ 4 * A n := by
    let M := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
    let C := 4 * ((s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2))
    have hb := vacuumPlanar_correctionCarry_ordinaryDegree_le O V w a₀ c
      ρm hρm B hB hMarked G.kappa_nonneg hρ hs₁ hScale hU typ n
    have hl : ∀ z, row n z ≤ C * M z := correctionSector_half_le U typ G.kappa_nonneg hρ.le hs
    refine ((hCarry.sigma_factor n).tsum_le_tsum hl (hb.1.mul_left C)).trans ?_
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hb.2 (by unfold C; positivity)).trans_eq
      (by unfold C A vacuumPlanarOrdinaryDegree; ring)
  have hmaj : Summable (fun n => 4 * A n) := hA.mul_left _
  have hc (n) : 0 ≤ ∑' z, row n z := tsum_nonneg (fun z =>
    correctionSector_nonneg U typ κ hρ.le hhalf ⟨n,z⟩)
  have ht := hmaj.of_nonneg_of_le hc hle
  calc
    _ = ∑' n, ∑' z, row n z := hCarry.tsum_sigma
    _ ≤ ∑' n, 4*A n := ht.tsum_le_tsum hle hmaj
    _ = _ := by rw [tsum_mul_left, show (∑' n, A n) = (V.normAt κ ρ s).toReal from hAT]

private theorem vacuumPlanar_tsum_threeRootKinds
    {Z X Y : Type*} (f : Z × (Unit ⊕ (X ⊕ Y)) → ℝ)
    (hf : Summable f) (h₀ : ∀ z, 0 ≤ f z) :
    (∑' u, f u) = (∑' z : Z, f (z,.inl ())) +
      ((∑' i : X, ∑' z : Z, f (z,.inr (.inl i))) + ∑' j : Y, ∑' z : Z, f (z,.inr (.inr j))) := by
  let e := Equiv.prodComm (Unit ⊕ (X ⊕ Y)) Z
  have hprod : Summable (f ∘ e) := e.summable_iff.mpr hf
  have ht := ((summable_prod_of_nonneg (fun u => h₀ (e u))).mp hprod).2
  calc
    _ = ∑' u : (Unit ⊕ (X ⊕ Y)) × Z, (f ∘ e) u := (e.tsum_eq f).symm
    _ = ∑' i : Unit ⊕ (X ⊕ Y), ∑' z : Z, f (z,i) := hprod.tsum_prod
    _ = _ := by
      let g (i : Unit ⊕ (X ⊕ Y)) := ∑' z : Z, f (z,i)
      change (∑' i, g i) = _
      rw [Summable.tsum_sum (Summable.of_finite : Summable (g ∘ Sum.inl))
        (ht.comp_injective Sum.inr_injective)]
      change (∑' i : Unit, g (.inl i)) + (∑' i : X ⊕ Y, g (.inr i)) = _
      rw [tsum_fintype, show (Finset.univ : Finset Unit) = {()} by ext u; cases u; simp, Finset.sum_singleton]
      exact congrArg (g (.inl ()) + ·)
        (Summable.tsum_sum (ht.comp_injective (Sum.inr_injective.comp Sum.inl_injective))
          (ht.comp_injective (Sum.inr_injective.comp Sum.inr_injective)))

/-- The total positive correction envelope has the usual ordinary
counted norm bound, before either the colour sum or the alternating
coefficient sum can cancel. -/
theorem vacuumPlanar_ordinaryCorrectionSectorRoots_total_le_of_outerBudgets
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
:
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    let S := (V.normAt κ ρ s).toReal
    let t := ratio * S / 2
    let typ : Fin 0 → Fin 3 := fun j => j.elim0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let row (u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot) :=
      vacuumPlanarCorrectionSectorRoot g U typ κ ρ (s/2) u.1 u.2
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 → t < 1 →
    Summable row ∧ (∑' u, row u) ≤
      4*S + (4*jetKernelOneStepSelfConstant*τ^2*S + 2*S*t/(1-t)) := by
  intro s a τ ratio S t typ g U row ha haτ ht
  have hs := G.scale_pos
  have hhalf : 0 < s/2 := div_pos hs (by norm_num)
  have hDatum (r) (d : JetKernelOneStepColorDatum (r+1)) :=
    vacuumPlanar_expandedAllocatedDatumRow_summable_of_outerBudgets
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d typ
  have hCarry := vacuumPlanar_correctionCarry_ordinary_summable O V w a₀ c ρm hρm
    B hB hMarked G.kappa_nonneg hρ hs₁ hScale hU typ
  have hSelf := vacuumPlanar_ordinaryAllocatedUnary_total_le_of_outerBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU ha
  have hBranch := vacuumPlanar_ordinaryAllocatedBranching_total_le_of_outerBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU haτ ht
  have hR : Summable row := vacuumPlanar_correctionSectorRoots_summable_of_datumSums
    O V w κ hρ typ hCarry hDatum hSelf.1 hBranch.1
  let Z := Σ n, CorrectionPositiveWord n 0
  let R (i : OrderedFieldRoot) (z : Z) := row (z,i)
  have hEq {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (z : Z) :
      correctionSectorRow (fun e n α x => (vacuumPlanarAllocatedCorrectionEnvelope g d U e n α x : ℂ))
        typ κ ρ (s/2) z =
        ((ρ ^ (z.1+2) * (s/2) ^ (((z.1+2 : ℕ) : ℝ)/2-2)) * correctionRetainedWordWeight κ (s/2) z.2) *
          vacuumPlanarAllocatedCorrectionEnvelope g d U
            (List.ofFn (fun j => (selectedPatchFourierCoord (z.2.2 j),typ j)))
            (z.1+2) (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val) := by
    unfold correctionSectorRow correctionRelativeSourceMass
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by unfold vacuumPlanarAllocatedCorrectionEnvelope; positivity),
      ← mul_assoc]
  have hUnary (i : JetKernelOneStepCanonicalSelfIndex) :
      (∑' z, R (.inr (.inl i)) z) = vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.datum typ := by
    have h := vacuumPlanar_expandedDatum_allDegree O V w κ hρ.le i.datum typ (hDatum 0 i.datum)
    exact (tsum_congr (fun z => (hEq i.datum z).symm)).trans h.2
  have hBr (i : Σ k : ℕ, JetKernelOneStepColorDatum (k+2)) :
      (∑' z, R (.inr (.inr i)) z) = vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.2 typ := by
    rcases i with ⟨r,d⟩
    have h := vacuumPlanar_expandedDatum_allDegree O V w κ hρ.le d typ (hDatum (r+1) d)
    exact (tsum_congr (fun z => (hEq d z).symm)).trans h.2
  have hCarryTotal : (∑' z, R (.inl ()) z) ≤ 4*S := by
    have hcarry (z : Z) : R (.inl ()) z = correctionSectorRow U typ κ ρ (s/2) z := mul_assoc _ _ _
    rw [tsum_congr hcarry]
    exact vacuumPlanar_ordinaryCorrectionCarry_total_le
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU
  have hnonneg (u : Z × OrderedFieldRoot) : 0 ≤ row u := by
    unfold row vacuumPlanarCorrectionSectorRoot
    dsimp only
    exact mul_nonneg (by unfold correctionRetainedWordWeight; positivity)
      (vacuumPlanarCorrectionRootEnvelope_nonneg _ _ _ _ _ _ _)
  refine ⟨hR, (vacuumPlanar_tsum_threeRootKinds row hR hnonneg).trans_le ?_⟩
  change (∑' z, R (.inl ()) z) + ((∑' i, ∑' z, R (.inr (.inl i)) z) +
    (∑' i, ∑' z, R (.inr (.inr i)) z)) ≤ _
  rw [tsum_congr hUnary, tsum_congr hBr]
  exact add_le_add hCarryTotal (add_le_add hSelf.2 hBranch.2)

end TiltedIsing.Impl.RG.Packet3

