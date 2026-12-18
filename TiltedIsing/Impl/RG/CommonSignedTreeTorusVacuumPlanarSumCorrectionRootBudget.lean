-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Expanded correction budgets at each source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal NNReal

private theorem vacuumPlanar_correctionCarry_ordinaryDegree_le
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hw : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (typ : Fin 0 → Fin 3) (n : ℕ) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let row := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
    Summable row ∧ (∑' z, row z) ≤ (V.degreeNorm κ s n).toReal := by
  intro s U row
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let M := physicalUVCorrectionRelativeChild w V (fun _ => True) typ κ s (0 : Fin (n+2))
  have he (z : CorrectionPositiveWord n 0) :
      M z = ((n+2).factorial : ℝ) * row z := by
    let e (i : Fin 0) : CoefficientRgEdge := (selectedPatchFourierCoord (z.2 i), typ i)
    let α := Prod.fst ∘ z.1.val
    let x := Prod.snd ∘ z.1.val
    have h := mixedInitialChild_eq_orderedWord w V (fun _ => True) α x e (List.ofFn e) rfl
    dsimp only at h
    simp only [ite_true] at h
    unfold M physicalUVCorrectionRelativeChild row correctionRelativeSourceMass correctionRetainedWordWeight
    change ‖(s : ℂ)^jetWordOrder α * sourceRGMixedInitialChild w V (fun _ => True) α x e‖ *
      Real.exp _ = _
    rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    simp only [Function.comp_def]
    have hf : ((n+2).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rfl
  have hc := physicalUVCorrection_child_mass_le_of_outerBudgets typ O V w a c σ hσ B hB hw
    hκ hρ hScale hV hs₁ (n+2) n rfl (fun _ => True)
  have hc' : Summable M ∧ (∑' z, M z) ≤ ((n+2).factorial : ℝ) * (V.degreeNorm κ s n).toReal := by
    dsimp only at hc
    rw [ite_eq_left (rfl : (0 : ℕ) = 0)] at hc
    change Summable M ∧ (∑' z, M z) ≤ ((n+2).factorial : ℝ) *
      (V.maskedDegreeNorm κ s n (fun _ => True)).toReal at hc
    simpa only [JetKernel.maskedDegreeNorm, JetKernel.degreeNorm, ite_true] using hc
  rw [show M = _ from funext he] at hc'
  have hf : 0 < ((n+2).factorial : ℝ) := by positivity
  refine ⟨(summable_mul_left_iff hf.ne').mp hc'.1, ?_⟩
  rw [tsum_mul_left] at hc'
  exact le_of_mul_le_mul_left hc'.2 hf

private theorem vacuumPlanar_correctionCarry_ordinary_summable
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hw : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (typ : Fin 0 → Fin 3) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    Summable (correctionSectorRow U typ κ ρ (s/2)) := by
  intro s U
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let F (n : ℕ) := (V.degreeNorm κ s n).toReal
  let f (n : ℕ) := (s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2)
  have hF : Summable (fun n => f n * F n) := by
    unfold JetKernel.FiniteAt JetKernel.normAt at hV
    have h := ENNReal.summable_toReal hV.ne
    refine h.congr (fun n => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    unfold f F
    rw [initialOutgoingEngineering_eq (n+2) hs]
    push_cast
    rfl
  apply correctionSector_summable_of_outerDegreeMass U typ hκ hρ hs F
  · exact (hF.mul_left 4).congr (fun i => (mul_assoc _ _ _).symm)
  · exact vacuumPlanar_correctionCarry_ordinaryDegree_le O V w a c σ hσ B hB hw hκ hρ hs₁ hScale hV typ

/-- The full relative envelope is summable at every fixed source order
under the absolute compensated ordinary and marked outer budgets.
The sum retains the original carry and every allocated history. -/
theorem vacuumPlanar_correctionSectorRoots_summable_of_outerBudgets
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
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax) :
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    (Cint / Cgram) * (V.normAt κ ρ s).toReal ≤ 1/4 →
    ∀ {m : ℕ} (typ : Fin m → Fin 3),
      let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
      let U : SourceWord → Raw := fun e => match e with
        | [] => V.value
        | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
      Summable (fun u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
        vacuumPlanarCorrectionSectorRoot g U typ κ ρ (s/2) u.1 u.2) := by
  intro s a τ ha haτ hDegree hSmall m typ g U
  let types (j : ℕ) : Fin j → Fin 3 := fun i =>
    if h : j = m then typ (Fin.cast h i) else 0
  have htypes : types m = typ := by funext i; simp [types]
  obtain ⟨R₁,hR₁,_,h1⟩ := vacuumPlanar_expandedAllocatedUnary_summable_of_outerBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU Bmax hBmax hmax
    ha haτ hDegree hSmall
  obtain ⟨R₂,hR₂,_,h2⟩ := vacuumPlanar_expandedAllocatedBranching_summable_of_outerBudgets
    O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU Bmax hBmax hmax
    ha haτ hDegree hSmall
  have hS := ((h1 types).comp_injective (i := fun d : JetKernelOneStepCanonicalSelfIndex => (d,m))
    (fun _ _ h => congrArg Prod.fst h))
  have hB' := ((h2 types).comp_injective
    (i := fun u : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) => ⟨u.1,u.2,m⟩)
    (fun _ _ h => congrArg (fun u : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) × ℕ =>
      (⟨u.1,u.2.1⟩ : Σ k : ℕ, JetKernelOneStepColorDatum (k+2))) h))
  apply vacuumPlanar_correctionSectorRoots_summable_of_datumSums O V w κ hρ typ
  · by_cases hm : m = 0
    · subst m
      exact vacuumPlanar_correctionCarry_ordinary_summable O V w a₀ c ρm hρm B hB hMarked
        G.kappa_nonneg hρ hs₁ hScale hU typ
    · exact physicalUVCorrection_carrySector_summable_of_markedNorm O V w a₀ c ρm hρm
        B hB hMarked G.kappa_nonneg hρ hs₁ hScale hU hDegree (Nat.pos_of_ne_zero hm) typ
  · intro r d
    exact vacuumPlanar_expandedAllocatedDatumRow_summable_of_outerBudgets
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d typ
  · apply (summable_mul_right_iff (pow_pos hR₁ m).ne').mp
    exact hS.congr (fun i => by change _ * R₁^m = _; rw [htypes])
  · apply (summable_mul_right_iff (pow_pos hR₂ m).ne').mp
    exact hB'.congr (fun i => by change _ * R₂^m = _; rw [htypes])

end TiltedIsing.Impl.RG.Packet3

