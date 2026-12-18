-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedWickSymbol
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureReadout
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
import Mathlib.Tactic

/-! # The signed carry and Wick symbol of canonical plane integration at the supplied ratio -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

section Flatten

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
  (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
  (ratio : ℂ) (j : ℕ) {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
  (dirs : ∀ l, Fin (f l) → List (Fin 2))
  (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
  {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)

local notation "D" => packet7C3SelectedChart P i
local notation "Tuples" => (Σ r : ℕ, Fin (r + 1) → I)
local notation "Subsets" => fun x : Tuples =>
  {K : NativePositionRetainedSubset (fun v => f (Sigma.snd x v)) (fun v => col (Sigma.snd x v)) //
    0 < NativePositionRetainedSubset.pairs K}
local notation "weight" => fun n => (packet7C3SeedPhysicalFactor D n : ℂ)

/-- Flattening the grouped canonical symbol retains the actual carry rows and the
ordinary untrimmed subset coefficients, with no extra outgoing field division. -/
theorem hasSum_untrimmedOrdinarySymbol_of_groupedIntegration_atRatio {value : ℂ}
    (hgroup : HasSum (Sum.elim
      (fun l : I => weight (m + 2) * planeLabelTerm D f col dirs U (m + 2) l α u)
      (fun x : Tuples => ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
        planeWickTermAtRatio P i (fun _ => ratio) j f col dirs U weight α u (0 : Fin (x.1 + 1)) 1 x.2)) value)
    (habs : Summable (fun x : Tuples =>
      ((Nat.factorial (x.1 + 1) : ℝ)⁻¹) *
        planeWickNormAtRatio P i (fun _ => ratio) j f col dirs U weight α u (0 : Fin (x.1 + 1)) 1 x.2)) :
    HasSum (Sum.elim
      (fun l : I => weight (m + 2) * planeLabelTerm D f col dirs U (m + 2) l α u)
      (fun a : Σ x : Tuples, Subsets x =>
        if h : a.2.val.degree = m + 2 then
          weight (m + 2) * planeOutputTerm D a.2.val.colors
            (a.2.val.coefficient (nativePositionShellGeometryPAtRatio D j ratio) 0
              (fun v => dirs (a.1.2 v)) (noSource a.1.1) (fun v => U (a.1.2 v))
              (fun _ => 1) ((a.1.1 + 1 : ℕ) : ℂ)⁻¹)
            (a.2.val.directions (fun v => dirs (a.1.2 v)))
            (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
        else 0)) value := by
  classical
  let C (l : I) := weight (m + 2) * planeLabelTerm D f col dirs U (m + 2) l α u
  let grouped (x : Tuples) := ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
    planeWickTermAtRatio P i (fun _ => ratio) j f col dirs U weight α u (0 : Fin (x.1 + 1)) 1 x.2
  let row (a : Σ x : Tuples, Subsets x) := ((Nat.factorial (a.1.1 + 1) : ℂ)⁻¹) *
    planeTermAtRatio D ratio j weight (fun v => col (a.1.2 v)) (fun v => U (a.1.2 v))
      (fun v => dirs (a.1.2 v)) α u 0 1 a.2.val
  have hfib (x : Tuples) : HasSum (fun k : Subsets x => row ⟨x, k⟩) (grouped x) := by
    have hsum : (∑ k : Subsets x, row ⟨x, k⟩) = grouped x := by
      unfold grouped planeWickTermAtRatio
      rw [Finset.mul_sum]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    rw [← hsum]
    exact hasSum_fintype _
  have hnorm : Summable (fun a => ‖row a‖) := by
    apply (summable_sigma_of_nonneg (fun a => norm_nonneg (row a))).2
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    have hnormFactor (r : ℕ) : ‖(Nat.factorial (r + 1) : ℂ)⁻¹‖ =
        (Nat.factorial (r + 1) : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    refine habs.congr fun x => ?_
    simp only [row, tsum_fintype, norm_mul, hnormFactor, ← Finset.mul_sum, planeWickNormAtRatio]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hWick := hnorm.of_norm.hasSum
  have hGrouped := hWick.sigma hfib
  have hCarry : Summable C := hgroup.summable.comp_injective Sum.inl_injective
  have hval : (∑' l, C l) + (∑' a, row a) = value :=
    (HasSum.sum (f := Sum.elim C grouped) hCarry.hasSum hGrouped).unique hgroup
  have hflat : HasSum (Sum.elim C row) value :=
    hval ▸ HasSum.sum (f := Sum.elim C row) hCarry.hasSum hWick
  refine hflat.congr_fun ?_
  rintro (l | ⟨x, K⟩)
  · rfl
  · exact (planeTermAtRatio_factorial_eq_ordinaryCoefficient_symbol D ratio j K.val
      (fun v => dirs (x.2 v)) (fun v => U (x.2 v)) α u).symm

end Flatten

private theorem sourceRGIntegration_at_shell
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (j : ℕ) (V : JetKernel D.shell.p) :
    (sourceRGIntegration D shells).integration j V =
      (jetKernelCanonicalIntegration (fun _ : ℕ => sourceRGShellPairing D (shells j))).integration j V := by
  simp only [sourceRGIntegration, sourceRGShellPairing, JetKernelIntegration.integration,
    JetKernelIntegration.selfPart, JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration]

/-- The actual ordinary carry and properly contracted rows give the canonical integration
symbol at the supplied ratio. The incoming and Wick size data use the same radius. -/
theorem planeLeafSymbolInv_untrimmedIntegration_atRatio_of_sizeData
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (z : ℕ → ℂ) (j : ℕ) {I : Fin 2 → Type*} [Countable (I 0)]
    (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (hdeg : ∀ l, 2 ≤ labels.degree 0 l) (heven : ∀ l, Even (labels.degree 0 l)) :
    let D := packet7C3SelectedChart P i
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let R := 2 * infraredScale D.shell j
    let c := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
    let f := labels.degree 0
    let col := labels.colors 0
    let dirs := labels.directions 0
    let geom := nativePositionShellGeometryPAtRatio D j (z j)
    ∀ (V : JetKernel D.shell.p) {κ ρ rs c₁ cΓ : ℝ},
      JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D z true j)) κ rs c₁ cΓ →
      0 < κ → 0 < ρ → V.FiniteAt κ ρ rs →
      V.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      V.ReferenceFlavorNeutral → PlaneLeafSymbolInv D f col dirs (U 0) j c V →
      PlaneLabelSizeData D f dirs (U 0) R →
      PlaneLabelSizeData D (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree)
        (fun x => x.2.val.directions (fun v => dirs (x.1.2 v)))
        (nativePositionOrdinaryWickCoefficientAtRatio D (z j) j dirs (U 0)) R →
      ‖z j‖ ≤ 1/2 →
      (∀ m r, PlaneHintAtRatio P i z j f col dirs (U 0) m r (0 : Fin (r+1)) 1) →
      (∀ l, PlaneFlavourNeutral D (col l) ∨ U 0 l = 0) →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      (c₁ / cΓ) * (V.normAt κ ρ rs).toReal ≤ 1 →
      PlaneLeafSymbolInv D (nativePositionOrdinaryUntrimmedDegree f col)
        (nativePositionOrdinaryUntrimmedColors f col)
        (nativePositionOrdinaryUntrimmedDirections f col dirs)
        (nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom U) j c
        (G.integration j V) := by
  classical
  intro D G R c f col dirs geom V κ ρ rs c₁ cΓ S hκ hρ hV hExact hVflav hInv hSize hWick hz hHint
    hflav hreserve hsmall m α u hu hcons
  letI : ∀ l, IsFiniteMeasure (U 0 l).variation := hSize.1
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hR : 0 ≤ R := mul_nonneg (by norm_num)
    (div_nonneg D.shell.dStar.property.le (by positivity))
  obtain ⟨hP, hRsum⟩ :=
    planeWickNormAtRatio_summable_of_coefficientSize P i (z j) j f col dirs (U 0) α u hR
      (fun k => (hu k).le) hWick
  let pairing := sourceRGShellPairing D (criticalComplexShells D z true j)
  have hz' : ‖z j‖ < 1 := hz.trans_lt (by norm_num)
  have hζ : ‖(1 : ℂ) - 1‖ ≤ (0 : ℝ) := by simp
  have hRes : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve
  have hGrouped := hasSum_integration_labels_atRatio P i z j f col dirs (U 0)
    hz' hdeg heven V S hκ hρ hV hExact hVflav c hInv hSize α u hu hcons
    hz (fun r => hHint m r) hflav hP hRsum pairing rfl 0 1 (by norm_num) hζ hRes hsmall
  have hIntegration : G.integration j V =
      (jetKernelCanonicalIntegration (fun _ : ℕ => pairing)).integration j V :=
    sourceRGIntegration_at_shell D (criticalComplexShells D z true) j V
  rw [hIntegration]
  have hFlat := hasSum_untrimmedOrdinarySymbol_of_groupedIntegration_atRatio P i (z j) j
    f col dirs (U 0) α u hGrouped hRsum
  refine hFlat.congr_fun ?_
  rintro (l | x)
  · rfl
  · have hGeneral := planeTermAtRatio_factorial_eq_ordinaryCoefficient_symbol D (z j) j
      x.2.val (fun v => dirs (x.1.2 v)) (fun v => U 0 (x.1.2 v)) α u
    have hLabel := planeTermAtRatio_factorial_eq_wickLabelSymbol D (z j) j f col dirs (U 0) α u x
    exact hLabel.symm.trans hGeneral

end TiltedIsing.Impl.Reference.Packet7R1
