-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWickSummability
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
import Mathlib.Tactic

/-! # The signed carry and Wick symbol of canonical plane integration -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

section Rows

variable {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)

local notation "Labels" => Sum I (NativePositionOrdinaryWickIndex f col)

/-- Exterior degree of an untrimmed ordinary carry or Wick row. -/
@[expose] noncomputable def nativePositionOrdinaryUntrimmedDegree : Labels → ℕ :=
  Sum.elim f (fun x => x.2.val.degree)

/-- Ordered colours of an untrimmed ordinary carry or Wick row. -/
@[expose] noncomputable def nativePositionOrdinaryUntrimmedColors :
    (l : Labels) → Fin (nativePositionOrdinaryUntrimmedDegree f col l) → Bool × Bool
  | .inl l => col l
  | .inr x => x.2.val.colors

/-- Derivative lists of an untrimmed ordinary carry or Wick row. -/
@[expose] noncomputable def nativePositionOrdinaryUntrimmedDirections
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) :
    (l : Labels) → Fin (nativePositionOrdinaryUntrimmedDegree f col l) → List (Fin 2)
  | .inl l => dirs l
  | .inr x => x.2.val.directions (fun v => dirs (x.1.2 v))

/-- The incoming carry measures and the untrimmed ordinary Wick measures on one label set. -/
@[expose] noncomputable def nativePositionOrdinaryUntrimmedRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (l : Labels) → VectorMeasure ((Fin (nativePositionOrdinaryUntrimmedDegree f col l) ⊕
      Fin 0) → ℝ × ℝ) ℂ
  | .inl l => U l
  | .inr x => nativePositionOrdinaryWickCoefficient D g j dirs U x

end Rows

private theorem sourceRGIntegration_at_shell
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (j : ℕ) (V : JetKernel D.shell.p) :
    (sourceRGIntegration D shells).integration j V =
      (jetKernelCanonicalIntegration (fun _ : ℕ => sourceRGShellPairing D (shells j))).integration j V := by
  simp only [sourceRGIntegration, sourceRGShellPairing, JetKernelIntegration.integration,
    JetKernelIntegration.selfPart, JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration]

private theorem untrimmedRows_hasSum_of_grouped
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {m : ℕ} (α : Fin (m+2) → Fin 4) (u : Fin (m+2) → ℝ × ℝ) (value : ℂ) :
    let D := packet7C3SelectedChart P i
    let c := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
    HasSum (Sum.elim (fun l => c (m+2) * planeLabelTerm D f col dirs U (m+2) l α u)
      (fun x : Σ r : ℕ, Fin (r+1) → I => ((Nat.factorial (x.1+1) : ℂ)⁻¹) *
        planeWickTerm P i j f col dirs U g c α u 0 1 x.2)) value →
    Summable (fun x : Σ r : ℕ, Fin (r+1) → I => ((Nat.factorial (x.1+1) : ℝ)⁻¹) *
      planeWickNorm P i j f col dirs U g c α u 0 1 x.2) →
    HasSum (fun l => c (m+2) * planeLabelTerm D (nativePositionOrdinaryUntrimmedDegree f col)
      (nativePositionOrdinaryUntrimmedColors f col) (nativePositionOrdinaryUntrimmedDirections f col dirs)
      (nativePositionOrdinaryUntrimmedRows f col D g j dirs U) (m+2) l α u) value := by
  intro D c hGrouped hRsum
  have hFlat := hasSum_untrimmedOrdinarySymbol_of_groupedIntegration P i g j f col dirs U α u
    hGrouped hRsum
  refine hFlat.congr_fun ?_
  intro l
  cases l with
  | inl l => rfl
  | inr x =>
    have hGeneral := planeTerm_factorial_eq_ordinaryCoefficient_symbol D g j x.2.val
      (fun v => dirs (x.1.2 v)) (fun v => U (x.1.2 v)) α u
    have hLabel := planeTerm_factorial_eq_wickLabelSymbol D g j f col dirs U α u x
    exact hLabel.symm.trans hGeneral

/-- On conserved inward momenta, the canonical unrescaled integration symbol is the signed
sum of the actual untrimmed carry and Wick rows. The finite incoming and outgoing
size data are in the same position units. -/
theorem planeLeafSymbolInv_untrimmedIntegration_of_sizeData
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (z : ℕ → ℂ) (j : ℕ) {I : Type*} [Countable I]
    (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hdeg : ∀ l, 2 ≤ f l) (heven : ∀ l, Even (f l)) :
    let D := packet7C3SelectedChart P i
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let R := 2 * infraredScale D.shell j
    let c := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
    ∀ (V : JetKernel D.shell.p) {κ ρ rs c₁ cΓ : ℝ},
      JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D z true j)) κ rs c₁ cΓ →
      0 < κ → 0 < ρ → V.FiniteAt κ ρ rs →
      V.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      V.ReferenceFlavorNeutral → PlaneLeafSymbolInv D f col dirs U j c V →
      PlaneLabelSizeData D f dirs U R →
      PlaneLabelSizeData D (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree)
        (fun x => x.2.val.directions (fun v => dirs (x.1.2 v)))
        (nativePositionOrdinaryWickCoefficient D g j dirs U) R →
      z j = nativeStepRatio D g j → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      (∀ m r, PlaneHintAt P i j f col dirs U g m r (0 : Fin (r+1)) 1) →
      (∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0) →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      (c₁ / cΓ) * (V.normAt κ ρ rs).toReal ≤ 1 →
      PlaneLeafSymbolInv D (nativePositionOrdinaryUntrimmedDegree f col)
        (nativePositionOrdinaryUntrimmedColors f col)
        (nativePositionOrdinaryUntrimmedDirections f col dirs)
        (nativePositionOrdinaryUntrimmedRows f col D g j dirs U) j c
        (G.integration j V) := by
  classical
  intro D G R c V κ ρ rs c₁ cΓ S hκ hρ hV hExact hVflav hInv hSize hWick hzj hz hHint hflav
    hreserve hsmall m α u hu hcons
  letI : ∀ l, IsFiniteMeasure (U l).variation := hSize.1
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hR : 0 ≤ R := mul_nonneg (by norm_num)
    (div_nonneg D.shell.dStar.property.le (by positivity))
  obtain ⟨hP, hRsum⟩ :=
    planeWickNorm_summable_of_coefficientSize P i g j f col dirs U α u hR
      (fun k => (hu k).le) hWick
  let pairing := sourceRGShellPairing D (criticalComplexShells D z true j)
  have hz' : ‖z j‖ < 1 := by rw [hzj]; exact hz.trans_lt (by norm_num)
  have hζ : ‖(1 : ℂ) - 1‖ ≤ (0 : ℝ) := by simp
  have hRes : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve
  have hGrouped := hasSum_integration_labels P i z j f col dirs U
    hz' hdeg heven V S hκ hρ hV hExact hVflav c hInv hSize α u hu hcons
    g hzj hz (fun r => hHint m r) hflav hP hRsum pairing rfl 0 1 (by norm_num) hζ hRes hsmall
  have hIntegration : G.integration j V =
      (jetKernelCanonicalIntegration (fun _ : ℕ => pairing)).integration j V :=
    sourceRGIntegration_at_shell D (criticalComplexShells D z true) j V
  rw [hIntegration]
  exact untrimmedRows_hasSum_of_grouped P i g j f col dirs U α u _ hGrouped hRsum

end TiltedIsing.Impl.Reference.Packet7R1
