-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingReadout
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumPlanarEngineering
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell

/-! # The scalar branch of the signed retained common-lift readout -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers RG Lozenge MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed field-free history at a fixed positive Taylor allocation.
The principal term uses zero source images and a residual determinant
difference. The long term evaluates the child at its pre-image position
and uses the torus residual determinant (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_vacuumWindingTaylorHistory
    [LinearOrder FieldOccurrence]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let pins := Finset.univ.image owner
    let Image := {δ : Fin (r + 1) → Γ // δ (owner 0) = 0 ∧ ∀ i ∉ pins, δ i = 0}
    HmsosSampledShellWindingPart → X → Image → ℂ :=
  fun part z δ =>
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let s := infraredScale D.shell j
    let pins := Finset.univ.image owner
    let child (i : Fin (r + 1)) :=
      let label := (Fintype.equivFin {k : Fin (m + 1) // owner k = i}).symm
      let word (k : Fin (d.family.words i).length) := z ((d.family.words i).get k)
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun α x => sourceRGMixedRunningChild D g H V w j (d.mask i) α x
          (fun k => e (label k).val))
        (fun k => (word k).1)
        (fun k => match part with
          | .principal => (word k).2
          | .long => (word k).2 - (δ.val i).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D (g j)).value l v
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
    let fast (i : Fin (q + q)) := z (Fin.castAdd n i)
    let C := jetKernelOneStepCovariance J (fun i => ((fast i).1, ((fast i).2 : Q[Γ])))
    let C₀ := jetKernelOneStepCovariance G fast
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
    let factor := (((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ) ^ 2) ^ q) *
      sourceRGWickHistorySign d.family h
    let lines := contractionCovarianceProduct C₀ h.2.val
    match part with
    | .principal => (factor * ∏ i, child i) * (lines * (I C - I C₀))
    | .long => if ∃ i ∈ pins, δ.val i ≠ 0 then (factor * ∏ i, child i) * (lines * I C) else 0

/-- The retained scalar coefficient sums over the vacuum colours at the
same complete-input cutoff `2 * d` as the positive-degree coefficient.
In the absence of external fields the readout is scalar, with no exterior
projection or outgoing field multiplier. -/
@[expose] noncomputable def hmsosSampledShell_vacuumWindingTaylorCoefficient
    [LinearOrder FieldOccurrence]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m : ℕ} (d : ℕ)
    (e : Fin (m + 1) → CoefficientRgEdge) (r : ℕ) : ℂ :=
  ∑' t : SourceRGVacuumColorDatum (r + 1),
    if ∀ i, t.degree i + 2 ≤ 2 * d then
      ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
        ∑ owner : Fin (m + 1) → Fin (r + 1),
          let mult := (∏ i : Fin (r + 1),
            ((Fintype.card {k : Fin (m + 1) // owner k = i}).factorial : ℂ)) / ((m + 1).factorial : ℂ)
          let cell := hmsosSampledShell_vacuumWindingTaylorHistory Γ D g H V w τ j ρ cGram t h e owner
          mult * (match part with
            | .principal => ∑' z, cell .principal z ⟨0, rfl, fun _ _ => rfl⟩
            | .long => ∑' p, Function.uncurry (cell .long) p)
    else 0

/-- Common-lift hypothesis. The existing positive-degree readout and the
signed field-free readouts use the same certified member, shell, twist,
source amplitude and retained input cutoff. -/
@[expose] def HmsosSampledFiniteMixedRetainedCommonLiftAtV2
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (w : LiquidHoneycombWeights)
    (hw : w ∈ W.weights) (T : RGTorusShape) (y : Fin 3 → ℂ) (j : ℕ) {d : ℕ}
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (principal long : ℕ → HmsosSampledShellAbsoluteWord (torusFirstStepModePeriodLattice T) d → ℂ)
    (vacuumPrincipal vacuumLong : ℕ → ℂ) : Prop :=
  HmsosSampledFiniteMixedRetainedCommonLiftAt h β hlarge hβ ξ hξ w hw T y j A principal long ∧
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    letI := Q.ord
    let D := Q.cutoff
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let cg := max C.data.C.cΓ C.wideCalc.cΓ
    let coef := hmsosSampledShell_vacuumWindingTaylorCoefficient Γ D Q.matched.normalizedShells
      Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel τ j C.data.C.ρ cg
    let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) * coef part d (Subtype.val ∘ e) r
    (∀ r, vacuumPrincipal r = read .principal r) ∧
      ∀ r, vacuumLong r = read .long r

end TiltedIsing.Impl.Transfer

end
