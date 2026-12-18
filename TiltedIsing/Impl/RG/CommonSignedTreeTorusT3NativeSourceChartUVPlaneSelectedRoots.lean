-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedWindowInputs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedNativeSelected

/-! # All source orders of the selected absolute outer envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

/-- The ordinary norm and marked budget of the selected absolute
envelope pay the relative correction sector at every source order.
The same envelope dominates the signed primitive windows. -/
theorem vacuumPlanar_selectedRelativeRoots_summable_of_outerCaps
    [LinearOrder FieldOccurrence] {s bStar : ℝ} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {C : FirstStepFamilyConstants} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData (DressedSourceParameter s bStar) C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (z : DressedSourceParameter s bStar) (O : AdaptedInfraredCutoffData)
    (a c : {x : ℝ // 0 < x}) {κ ρ : ℝ} {ρm : NNReal} {B : ℝ≥0∞} {Rsrc dOrd δ : ℝ}
    {T : RGTorusShape} {e : CoefficientRgEdge}
    (hρm : 0 < ρm) (hB : B < ⊤) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (h : VacuumPlanarSelectedActivitiesAt Q K L M sites z O a c κ ρ ρm B Rsrc dOrd δ T e)
    {Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (hShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (hBudget : VacuumPlanarSelectedNumericalBudgets (infraredScale O.shell 0) c.val
      ρ δ Ci Cg Ci' Cg' Cp')
    (hSpace : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hs : infraredScale O.shell 0 ≤ 1) :
    ∀ (hp : ∀ i j, i ≠ j → 2 * (movingNativeScale O.shell.dStar).val <
      momentumTorusDistance (O.shell.p i) (O.shell.p j))
      (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites z) a c ≠ ⊤),
    let V := (vacuumPlanarOuterOrdinaryInteraction Q K L M sites z a c
      (movingNativeScale O.shell.dStar) O.shell.p hp hE).toJetKernel
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet z.val)
    let A := vacuumPlanarCompensatedEnvelope V J
    let marked := vacuumPlanarOuterMarkedEnvelope Q K L M sites z
    let E : SourceWord → Raw := fun w => match w with
      | [] => A.value
      | f :: fs => firstStepOrderedSourceEndpoint marked O.shell.p (f,fs)
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    (∀ (t : Pt) w n α x,
      ‖E (w.map (fun f => (f.1 + selectedPatchFourierCoord t, f.2))) n α (fun j => x j+t)‖ =
        ‖E w n α x‖) ∧
    (∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (fun u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
        vacuumPlanarCorrectionSectorRoot gc E typ κ ρ (infraredScale O.shell 0 / 2) u.1 u.2)) := by
  obtain ⟨_, hMarked, _, _, hp₀, hE₀, hA, _, _⟩ := h
  obtain ⟨⟨G⟩, _, hPoint, _⟩ := hShell
  obtain ⟨_, hτ, hτ₄, hDegree, hSmall⟩ := hBudget
  intro hp hE V J A marked E gc
  have hScale : infraredScale O.shell 0 = O.shell.dStar.val := by
    simp only [infraredScale, pow_zero, div_one]
  have hNorm : A.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal δ := hScale.symm ▸ hA
  have hFinite : A.FiniteAt κ ρ (infraredScale O.shell 0) := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hReal : (A.normAt κ ρ (infraredScale O.shell 0)).toReal ≤ δ := by
    simpa only [ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
  have hm := (vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries Q K L M sites z
    a c ρm hρm hB.ne hMarked).1
  have hTranslate := vacuumPlanarOuterMarkedEnvelope_translate Q K L M sites z
  refine ⟨vacuumPlanar_absoluteOuterInput_norm_translate O A marked hTranslate
    a c ρm hρm (hm.trans_lt hB), ?_⟩
  intro m typ
  exact vacuumPlanar_correctionSectorRoots_summable_of_outerBudgets O A marked hTranslate a c ρm hρm B hB hm hρ
    G hPoint hSpace hs hFinite B hB le_rfl hτ hτ₄ hDegree
    (hSmall _ ENNReal.toReal_nonneg hReal).1 typ

end TiltedIsing.Impl.RG.Packet3
