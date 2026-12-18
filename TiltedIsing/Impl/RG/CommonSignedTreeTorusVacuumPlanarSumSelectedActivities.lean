-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedOuter
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedNativeSelected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterTranslation
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import Mathlib.Tactic

/-! # Absolute activities on the compensated outer envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

/-- The original correction histories, expanded correction children and
native rows on the compensated absolute envelope. The native mass is joint
over relative source images and rows. -/
@[expose] def VacuumPlanarExpandedActivityMass
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (T : RGTorusShape) (e : CoefficientRgEdge) : Prop :=
  (∀ (w : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
    (owner : Fin w.length → Fin (r+1)) (a : Fin d.external → JetLeg)
    (z : Fin d.external → Pt) (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
      ‖correctionRetainedHistoryRow d.family gc.value (sourceRGRawMaskedInput d.family d.mask
        (fun j => B (subword w owner j))) (a ∘ σ) (z ∘ σ) i‖)) ∧
  (∀ w, w.length ≤ 2 → ∀ n a z, Summable (vacuumPlanarCorrectionRootEnvelope gc B w (n+2) a z)) ∧
  Summable (fun j : torusFirstStepModePeriodLattice T × BulkVacuumRowIndex 2 =>
    ‖bulkVacuumBBFRow g (vacuumPlanarCorrectedCoefficientEnvelope gc B)
      [e,(repeatedSourceImageEquiv (torusFirstStepModePeriodLattice T) e j.1).val] j.2‖)

/-- Both absolute outer budgets pay the original compensated envelope.
The bounds downstream of this envelope apply to expanded rows. -/
theorem vacuumPlanar_expandedActivityMass_of_selectedReserves
    [LinearOrder FieldOccurrence] {s b : ℝ} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {C : FirstStepFamilyConstants} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData (DressedSourceParameter s b) C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (z : DressedSourceParameter s b) (O : AdaptedInfraredCutoffData)
    (ε : ConditionalRGDegreeParameter) (a c κ : {u : ℝ // 0 < u}) (ρ : ℝ)
    (ρm : NNReal) (B : ℝ≥0∞) (hρm : 0 < ρm) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q K L M sites z)
      a c ρm ≤ B)
    (hp : ∀ i j, i ≠ j → 2 * (movingNativeScale O.shell.dStar).val <
      momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (η d δ : ℝ) (hη : 0 < η) (hd : 0 ≤ d)
    (hOrd : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z
          1 c.val (firstTreeWindowSite sites n) i) (firstTreeWindowOutput sites n) a.val root) ≤
            ENNReal.ofReal d)
    (hs : O.shell.dStar.val ≤ 1) (hρ : 0 < ρ)
    (hspace : 2 * κ.val * Real.sqrt O.shell.dStar.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hdegree : ρ * Real.sqrt O.shell.dStar.val ≤ ε.val⁻¹)
    (hbox : ‖z.val‖ ≤ O.shell.dStar.val)
    (hcomp : (O.shell.dStar.val^2)⁻¹ * (16 * (1+4/η^2+24/η^4)) * d +
      (6*ρ^2+ρ^4) * O.shell.dStar.val ≤ δ)
    {Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ.val (infraredScale O.shell 0) Ci Cg)
    (hPc : ∀ l m : JetLeg × Pt, ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l m‖ *
      jetKernelOneStepLineWeight κ.val (infraredScale O.shell 0) (l.2-m.2) ≤
      Cp * infraredScale O.shell 0 ^ (1+(l.1.2.order+m.1.2.order)))
    (g : JetKernelOneStepPairingData O.shell.p)
    (Gn : JetKernelTreeShellControl g κ.val (infraredScale O.shell 0/2) Ci' Cg')
    (hPn : ∀ l m : JetLeg × Pt, ‖g.value l m‖ *
      jetKernelOneStepLineWeight κ.val (infraredScale O.shell 0/2) (l.2-m.2) ≤
      Cp' * (infraredScale O.shell 0/2) ^ (1+(l.1.2.order+m.1.2.order)))
    (hCp' : 0 ≤ Cp') (hρg : 8 * Real.sqrt Cg' ≤ ρ)
    (ha : 1/Real.sqrt 2 + Real.sqrt Cg/ρ ≤ 4/5)
    (haτ : 1/Real.sqrt 2 + 4*(Real.sqrt Cg/ρ) ≤ 1)
    (hr : 2*ρ*Real.sqrt O.shell.dStar.val / min 1 c.val < 1)
    (hsmall : ∀ S : ℝ, 0 ≤ S → S ≤ δ →
      let τ := Real.sqrt Cg / ρ
      let ratio := Ci/Cg
      let t := ratio*S/2
      let x := 4*S + (4*jetKernelOneStepSelfConstant*τ^2*S + 2*S*t/(1-t))
      ratio*S ≤ 1/4 ∧ 2 * max (Cp'/Cg') (Ci'/Cg') * x < 1) :
    ∃ hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites z) a c ≠ ⊤,
      let V := (vacuumPlanarOuterOrdinaryInteraction Q K L M sites z a c
        (movingNativeScale O.shell.dStar) O.shell.p hp hE).toJetKernel
      let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet z.val)
      let A := vacuumPlanarCompensatedEnvelope V J
      let marked := vacuumPlanarOuterMarkedEnvelope Q K L M sites z
      let U : SourceWord → Raw := fun w => match w with
        | [] => A.value
        | f :: fs => firstStepOrderedSourceEndpoint marked O.shell.p (f,fs)
      (A.normAt κ.val ρ O.shell.dStar.val ≤ ENNReal.ofReal δ) ∧
      (∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
        Summable (fun j : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
          vacuumPlanarCorrectionSectorRoot (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
            U typ κ.val ρ (infraredScale O.shell 0/2) j.1 j.2)) ∧
      ∀ (T : RGTorusShape) (H lo : ℝ), 0 < H → 0 < lo → rgTorusShapeNorm T ≤ H →
        lo ≤ (T.scale : ℝ) * (infraredScale O.shell 0/2) → ∀ e : CoefficientRgEdge,
        VacuumPlanarExpandedActivityMass (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) g U T e := by
  obtain ⟨hE, hV, _⟩ := vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_scaledDegree
    Q K L M sites z a c (movingNativeScale O.shell.dStar) O.shell.p hp ε O.shell.dStar κ η ρ
    hs hη hspace hc hρ.le hdegree (ENNReal.ofReal d) ENNReal.ofReal_ne_top hOrd
  refine ⟨hE, ?_⟩
  intro V J A marked U
  let d' := (O.shell.dStar.val^2)⁻¹ * (16 * (1+4/η^2+24/η^4)) * d
  have hd' : 0 ≤ d' := by dsimp [d']; positivity
  have hV' : V.normAt κ.val ρ O.shell.dStar.val ≤ ENNReal.ofReal d' := by
    unfold d'
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simpa only [mul_assoc] using hV
  have hA : A.normAt κ.val ρ O.shell.dStar.val ≤ ENNReal.ofReal δ :=
    (vacuumPlanarCompensatedEnvelope_normAt_le_of_ordinaryBudget V z.val
      O.shell.dStar.property hbox hV' hd').trans (ENNReal.ofReal_le_ofReal hcomp)
  have hsc : infraredScale O.shell 0 = O.shell.dStar.val := by
    simp only [infraredScale,pow_zero,div_one]
  have hA' : A.FiniteAt κ.val ρ (infraredScale O.shell 0) :=
    hsc ▸ hA.trans_lt ENNReal.ofReal_lt_top
  have hbudget := (vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries Q K L M sites z
    a c ρm hρm hB.ne hMarked).1
  have hκs : κ.val * Real.sqrt (infraredScale O.shell 0) ≤ a.val := by
    rw [hsc]
    have hx : 0 ≤ κ.val * Real.sqrt O.shell.dStar.val :=
      mul_nonneg κ.property.le (Real.sqrt_nonneg _)
    linarith
  have hS : (A.normAt κ.val ρ (infraredScale O.shell 0)).toReal ≤ δ := by
    rw [hsc]
    have hδ : 0 ≤ δ := (add_nonneg hd' (by positivity [O.shell.dStar.property])).trans hcomp
    simpa only [ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  obtain ⟨hsm, hnat⟩ := hsmall _ ENNReal.toReal_nonneg hS
  let hw := vacuumPlanarOuterMarkedEnvelope_translate Q K L M sites z
  refine ⟨hA, ?_, ?_⟩
  · intro m _ typ
    exact vacuumPlanar_correctionSectorRoots_summable_of_outerBudgets O A marked hw
      a c ρm hρm B hB hbudget hρ Gc hPc hκs (hsc ▸ hs) hA' B hB le_rfl
      ha haτ (hsc ▸ hr) hsm typ
  intro T H lo hH hlo hshape hsize e
  have hHist (w : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin w.length → Fin (r+1)) (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :=
    vacuumPlanar_correctionHistory_summable_of_outerBudgets O A marked hw
      a c ρm hρm B hB hbudget hρ Gc hPc hκs (hsc ▸ hs) hA' w d owner α x
  exact ⟨fun w r d owner α x σ => hHist w r d owner (α ∘ σ) (x ∘ σ),
    vacuumPlanar_expandedCorrection_nativeMass_of_outerBudgets O A marked hw a c ρm hρm
      B hB hbudget hρ Gc hPc hκs (hsc ▸ hs) hA' B hB le_rfl κ.property hH hlo g Gn hPn
      hCp' hρg T hshape hsize e ha haτ (hsc ▸ hr) hsm hnat⟩

end TiltedIsing.Impl.RG.Packet3

