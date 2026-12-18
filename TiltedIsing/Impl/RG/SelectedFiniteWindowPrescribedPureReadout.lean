-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact
public import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import TiltedIsing.Impl.Reference.PlaneCanonicalQuartic

/-! # Pure plane readouts at the prescribed shell geometry -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Reference

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)

local notation "Indices" => Sum (I 0)
  (NativePositionOrdinaryWickIndex (labels.degree 0) (labels.colors 0))

/-- The carry and properly contracted ordinary rows, at the supplied covariance
and before the field division. The Wick rows include their signed log weights. -/
@[expose] noncomputable def nativePositionOrdinaryUntrimmedRowsAtGeometry
    (geom : NativePositionShellGeometry) (U : NativePositionWords labels) :
    (l : Indices) → VectorMeasure
      ((Fin (nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0) l) ⊕
        Fin 0) → ℝ × ℝ) ℂ
  | .inl l => U 0 l
  | .inr x => x.2.val.coefficient geom 0 (fun v => labels.directions 0 (x.1.2 v))
      (noSource x.1.1) (fun v => U 0 (x.1.2 v)) (fun _ => 1) ((x.1.1 + 1 : ℕ) : ℂ)⁻¹

/-- The signed sum on the common carry and Wick label set gives the shell's
undivided Taylor contact at the same geometry. -/
theorem nativePositionShellTaylorContacts_eq_of_untrimmedHasSum_atGeometry
    (geom : NativePositionShellGeometry) (U : NativePositionWords labels)
    (lab : NativePositionLocalLabel 0) (d v : ℂ) :
    let F := nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom U
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    HasSum (fun x : Indices => nativePositionContactAmplitude
      (nativePositionOrdinaryUntrimmedTrim labels x) nativePositionTrimGeometryP (col x) 1
      (F x) lab) v →
    nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP d 1 U 0 lab = v := by
  intro F col h
  let read (x : Indices) := nativePositionContactAmplitude (nativePositionOrdinaryUntrimmedTrim labels x)
    nativePositionTrimGeometryP (col x) 1 (F x) lab
  have hCarry : Summable (read ∘ Sum.inl) := h.summable.comp_injective Sum.inl_injective
  have hWick : Summable (read ∘ Sum.inr) := h.summable.comp_injective Sum.inr_injective
  rw [nativePositionPlaneOrdinaryShellContact_eq_cutSeries]
  refine Eq.trans ?_ ((Summable.tsum_sum (f := read) hCarry hWick).symm.trans h.tsum_eq)
  congr 1
  refine Eq.trans ?_ (hWick.tsum_sigma.trans hWick.sigma.tsum_sigma).symm
  rfl

/-- The signed pure quartic contact reads the canonical prescribed quartic
on the same prefix, before the outgoing field division. -/
theorem nativePositionPureShellTaylorContact_eq_prescribedQuartic_of_symbolInv_atRatio
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q z : Fin (j+1) → ℂ)
    (U : NativePositionWords labels) (d : ℂ) :
    let geom := nativePositionShellGeometryPAtRatio D j (z ⟨j, Nat.lt_succ_self j⟩)
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom U
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    (∀ l, IsFiniteMeasure (F l).variation) →
    PlaneLeafSymbolInv D deg col dirs F j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) K →
    ((packet7C3Parameters D).sqrtDisc : ℂ)^2 *
      nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP d 1 U 0
        (.inr nativePositionLocalQuarticColors) =
      criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix q)
        (criticalExtendComplexPrefix z) j := by
  intro geom deg col dirs F K hFinite hInv
  letI : ∀ l, IsFiniteMeasure (F l).variation := hFinite
  let s := infraredScale D.shell (j+1)
  let C : ℂ := ((packet7C3Parameters D).sqrtDisc : ℂ)^2
  have hC : C ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (packet7C3Parameters D).sqrtDisc_pos.ne')
  have h := planeQuarticContact_hasSum_of_symbolInv D deg col dirs F
    (nativePositionOrdinaryUntrimmedTrim labels) K j s hInv
  have h' := (h.mul_left C⁻¹).congr_fun (fun l => show
      nativePositionContactAmplitude (m := 0) (nativePositionOrdinaryUntrimmedTrim labels l)
        nativePositionTrimGeometryP (col l) 1 (F l) (.inr nativePositionLocalQuarticColors) =
      C⁻¹ * (C * _) by rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul])
  rw [nativePositionShellTaylorContacts_eq_of_untrimmedHasSum_atGeometry labels geom U _ d _ h']
  change C * (C⁻¹ * (K.localReadout s).quartic) = _
  rw [← mul_assoc, mul_inv_cancel₀ hC, one_mul]
  rw [criticalComplexPrescribedQuartic, sourceRGAction_localPart_mk]

/-- The signed pure second-slope contact reads the canonical prefix scalar
on the same prescribed geometry. The outgoing divisor is still one. -/
theorem nativePositionPureShellTaylorContact_eq_prefixScalar_of_symbolInv_atRatio
    [Countable (I 0)] (D : AdaptedInfraredCutoffData) (j : ℕ) (q z : Fin (j+1) → ℂ)
    (U : NativePositionWords labels) (d : ℂ)
    {κm ρm sm rm R : ℝ} (hκm : 0 < κm) (hρm : 0 < ρm) (hsm : 0 < sm) (hrm : 0 < rm)
    (hR : 0 ≤ R) (hp : momentumNorm (D.A ((packet7C3Parameters D).chart (0, 1))) ≤ R) :
    let geom := nativePositionShellGeometryPAtRatio D j (z ⟨j, Nat.lt_succ_self j⟩)
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom U
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κm ρm sm rm dirs F < ⊤ →
    PlaneLabelSizeData D deg dirs F R →
    PlaneLeafSymbolInv D deg col dirs F j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) K →
    ∀ {κ ρ : ℝ}, 0 < κ → 0 < ρ → K.FiniteAt κ ρ (infraredScale D.shell (j+1)) →
    K.ReferenceSymbolPhaseAt .quarterTurn D j → K.ReferenceSymbolPhaseAt .reflection D j →
    -(Complex.I * nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP d 1 U 0
      (nativePositionKineticLabel true 1)) = criticalComplexPrefixScalar D j (q, z) := by
  intro geom deg col dirs F K hNeutral hmass hsize hInv κ ρ hκ hρ hK hrot href
  have hDeg (l : Indices) : 0 < deg l := by
    cases l with
    | inl l => exact labels.positive 0 l
    | inr x => exact x.2.val.degree_pos
  have h := planeKineticContact_hasSum_prefixScalar_of_symbolInv D j q z deg col dirs F
    (nativePositionOrdinaryUntrimmedTrim labels) hDeg hNeutral
    hκm hρm hsm hrm hR hp hmass hsize hInv hκ hρ hK hrot href
  rw [nativePositionShellTaylorContacts_eq_of_untrimmedHasSum_atGeometry labels geom U _ d _ h,
    ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul, neg_neg]

end TiltedIsing.Impl.Reference.Packet7R1
