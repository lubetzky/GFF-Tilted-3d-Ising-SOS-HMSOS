-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthPlaneNeutral
public import TiltedIsing.Impl.RG.RouteBReferenceMarkedReceivingTrim
import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The centered receiving symbol represents the next native birth words.
Reapply the incoming divisor of the successor shell to obtain its carry
invariant. -/
theorem shortLag_birthReceivingCarry_succ_of_centeredSymbol
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (K J : JetKernel D.shell.p) {κ ρ r C : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r) (hC : 1 ≤ C)
    (hPrice : planeSlotConst D * (2 * infraredScale D.shell (t+n)) ≤ C * (r/2))
    (hDegree : C ^ 2 ≤ ρ) :
    let j := t+n
    let χ := decide (w = 1)
    let L := (nativePositionPlaneBirthLabels χ t n).2
    let U := nativePositionPlaneBirthTrack D g w t seed n
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    let L' := (nativePositionPlaneBirthLabels χ t (n+1)).2
    let U' := nativePositionPlaneBirthTrack D g w t seed (n+1)
    let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
    PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j c K →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ M l = 0) →
    (∀ l k, (dirs l k).length ≤ 2) → nativeJetPlaneFamilyMass deg κ ρ r r dirs M < ⊤ →
    (∀ f, c f ≠ 0) → PlaneRowsNeutral D L' U' → J.ReferenceFlavorNeutral →
    (∀ d (β : Fin (d+2) → Fin 4) (p : Fin (d+2) → ℝ × ℝ),
      (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell (j+1)) →
      (∑ l, infraredPhysicalMomenta D.shell.p β p l) = 0 →
      J.symbol (d+1) β p = (nativeDivisor D g (j+1))⁻¹ ^ ((d+2)/2) *
        (K.symbol (d+1) β p - if d = 0 then K.symbol (d+1) β 0 else 0)) →
    PlaneLeafSymbolInv D (L'.degree 1) (L'.colors 1) (L'.directions 1)
      (fun l => markedPush (nativePositionMarkedUntrimmedDegree L')
        (nativePositionMarkedUntrimmedRows L' D g (j+1) U') (.inl l)) (j+1) c
        J := by
  intro j χ L U deg col dirs M L' U' c hK hNeutral hDirs hMass hc hNext hJN hEq
  let _ (m : Fin 2) : Countable ((nativePositionPlaneBirthLabels χ t n).1 m) :=
    shortLag_nativeBirthLabels_countable χ t n m
  let M' : ∀ l, VectorMeasure ((Fin (L'.degree 1 l) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    markedPush (L'.degree 1) (U' 1)
  let a (l : _) := (nativeDivisor D g (j+1))⁻¹ ^ (L'.degree 1 l / 2)
  have hRows (l : _) : markedPush (nativePositionMarkedUntrimmedDegree L')
      (nativePositionMarkedUntrimmedRows L' D g (j+1) U') (.inl l) =
        a l • M' l :=
    VectorMeasure.map_smul _
  simp only [hRows]
  intro d β p hp hcons
  by_cases hβ : (∑ l, referenceFlavorCharge (β l)) = 0
  · have hScale : 2 * infraredScale D.shell (j+1) ≤ 2 * infraredScale D.shell j := by
      have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
      rw [infraredScale_succ]
      exact mul_le_mul_of_nonneg_left (half_le_self hs.le) (by norm_num)
    rw [hEq d β p hp hcons]
    have h : HasSum (fun l => c (d+2) * planeLabelTerm D (L'.degree 1)
        (L'.colors 1) (L'.directions 1) M' (d+2) l β p)
        (K.symbol (d+1) β p - if d = 0 then K.symbol (d+1) β 0 else 0) :=
      routeB_markedShellRows_hasSum_of_symbolInvariant_and_mass D g j L U K c
        hκ hρ hr hC hPrice hDegree d β p (hc _) (fun l => (hp l).trans_le hScale) hcons
        (fun _ => hβ) hK hNeutral hDirs hMass
    let ζ := (nativeDivisor D g (j+1))⁻¹ ^ ((d+2)/2)
    refine (h.mul_left ζ).congr_fun fun l => ?_
    change c (d+2) * planeLabelTerm D (L'.degree 1) (L'.colors 1) (L'.directions 1)
        (fun l => a l • M' l) (d+2) l β p =
      ζ * (c (d+2) * planeLabelTerm D (L'.degree 1) (L'.colors 1) (L'.directions 1) M' (d+2) l β p)
    letI : IsFiniteMeasure (M' l).variation := complexMeasure_isFiniteMeasure_variation _
    rw [planeLabelTerm_smul_label D (L'.degree 1) (L'.colors 1) (L'.directions 1)
      M' a (d+2) l β p]
    by_cases hl : L'.degree 1 l = d+2
    · rw [show a l = ζ by simp only [a, ζ, hl]]
      ring
    · rw [planeLabelTerm_of_deg_ne D _ _ _ _ _ l β p hl, mul_zero, mul_zero, mul_zero]
  · rw [hJN.symbol_eq_zero β p hβ]
    refine hasSum_zero.congr_fun fun l => ?_
    have hRow : PlaneFlavourNeutral D (L'.colors 1 l) ∨ (a l • M' l) = 0 :=
      (hNext 1 l).imp_right (fun h => by simp [M', markedPush, h])
    rw [planeLabelTerm_eq_zero_of_not_neutral D _ _ _ _ _ l hRow β p hβ, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
