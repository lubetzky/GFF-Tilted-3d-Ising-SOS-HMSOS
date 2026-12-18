-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryTrack
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTrackGrouping
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOrdinarySuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowNeutralPreparedFibre
import TiltedIsing.Impl.RG.RouteBReferenceSelectedNativeGuards
import all TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Setwise generated ordinary words from the derivative-labelled plane track -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The derivative seed adds a finite contact family to the countable
bare orders. Every recursive native label remains countable. -/
theorem packet9RouteB_derivativeTrackLabels_countable (j : ℕ) (m : Fin 2) :
    Countable ((nativePositionTrackLabels packet9RouteBDerivativeSeedBase j).1 m) := by
  induction j generalizing m with
  | zero =>
    change Countable (packet9RouteBBareSeedSector m ⊕ NativePositionLocalLabel m)
    fin_cases m
    · change Countable (Packet9RouteBBareSeedIndex ⊕ NativePositionLocalLabel 0)
      infer_instance
    · change Countable (PEmpty ⊕ NativePositionLocalLabel 1)
      infer_instance
  | succ j ih =>
    let base := nativePositionTrackLabels packet9RouteBDerivativeSeedBase j
    letI (m : Fin 2) : Countable (base.1 m) := ih m
    change Countable (NativePositionShellLabel base.2 (C := NativePositionLocalLabel) m)
    exact Countable.of_equiv _ (positionShellLabelEquiv base.2 (C := NativePositionLocalLabel) m)

/-- Group the actual incoming derivative-labelled plane rows, then form
the signed setwise-generated ordinary successor at the same price.
The outgoing table here is the untrimmed occurrence sum. -/
theorem packet9RouteB_derivativeOrdinarySuccessor_of_trackMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ t Γ κ₀ : ℝ, 0 < t ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ ρ C : ℝ) (j M : ℕ)
        (v : NativePositionWords packet9RouteBDerivativeSeedBase.2),
        let D := packet7C3SelectedChart P i
        let base := packet9RouteBDerivativeSeedBase
        let Y := nativePositionPlaneTrack base D g 1 0 v
        let L := (nativePositionTrackLabels base j).2
        let R := ((2 : ℝ)^j)⁻¹
        let hd := nativePositionTrackLabels_directions_length_le_two base
          packet9RouteB_derivativeSeedBase_directions_le_two j 0
        let label (l : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
          let p := nativePositionGroupedWordIndex L hd l
          ⟨p.1.val,p.2,Fin.elim0⟩
        0 ≤ κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ → 0 ≤ C → t*C < 1/2 →
        ‖nativeStepRatio D g j‖ ≤ 1/9 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/9 →
        (∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨ Y j 0 l = 0) →
        nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (Y j 0) ≤ ENNReal.ofReal C →
        ∃ U V : SelectedPlaneWords,
          (∀ q : SectorWord 0, ∀ E, MeasurableSet E →
            HasSum (fun l : label ⁻¹' {q} => (cast
              (congrArg (fun y : SectorWord 0 => VM y.1 0) (show label l.val = q from l.property))
              (Y j 0 l.val)) E) (U q.1 0 q.2.1 q.2.2 E)) ∧
          (∀ q : SectorWord 0, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨ U q.1 0 q.2.1 q.2.2 = 0) ∧
          (let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
           let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
           let μ (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
           let R := ((2 : ℝ)^j)⁻¹
           nativeJetPlaneFamilyMass (fun x => (p x).1) κ (3*ρ/4) R R
             (fun x => selectedPlaneDirections ∘ (p x).2.1) μ < ⊤ ∧
           ∀ q E, MeasurableSet E → HasSum (fun x : p ⁻¹' {q} =>
             (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (μ x.val)) E)
             (V q.1 0 q.2.1 q.2.2 E)) ∧
          (∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin 0 → Fin 3)
            (E : Set (Pos f 0)), MeasurableSet E →
            HasSum (fun d : SelectedPlaneShape (m := 0) β =>
              selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) E) (V f 0 β col E)) ∧
          (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
            boundedSourceInputActivity M κ ρ 1 (j+1) (prepared D g (j+1) V) ⟨f,0,p⟩) ≤
            ENNReal.ofReal (8*C + 512*t*C^2 + 8*ρ^2*‖nativeStepRatio D g (j+1)‖) := by
  obtain ⟨t,Γ,κ₀,ht,hΓ,hκ₀,H⟩ := packet9RouteB_generatedOrdinarySuccessor_and_rowMass_of_degreeSum P
  refine ⟨t,Γ,κ₀,ht,hΓ,hκ₀,?_⟩
  intro i g κ ρ C j M v D base Y L R hd label hκ hCap hρ hρΓ hC hSmall hz hz' hNeutral hMass
  let : Countable ((nativePositionTrackLabels base j).1 0) := packet9RouteB_derivativeTrackLabels_countable j 0
  obtain ⟨U,hU,hUcap⟩ := packet9RouteB_groupedOrdinaryTrack_of_planeMass L hd (Y j) κ ρ j M hκ hρ
    (hMass.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨V,hRaw,hV,hVcap⟩ := H i g κ ρ C j M hκ hCap hz hz' hρ hρΓ hC hSmall U (hUcap.trans hMass)
  refine ⟨U,V,hU,?_,hRaw,hV,hVcap⟩
  exact finiteWindowPreparedFibre_neutral_or_zero_of_setwise D label (Y j 0)
    (fun q => U q.1 0 q.2.1 q.2.2) hNeutral hU

/-- The ordinary setwise successor on every depth of the selected
derivative track. The successor's two price requirements are included
before selecting the ordinary track, and its smallness condition reduces
only the final coupling radius. -/
theorem packet9RouteB_selectedDerivativeOrdinarySuccessors_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (cap G : ℝ), 0 < cap →
      ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧ ∃ δ B t : ℝ, 0 < δ ∧ 0 < B ∧ 0 < t ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
          let D := packet7C3SelectedChart P i
          let base := packet9RouteBDerivativeSeedBase
          ∀ (F : RouteBReferenceOrders), F.PinnedViaUV D →
          ∃ v : NativePositionWords base.2,
            let Y := nativePositionPlaneTrack base D g 1 0 v
            (∀ l : NativePositionLocalLabel 0,
              v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) ∧
            (∀ (a : Fin 3 → Fin 2 → ℂ) (hfin) f (hf : 2 ≤ f) (he : Even f)
                (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
              HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
                (prepared D g 0 (packet9RouteBReferencePlaneSeed D g a F hfin) f 0
                  (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E)) ∧
            ∀ j M : ℕ,
              let L := (nativePositionTrackLabels base j).2
              let hd := nativePositionTrackLabels_directions_length_le_two base
                packet9RouteB_derivativeSeedBase_directions_le_two j 0
              let label (l : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
                let p := nativePositionGroupedWordIndex L hd l
                ⟨p.1.val,p.2,Fin.elim0⟩
              (∀ lab : NativePositionLocalLabel 0,
                nativePositionShellTaylorContacts L (nativePositionShellGeometryP D g j)
                  nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
                  nativePositionKineticContacts D g (j+1) 0 lab =
                  nativePositionPrescribedContacts D g 1 (j+1) 0 lab) ∧
              ∃ U V : SelectedPlaneWords,
                (∀ q : SectorWord 0, ∀ E, MeasurableSet E →
                  HasSum (fun l : label ⁻¹' {q} => (cast
                    (congrArg (fun y : SectorWord 0 => VM y.1 0) (show label l.val = q from l.property))
                    (Y j 0 l.val)) E) (U q.1 0 q.2.1 q.2.2 E)) ∧
                (∀ q : SectorWord 0, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨ U q.1 0 q.2.1 q.2.2 = 0) ∧
                (let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
                 let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
                 let μ (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
                 let R := ((2 : ℝ)^j)⁻¹
                 nativeJetPlaneFamilyMass (fun x => (p x).1) κ (3*ρ/4) R R
                   (fun x => selectedPlaneDirections ∘ (p x).2.1) μ < ⊤ ∧
                 ∀ q E, MeasurableSet E → HasSum (fun x : p ⁻¹' {q} =>
                   (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (μ x.val)) E)
                   (V q.1 0 q.2.1 q.2.2 E)) ∧
                (∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin 0 → Fin 3)
                  (E : Set (Pos f 0)), MeasurableSet E →
                  HasSum (fun d : SelectedPlaneShape (m := 0) β =>
                    selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) E) (V f 0 β col E)) ∧
                (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
                  boundedSourceInputActivity M κ ρ 1 (j+1) (prepared D g (j+1) V) ⟨f,0,p⟩) ≤
                  ENNReal.ofReal (8*(B*‖g‖) + 512*t*(B*‖g‖)^2 + 8*ρ^2*‖nativeStepRatio D g (j+1)‖) := by
  obtain ⟨Sa,hSa,Ha⟩ := packet9RouteB_selectedDerivativeOrdinaryTrack_of_proposition10 support hsupport hPrinted
  obtain ⟨Sb,hSb,Hb⟩ := routeB_selectedNativeGuards_of_proposition10 support hsupport hPrinted
  refine ⟨min Sa Sb,lt_min hSa hSb,?_⟩
  intro W b s P hs cap G hcap
  obtain ⟨t,Γ,κ₀,ht,hΓ,hκ₀,H⟩ := packet9RouteB_derivativeOrdinarySuccessor_of_trackMass P
  obtain ⟨κ,hκ,hκCap,ρ,hρone,hρG,d,B,hd,hB,hTrack⟩ :=
    Ha P (hs.trans (min_le_left _ _)) (min cap κ₀) (max G Γ) (lt_min hcap hκ₀)
  obtain ⟨dGuard,hdGuard,hGuard⟩ := Hb P (hs.trans (min_le_right _ _))
  let δ := min (min d dGuard) ((1/2)/(t*B))
  have hδ : 0 < δ := lt_min (lt_min hd hdGuard) (div_pos (by norm_num) (mul_pos ht hB))
  have hρΓ : 16 * Real.sqrt Γ ≤ ρ := by
    have h := Real.sqrt_le_sqrt (le_max_right G Γ)
    linarith [Real.sqrt_nonneg (max G Γ)]
  have hρG' : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left G Γ)) (by norm_num)).trans hρG
  refine ⟨κ,hκ,hκCap.trans (min_le_left _ _),ρ,hρone,hρG',δ,B,t,hδ,hB,ht,?_⟩
  intro i g hg D base F hF
  have hgTrack : ‖g‖ < d := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgGuard : ‖g‖ < dGuard := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsmall : t * (B*‖g‖) < 1/2 := by
    rw [mul_left_comm t B, ← mul_assoc, mul_comm (B*t) ‖g‖, mul_comm B t]
    exact (lt_div_iff₀ (mul_pos ht hB)).mp (hg.trans_le (min_le_right _ _))
  obtain ⟨_,v,hAtoms,hBare,hRun⟩ := hTrack i g hgTrack F hF
  have hz j : ‖nativeStepRatio D g j‖ ≤ 1/9 :=
    ((hGuard i g hgGuard).2.2.2 j).1.trans (by norm_num)
  refine ⟨v,hAtoms,hBare,?_⟩
  intro j M
  refine ⟨(hRun j).2.2.2.2.2,?_⟩
  exact H i g κ ρ (B*‖g‖) j M v hκ.le (hκCap.trans (min_le_right _ _))
    (zero_lt_one.trans_le hρone) hρΓ (by positivity) hsmall (hz j) (hz (j+1))
    (hRun j).2.2.2.2.1 (hRun j).2.2.2.1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
