-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPlaneSuccessorSymbol
import TiltedIsing.Impl.RG.SelectedFiniteWindowNeutralPreparedFibre
import TiltedIsing.Impl.Reference.PlaneContactsNeutral
import TiltedIsing.Impl.Reference.PlaneLabelMassPlane
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCanonicalBounds
import all TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeMass

/-! # Symbol, size and charge on the next pure grouped plane table -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem prescribedGroupedStep_neutral
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (q : ℂ)
    (U : SelectedPlaneWords) (v : ∀ p : SectorWord 0, VM p.1 0) :
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
    let A := nativePositionPrescribedQuarticContacts D q 0
    (∀ p, PlaneFlavourNeutral D (K p).colors ∨ Y p = 0) →
    StagedOrdinaryGroupedPlaneStep D z ζ j U A v →
    ∀ p, PlaneFlavourNeutral D (Prod.fst ∘ p.2.1) ∨ v p = 0 := by
  intro I K Y A hCuts hStep
  have hAtom (p : NativePositionLocalLabel 0) :
      PlaneFlavourNeutral D (nativePositionLocalWordLabels.colors 0 p) ∨ A p = 0 := by
    classical
    rcases p with x | β
    · exact Or.inr rfl
    · by_cases h : β = nativePositionLocalQuarticColors
      · subst β
        exact Or.inl (planeFlavourNeutral_localQuarticColors D)
      · exact Or.inr (by simp only [A, nativePositionPrescribedQuarticContacts, Fin.cases_zero,
          h, if_false])
  let trim (p : I) := (K p).trim
    (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
  let labels := nativePositionLocalWordLabels
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
  let colors : ∀ p : S, Fin (f p) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr l => labels.colors 0 l
  let d : ∀ p : S, Fin (f p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr l => labels.directions 0 l
  let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let p (b : S) : SectorWord 0 :=
    ⟨f b, (fun l => (colors b l, receiverJet (d b l) (hd b l))), Fin.elim0⟩
  let row : ∀ b : S, VM (f b) 0
    | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y b
    | .inr l => VectorMeasure.dirac 0 (A l)
  have hNeutral (b : S) : PlaneFlavourNeutral D (Prod.fst ∘ (p b).2.1) ∨ row b = 0 := by
    rcases b with ⟨k,t⟩ | l
    · change PlaneFlavourNeutral D (K k).colors ∨
        nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y ⟨k,t⟩ = 0
      exact (hCuts k).imp_right (fun h => by simp [nativePositionTrimFamily, h, NativePositionTrim.measure_zero])
    · change PlaneFlavourNeutral D (labels.colors 0 l) ∨ VectorMeasure.dirac 0 (A l) = 0
      exact (hAtom l).imp_right (fun h => by simp [h])
  exact finiteWindowPreparedFibre_neutral_or_zero_of_setwise D p row v hNeutral hStep

/-- The pure grouped successor renews the symbol, size and charge
invariant, including the first step from the prescribed quartic seed. -/
theorem selectedStagedPureData_succ_of_groupedStep
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ ε > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (q z : ℕ → ℂ)
      (j : ℕ) (κ a ρ : ℝ) (U : SelectedPlaneWords) (v : ∀ p : SectorWord 0, VM p.1 0),
      let D := packet7C3SelectedChart P i
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
      let trim (p : I) := (K p).trim
        (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
      let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (z j)) U p.2
      let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
      let labels := nativePositionLocalWordLabels
      let f' : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
      let d' : ∀ p : S, Fin (f' p) → List (Fin 2)
        | .inl p => (trim p.1).directions p.2
        | .inr l => labels.directions 0 l
      let ζ := 1+z (j+1)
      let A := nativePositionPrescribedQuarticContacts D (q (j+1)) 0
      let row : ∀ p : S, VM (f' p) 0
        | .inl p => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y p
        | .inr l => VectorMeasure.dirac 0 (A l)
      let R := stagedScale j
      let R' := stagedScale (j+1)
      (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
      0 < κ → 2 * planeRhoFloor support ≤ a → a ≤ ρ →
      (∀ p, PlaneFlavourNeutral D (K p).colors ∨ Y p = 0) →
      nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R d Y < ⊤ →
      PlaneLeafSymbolInv D (fun p => (K p).degree) (fun p => (K p).colors) d Y j
        (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
        (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
          (JetKernel.zero D.shell.p) z true j) →
      StagedOrdinaryGroupedPlaneStep D (z j) ζ j U A v →
      nativeJetPlaneFamilyMass f' κ ρ R' R' d' row < ⊤ →
      nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ R' R'
        (fun p => selectedPlaneDirections ∘ p.2.1) v < ⊤ →
      StagedOrdinaryPurePlaneData D q z (j+1) v := by
  obtain ⟨κB,c₁,cΓ,hκB,hc₁,hcΓ,HB⟩ := selectedPrescribedPure_shellBounds_of_smallRatio P
  obtain ⟨κK,ρK,ε,hκK,hρK,_,hε,_,HK⟩ :=
    prescribedPure_canonicalBounds_of_prefixGuards hκB hc₁ hcΓ 0 le_rfl
  refine ⟨ε,hε,?_⟩
  intro i q z j κ a ρ U v D I K d trim Y S labels f' d' ζ A row R R'
    hq hz hκ ha haρ hNeutral hMass hSymbol hStep hRows hOut
  have hρFloor := planeRhoFloor_pos support
  have ha' : 0 < a := by linarith
  have hρ' : 0 < ρ := ha'.trans_le haρ
  have hz' (k : ℕ) (hk : k ≤ j+1) : ‖z k‖ ≤ 1/96 :=
    (hz k hk).trans (by norm_num)
  have hznext := hz (j+1) le_rfl
  have hζ : ζ ≠ 0 := by
    intro h
    have hzEq : z (j+1) = -1 := eq_neg_of_add_eq_zero_right h
    rw [hzEq, norm_neg, norm_one] at hznext
    norm_num at hznext
  have hDiv : ‖ζ⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hLower : 1/2 ≤ ‖ζ‖ := by
      have h := norm_sub_le ζ (z (j+1))
      rw [show ζ - z (j+1) = 1 by dsimp [ζ]; ring, norm_one] at h
      linarith
    rw [inv_le_comm₀ (norm_pos_iff.mpr hζ) (by norm_num)]
    simpa using hLower
  let Q := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
    (JetKernel.zero D.shell.p) z true j
  have hKernel :
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let G := sourceRGIntegration D (criticalComplexShells D z true)
      let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0,0,q k⟩, fun k => 1+z (k+1)⟩
      G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j) = Q := by
    intro sampling G H
    let _ : JetSamplingKernel := sampling
    exact congrArg (G.integration j) (prescribedPure_flowInput_eq D q z j)
  obtain ⟨_,_,_,_,_,hK,_,_,hNorm⟩ := HK D q z j hq
    (fun k hk => hz' k (Nat.le_succ_of_le hk)) (fun k hk => HB i z k (hz' k (Nat.le_succ_of_le hk)))
  rw [hKernel] at hK hNorm
  obtain ⟨hKN,hTrim⟩ := hNorm (hz' _ le_rfl)
  let η := 2 * infraredScale D.shell (j+1)
  let C := max 1 (planeSlotConst D * (2 * D.shell.dStar.val))
  have hη : 0 ≤ η := mul_nonneg (by norm_num) (div_pos D.shell.dStar.property (by positivity)).le
  have hηeq : η = 2 * D.shell.dStar.val * (R/2) := by
    change 2 * infraredScale D.shell (j+1) = _
    rw [← stagedScale_succ]
    simp [infraredScale, stagedScale, div_eq_mul_inv, mul_assoc]
  have hScale : planeSlotConst D * η ≤ C * (R/2) := by
    rw [hηeq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (half_pos (stagedScale_pos j)).le
  have hFloor : planeRhoFloor support ≤ a/2 := by linarith
  have hC : C^2 ≤ a/2 := planeSlotConst_selected_sq_le P i hFloor
  have hCharge := prescribedGroupedStep_neutral D (z j) ζ j (q (j+1)) U v hNeutral hStep
  have hRowsLower := (planeFamilyMass_mono_degreePrice f' d' row ha'.le haρ
    (stagedScale_pos (j+1))).trans_lt hRows
  refine ⟨?_,?_,fun p => hCharge ⟨p.1.val,p.2,Fin.elim0⟩⟩
  · exact planeLeafSymbolInv_stagedGroupedPure_succ_of_untrimmed D q z j U v
      hκ ha' (stagedScale_pos j) hη (le_max_left ..) hScale hC le_rfl hκK hρK
      hζ hDiv hK hKN hTrim hNeutral hMass hSymbol hStep hRowsLower
  · let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
    have he : Function.Injective e := by
      rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
      have hm' : n = m := congrArg Sigma.fst h
      subst m
      have hpq : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
      subst q
      rfl
    have hWord := ENNReal.tsum_comp_le_tsum_of_injective he
      (fun p : SectorWord 0 => nativePositionPlaneLabelMass κ ρ R'
        (selectedPlaneDirections ∘ p.2.1) (v p))
    exact planeLabelSizeData_of_inputMass D (fun p : SelectedScalarInputWord => p.1.val)
      (fun p => selectedPlaneDirections ∘ p.2) (fun p => v (e p)) (j+1) hκ.le hρ'
      (fun p => p.1.property.2) (fun _ _ => selectedPlaneDirections_length_le_two _)
      (hWord.trans_lt hOut).ne (hC.trans (by linarith))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
