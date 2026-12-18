-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSuccessor
public import TiltedIsing.Impl.Reference.PlaneNormalizedTrimSymbol
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.Reference.PlanePretrimMassScale
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPlaneSymbol
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneFibreDifference
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Symbol of the grouped plane successor with its restored contacts -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters

/-- The signed grouped successor has the sum of the normalized trimmed
symbol and the restored local symbol. Its finite plane mass pays the bounded
Fourier read on every receiving-word fibre. -/
theorem StagedOrdinaryGroupedPlaneStep.symbolInv_of_trim_and_contacts
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (κ ρ κK ρK : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hκK : 0 ≤ κK) (hρK : 0 < ρK)
    (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ)
    (v : ∀ q : SectorWord 0, VM q.1 0) (c : ℕ → ℂ) (W L : JetKernel D.shell.p)
    (hW : W.FiniteAt κK ρK (infraredScale D.shell (j+1)))
    (hL : L.FiniteAt κK ρK (infraredScale D.shell (j+1)))
    (hStep : StagedOrdinaryGroupedPlaneStep D z ζ j U a v) :
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let col (p : I) := (K p).colors
    let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let degree : S → ℕ := Sum.elim (fun p => f p.1) (labels.degree 0)
    let colors : ∀ p : S, Fin (degree p) → Bool × Bool
      | .inl p => col p.1
      | .inr l => labels.colors 0 l
    let dirs : ∀ p : S, Fin (degree p) → List (Fin 2)
      | .inl p => (trim p.1).directions p.2
      | .inr l => labels.directions 0 l
    let row : ∀ p : S, VM (degree p) 0
      | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y b
      | .inr l => VectorMeasure.dirac 0 (a l)
    let R := stagedScale (j+1)
    nativeJetPlaneFamilyMass degree κ ρ R R dirs row < ⊤ →
    PlaneLeafSymbolInv D (fun p : TrimLabel f d trim => f p.1) (fun p => col p.1) (trimDirs f d trim)
      (trimRows f d Y trim ζ) (j+1) c W →
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0)
      (fun l => VectorMeasure.dirac 0 (a l)) (j+1) c L →
    PlaneLeafSymbolInv D (fun q : SelectedScalarInputWord => q.1.val) (fun q => Prod.fst ∘ q.2)
      (fun q => selectedPlaneDirections ∘ q.2) (fun q => v ⟨q.1.val,q.2,Fin.elim0⟩) (j+1) c (L.add W) := by
  classical
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro I K f col d trim Y labels S degree colors dirs row R hMass hTrim hContact
  let hd : ∀ (p : S) (l : Fin (degree p)), (dirs p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  have hPos (p : S) : 0 < degree p :=
    Sum.rec (fun p => (K p.1).degree_pos) (labels.positive 0) p
  have hEven (p : S) : Even (degree p) :=
    Sum.rec (fun p => (K p.1).degree_even) (labels.even 0) p
  let word (p : S) : SelectedScalarInputWord :=
    ⟨⟨degree p,hEven p,hPos p⟩,fun l => (colors p l,receiverJet (dirs p l) (hd p l))⟩
  let ix := groupedReceivingLabel Fin.elim0
  let tag (p : S) := ix (word p)
  have hOrder (p : S) : ordinaryJetOrder (selectedPlaneDirections ∘ (tag p).2.1) =
      ordinaryJetOrder (dirs p) :=
    Finset.sum_congr rfl fun l _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors p l) (dirs p l) (hd p l))).length_eq
  have hCombined : PlaneLeafSymbolInv D degree colors dirs row (j+1) c (L.add W) := by
    intro n β p hp hCons
    have hs : 0 < infraredScale D.shell (j+1) := div_pos D.shell.dStar.property (by positivity)
    rw [hL.symbol_add hW hκK hρK hs, add_comm (L.symbol (n+1) β p) (W.symbol (n+1) β p)]
    refine (HasSum.sum (f := Sum.elim _ _)
      (hTrim n β p hp hCons) (hContact n β p hp hCons)).congr_fun ?_
    rintro (b | l) <;> rfl
  let via (q : SelectedScalarInputWord) : {b // word b = q} ≃ tag ⁻¹' {ix q} :=
    Equiv.subtypeEquivRight fun b => (groupedReceivingLabel_injective Fin.elim0).eq_iff.symm
  apply planeLeafSymbolInv_of_signedReceivingFibres D degree hEven hPos colors dirs hd row v (j+1) c (L.add W)
  · intro q
    have h := finiteWindowPlaneFibre_variation_sum_lt_top_of_mass κ ρ R hκ hρ (stagedScale_pos (j+1))
      tag hPos dirs row hOrder hMass (ix q)
    rw [← (via q).tsum_eq] at h
    exact h
  · intro q E hE
    unfold StagedOrdinaryGroupedPlaneStep at hStep
    exact (via q).hasSum_iff.mpr (hStep (ix q) E hE)
  · exact hCombined

/-- The pure grouped recurrence preserves the canonical receiving symbol
when its untrimmed cuts represent the prescribed shell and the restored
contact is the prescribed quartic. The outgoing normalization is applied
once in the trim. -/
theorem planeLeafSymbolInv_stagedGroupedPure_succ_of_untrimmed
    (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (v : ∀ l : SectorWord 0, VM l.1 0)
    {κ ρ r Cscale R κK ρK : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale) (hRs : planeSlotConst D * R ≤ Cscale*(r/2))
    (hρCscale : Cscale^2 ≤ ρ/2) (hregion : 2*infraredScale D.shell (j+1) ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
    let K := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
      (JetKernel.zero D.shell.p) z true j
    let ζ := 1+z (j+1)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let cut (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (cut p).degree
    let col (p : I) := (cut p).colors
    let d (p : I) := (cut p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let trim (p : I) := (cut p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (z j)) U p.2
    let labels := nativePositionLocalWordLabels
    let contacts := nativePositionPrescribedQuarticContacts D (q (j+1))
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f' : S → ℕ := Sum.elim (fun p => f p.1) (labels.degree 0)
    let d' : ∀ p : S, Fin (f' p) → List (Fin 2)
      | .inl p => (trim p.1).directions p.2
      | .inr l => labels.directions 0 l
    let row : ∀ p : S, VM (f' p) 0
      | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y b
      | .inr l => VectorMeasure.dirac 0 (contacts 0 l)
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let s := infraredScale D.shell (j+1)
    ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 →
    K.FiniteAt κK ρK s → (K.normalize ζ).FiniteAt κK ρK s →
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK s →
    (∀ p, PlaneFlavourNeutral D (col p) ∨ Y p = 0) →
    nativeJetPlaneFamilyMass (m := 0) f κ ρ r r d Y < ⊤ →
    PlaneLeafSymbolInv D f col d Y j c K →
    StagedOrdinaryGroupedPlaneStep D (z j) ζ j U (contacts 0) v →
    nativeJetPlaneFamilyMass f' κ ρ (stagedScale (j+1)) (stagedScale (j+1)) d' row < ⊤ →
    PlaneLeafSymbolInv D (fun p : SelectedScalarInputWord => p.1.val) (fun p => Prod.fst ∘ p.2)
      (fun p => selectedPlaneDirections ∘ p.2) (fun p => v ⟨p.1.val,p.2,Fin.elim0⟩)
      (j+1) c (G.flowInput D.shell H (JetKernel.zero D.shell.p) (j+1)) := by
  intro sampling G H K ζ I cut f col d trim Y labels contacts S f' d' row c s
    hζ hDiv hK hKN hTrim hNeutral hMass hInv hStep hOut
  let _ : JetSamplingKernel := sampling
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hc (n : ℕ) : c (n+2) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    change packet7C3SeedPhysicalFactor D (n+2) ≠ 0
    have hbase := packet7C3PositionScale_pos D
    have hscale : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
    unfold packet7C3SeedPhysicalFactor
    exact (mul_pos (pow_pos hbase _) (pow_pos (div_pos (Real.sqrt_pos.mpr hscale) hbase) _)).ne'
  have hKNatural : K.ReferenceFlavorNeutral := (coefficientRgComplexReferenceFlavorNeutral D q z j).2
  have hNormMass := (nativeJetPlaneFamilyMass_half_normalize_le f κ ρ r hρ.le hr d Y
    ζ hDiv).trans_lt (ENNReal.mul_lt_top (by norm_num) hMass)
  have hUnnormMass := (nativeJetPlaneFamilyMass_half_normalize_le f κ ρ r hρ.le hr d Y
    1 (by norm_num)).trans_lt (ENNReal.mul_lt_top (by norm_num) hMass)
  simp only [inv_one,one_pow,one_smul] at hUnnormMass
  have hd (p : I) (k : Fin (f p)) : (d p k).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hTrimSymbol := planeLeafSymbolInv_normalized_trim D f col d Y trim ζ hζ K j c hc hInv hNeutral hKNatural
    hκ (half_pos hρ) hr (fun p => (cut p).degree_pos) hd hUnnormMass hNormMass hR hCscale hRs
    hρCscale hregion hκK hρK hK hKN hTrim
  let L := jetLocalQuartic D.shell.p (q (j+1))
  have hL : L.FiniteAt κK ρK s :=
    (jetLocalQuartic_isOnsite _ _).finiteAt_of_degree_bound 4
      (fun n hn a x => by simp [jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]) κK ρK s
  have hLocal := nativePositionPrescribedQuarticContacts_symbolInv D (q (j+1)) (j+1)
  have hOutSymbol := StagedOrdinaryGroupedPlaneStep.symbolInv_of_trim_and_contacts D (z j) ζ j
    κ ρ κK ρK hκ.le hρ hκK.le hρK U (contacts 0) v c _ L hTrim hL hStep hOut hTrimSymbol hLocal
  exact (pureFlowInput_succ_eq_prescribedUnrescaled_trim D q z j).symm ▸ hOutSymbol

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
