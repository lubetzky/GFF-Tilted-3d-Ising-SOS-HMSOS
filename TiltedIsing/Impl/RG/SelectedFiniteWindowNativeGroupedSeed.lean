-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedComparison
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeSeedMeasurePrice
import TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Common grouped seed for the native and auxiliary recursions -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The prepared native seed admits one spatial ceiling before the
degree weight is chosen. -/
theorem selectedFiniteWindow_nativeGroupedSeed_of_cutoffLimits_withFixedSpatialCeiling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ ρ : ℝ, 1 ≤ ρ →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let Q := packet7C3Parameters D
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
      let kin v := (volume.withDensityᵥ (shellInverseFourierInterpolation
        (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
          nativeCenteredKineticPositions
      let tag := auxiliaryCompensatedSectorWord
      let mask L := nativeReceivingLowModeProjection c L 0
      let X L := gmt20NativeShellInput Q c L z
        (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
      ∃ A B : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0,
        (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D) f hf β
          (A f hf β) (B f hf β)) ∧
        let Y := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z
          (g/(Q.discriminant : ℂ)) A kin)
        ∃ (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
          (∀ q E, MeasurableSet E → HasSum (fun p : tag ⁻¹' {q} =>
            (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (Y p.val)) E) (v q E)) ∧
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ 1 1
            (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ENNReal.ofReal (C*‖g‖) ∧
          Tendsto (fun L : ℝ => nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (t*L) κ ρ 1 1
            (fun q => selectedPlaneDirections ∘ q.2.1) (u L-v)) atTop (𝓝 0) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            let w : Window := ⟨D,L,hL,0⟩
            ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k (mask L
              (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
                Fin.elim0 (u L ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord k (mask L (X L))) := by
  classical
  obtain ⟨κ₀,hκ₀,H⟩ := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits_withFixedSpatialCeiling P
  refine ⟨κ₀,hκ₀,?_⟩
  intro ρ hρ
  obtain ⟨d,C,hd,hC,H⟩ := H ρ hρ
  refine ⟨d,C,hd,hC,?_⟩
  intro i g hg κ hκ hκ₀' D c t Q z a kin tag mask X
  let base := nativePositionOrdinaryTrackSeedLabels
  let labels := base.2
  letI : Countable (base.1 0) := inferInstanceAs (Countable NativeCenteredZeroIndex)
  let hdirections (p : base.1 0) (k : Fin (labels.degree 0 p)) :
      (labels.directions 0 p k).length ≤ 2 := by
    change ([] : List (Fin 2)).length ≤ 2
    decide
  obtain ⟨U,V,⟨_,A,hV,hOrders⟩,hRows,_,hPlane,hCompare⟩ := H i g hg κ hκ hκ₀'
  have hRead : ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      letI : Fact (0 < t*L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      (∀ Z, read (mask L Z) = read Z) →
      HasSum (fun p => read (nativeSuccessorPairedJetWord c L (t*L) a
        (labels.colors 0 p) (labels.directions 0 p) (U L 0 p))) (read (mask L (X L))) := by
    filter_upwards [hRows] with L hRow
    intro hL read hMask
    have h := hRow (mul_pos (packet7InitialRadius_half_pos D) hL) 0 read hMask
    simpa only [nativePositionTorusTrackRow, nativePositionTrackLabels, nativePositionTorusTrackTarget,
      ite_eq_left rfl, ite_true, Nat.add_zero, id_eq, labels, base, mask, X] using h
  have hPlaneFin : nativeJetPlaneFamilyMass (labels.degree 0) κ ρ (stagedScale 0)
      (stagedScale 0) (labels.directions 0) (V 0) < ⊤ := by
    simpa only [stagedScale,pow_zero,inv_one] using hPlane.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨u,v,hFibre,hMass,hVar,hMasked⟩ := nativePositionOrdinaryGroupedComparison_of_labelledRows
    labels hdirections D 0 κ ρ hκ.le (zero_lt_one.trans_le hρ) U V X hRead
    (by simpa only [stagedScale, pow_zero, inv_one] using hCompare)
    hPlaneFin
  refine ⟨A,_,hOrders,u,v,?_,?_,?_,hMasked⟩
  · intro q E hE
    let p (i : base.1 0) : SectorWord 0 :=
      ⟨(nativePositionGroupedWordIndex labels hdirections i).1.val,
        (nativePositionGroupedWordIndex labels hdirections i).2,Fin.elim0⟩
    let e := auxiliaryCompensatedWordNativeEquiv
    have htag (l : AuxiliaryCompensatedWord) : tag l = p (e l) := by
      change auxiliaryCompensatedSectorWord l = p (e l)
      rw [auxiliaryCompensatedSectorWord_eq_native]
      rfl
    let lift := e.subtypeEquiv (p := fun l => l ∈ tag ⁻¹' {q}) (q := fun l => l ∈ p ⁻¹' {q})
      (fun l => by change tag l = q ↔ p (e l) = q; rw [htag])
    refine (lift.hasSum_iff.mpr (hFibre q E hE)).congr_fun fun l => ?_
    symm
    change (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
      (show p (e l.val) = q from (lift l).property)) (V 0 (e l.val))) E =
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) (show tag l.val = q from l.property))
          (nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z (g/(Q.discriminant : ℂ)) A kin) l.val)) E
    rw [← hV]
    apply congrArg (fun μ : VM q.1 0 => μ E)
    unfold nativeSeedOnAuxiliaryWords
    exact (cast_cast _ _ _).symm
  · have hMass' : nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ 1 1
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ 1 1 (labels.directions 0) (V 0) := by
      simpa only [stagedScale,pow_zero,inv_one] using hMass
    exact hMass'.trans hPlane
  · simpa only [stagedScale,pow_zero,inv_one] using hVar

/-- The native prepared seed has a grouped torus representative that
approaches the very same signed plane fibres used by the cutoff-first
auxiliary seed. Its coordinate series reads the native receiving mask. -/
theorem selectedFiniteWindow_nativeGroupedSeed_of_cutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let Q := packet7C3Parameters D
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
      let kin v := (volume.withDensityᵥ (shellInverseFourierInterpolation
        (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
          nativeCenteredKineticPositions
      let tag := auxiliaryCompensatedSectorWord
      let mask L := nativeReceivingLowModeProjection c L 0
      let X L := gmt20NativeShellInput Q c L z
        (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
      ∃ A B : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0,
        (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D) f hf β
          (A f hf β) (B f hf β)) ∧
        let Y := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z
          (g/(Q.discriminant : ℂ)) A kin)
        ∃ (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
          (∀ q E, MeasurableSet E → HasSum (fun p : tag ⁻¹' {q} =>
            (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (Y p.val)) E) (v q E)) ∧
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ 1 1
            (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ENNReal.ofReal (C*‖g‖) ∧
          Tendsto (fun L : ℝ => nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (t*L) κ ρ 1 1
            (fun q => selectedPlaneDirections ∘ q.2.1) (u L-v)) atTop (𝓝 0) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            let w : Window := ⟨D,L,hL,0⟩
            ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k (mask L
              (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
                Fin.elim0 (u L ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord k (mask L (X L))) := by
  obtain ⟨κ₀,hκ₀,H⟩ := selectedFiniteWindow_nativeGroupedSeed_of_cutoffLimits_withFixedSpatialCeiling P
  obtain ⟨d,C,hd,hC,h⟩ := H ρ hρ
  exact ⟨d,C,κ₀,hd,hC,hκ₀,h⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
