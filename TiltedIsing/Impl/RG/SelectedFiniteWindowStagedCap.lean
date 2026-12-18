-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapChecklist
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedMovingActivity
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCanonicalBounds
public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact

/-! # Grouped plane recurrence for the stopped staged cap -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3

/-- Positive-depth auxiliary rows at the reserved degree weight, together
with a common period-independent envelope and signed wordwise convergence. -/
@[expose] noncomputable def StagedOrdinaryAuxiliaryState
    (w : Window) (g κ ρ ρplus : ℝ) (j : ℕ) (t : ℝ≥0∞)
    (a : ℝ → ∀ y : SectorWord 0, VM y.1 0) (v : ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  let Side := {B : ℝ // 0 < B}
  let l : Filter Side := comap Subtype.val atTop
  let mass (B : Side) := WordMassAt w κ j B.val B.property
  0 < j ∧ 2 * (Fintype.card SelectedPlaneLeg : ℝ) * ρ ≤ ρplus ∧
    (∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, RowsAt w g κ ρplus j B hB t t (a B)) ∧
    ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
      (∑' p, envelopeActivity ρ 1 j E p) ≤ t ∧
      (∀ᶠ B in l, ∀ p, mass B (a B.val) p ≤ E p ∧ mass B v p ≤ E p) ∧
      (∀ p, Tendsto (fun B => mass B (a B.val - v) p) l (𝓝 0))

/-- The reserved auxiliary state supplies convergence at fixed window and
ratio for the total signed difference activity. -/
theorem StagedOrdinaryAuxiliaryState.activity_tendsto
    {w : Window} {g κ ρ ρplus : ℝ} {j : ℕ} {t : ℝ≥0∞} (ht : t < ⊤)
    {a : ℝ → ∀ y : SectorWord 0, VM y.1 0} {v : ∀ y : SectorWord 0, VM y.1 0}
    (h : StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t a v) :
    Tendsto (fun B : {B : ℝ // 0 < B} =>
      ∑' p, envelopeActivity ρ 1 j (WordMassAt w κ j B.val B.property (a B.val - v)) p)
      (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨_,_,_,E,_,hE,hBounds,hDiff⟩ := h
  exact activity_tendsto_of_movingWords w κ ρ j a v E (hE.trans_lt ht) hBounds hDiff

/-- Both plane tracks use this signed grouped step, including the
reanchored singleton and the same restored contact input at each depth. -/
@[expose] noncomputable def StagedOrdinaryGroupedPlaneStep
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ)
    (v : ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let trim (p : I) := (K p).trim
    (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
  let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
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
    | .inr l => VectorMeasure.dirac 0 (a l)
  ∀ q E, MeasurableSet E → HasSum (fun b : p ⁻¹' {q} =>
    (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) b.property) (row b.val)) E) (v q E)

/-- The symbol, size and charge data used to recover the pure reference
read on conserving momenta from the grouped parent words. -/
@[expose] noncomputable def StagedOrdinaryPurePlaneData
    (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ)
    (v : ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  let G := sourceRGIntegration D (criticalComplexShells D z true)
  let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let V := G.flowInput D.shell H (JetKernel.zero D.shell.p) j
  let f (p : SelectedScalarInputWord) := p.1.val
  let col (p : SelectedScalarInputWord) := Prod.fst ∘ p.2
  let dirs (p : SelectedScalarInputWord) := selectedPlaneDirections ∘ p.2
  let U (p : SelectedScalarInputWord) := v ⟨f p,p.2,Fin.elim0⟩
  PlaneLeafSymbolInv D f col dirs U j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) V ∧
    PlaneLabelSizeData D f dirs U (2 * infraredScale D.shell j) ∧
    ∀ p, PlaneFlavourNeutral D (col p) ∨ U p = 0

/-- The plane budget is carried on aligned grouped recurrences. Their
positive-depth relevant words coincide, and the signed actual contacts
supply the restored atoms on both tracks. -/
@[expose] noncomputable def StagedOrdinaryGroupedPlaneBudget
    (w : Window) (g κ' ρ A Kq : ℝ)
    (v : ℕ → ∀ y : SectorWord 0, VM y.1 0) : Prop := by
  classical
  let seedRead (p : SelectedScalarInputWord) :=
    nativePositionContactAmplitude
      (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
        (nativePositionSourceDegree_le 0))
      nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v 0 ⟨p.1.val,p.2,Fin.elim0⟩)
      (.inr nativePositionLocalQuarticColors)
  exact StagedOrdinaryPlaneBudget w g κ' ρ A v ∧
  ∃ (q : ℕ → ℂ) (pure : ℕ → ∀ y : SectorWord 0, VM y.1 0),
    StagedOrdinaryPlaneBudget w g κ' ρ A pure ∧
    Summable seedRead ∧ q 0 = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * (∑' p, seedRead p) ∧
    (∀ p : SectorWord 0, pure 0 p =
      if h : p.1 = 4 then
        if (Prod.fst ∘ p.2.1 ∘ Fin.cast h.symm = nativePositionLocalQuarticColors) ∧
            (∀ k, selectedPlaneDirections (p.2.1 k) = []) then
          VectorMeasure.dirac 0 (q 0 / ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2)
        else 0
      else 0) ∧
    (∀ j < jointStop w, ‖q j‖ ≤ Kq * |g| ∧ ‖zAt w g j‖ ≤ 1/201 ∧
      StagedOrdinaryPurePlaneData w.D q (zAt w g) j (pure j) ∧
      ∀ p : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ p.2.1) ∨ v j p = 0) ∧
    (∀ j, 0 < j → j < jointStop w → ∀ p : SectorWord 0,
      ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
      v j p = VectorMeasure.dirac 0 (v j p Set.univ) ∧ v j p = pure j p) ∧
    ∀ j, j+1 < jointStop w →
      let U := finiteWindowOrdinaryAsPlaneWords (v j)
      let V := finiteWindowOrdinaryAsPlaneWords (pure j)
      let z := zAt w g j
      let z' := zAt w g (j+1)
      let a (lab : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab p) -
          finiteWindowKineticContacts z' 0 lab
      (∀ lab, Summable (finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab)) ∧
      q (j+1) = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 *
        a (.inr nativePositionLocalQuarticColors) ∧
      StagedOrdinaryGroupedPlaneStep w.D z (1+z') j U a (v (j+1)) ∧
      StagedOrdinaryGroupedPlaneStep w.D z (1+z') j V a (pure (j+1))

/-- The spatial reserve in the grouped plane budget supplies the plane
mass at the working exponent in the staged cap assembly. -/
theorem StagedOrdinaryGroupedPlaneBudget.to_planeBudget
    {w : Window} {g κ κ' ρ A Kq : ℝ} (hκ : κ ≤ κ')
    {v : ℕ → ∀ y : SectorWord 0, VM y.1 0}
    (h : StagedOrdinaryGroupedPlaneBudget w g κ' ρ A Kq v) :
    StagedOrdinaryPlaneBudget w g κ ρ A v := by
  intro j hj
  obtain ⟨hZero,hMass⟩ := h.1 j hj
  refine ⟨hZero, ?_⟩
  refine (ENNReal.tsum_le_tsum fun p => ?_).trans hMass
  by_cases hp : p.1 = 0
  · simp [hZero p hp]
  · have : Nonempty (Fin p.1 ⊕ Fin 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hp⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ' κ hκ (stagedScale j • x))

/-- The grouped stopped-plane comparison supplies the cap assembly on the same window. -/
theorem selectedFiniteWindow_stagedOrdinaryCap_of_groupedChecklist
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (H κ κ' ρ Q c A B Kq : ℝ) (hκκ' : κ ≤ κ') (hH : 0 ≤ H) (hHρ : H ≤ ρ) (hκ : 0 ≤ κ)
    (hQ : 0 ≤ Q) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ d > 0, ∃ C ≥ 0,
      ∀ (u v : Window → ℝ → ℕ → ∀ y : SectorWord 0, VM y.1 0)
        (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinarySeedWinding w g κ ρ B c (u w g) (v w g)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinaryWindingStep w g κ ρ B Q c (u w g) (v w g)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinaryGroupedPlaneBudget w g κ' ρ A Kq (v w g)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinaryFullTransfer w g (u w g)) →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ∀ {m : ℕ} (F : Fourier m) (j : ℕ), j < jointStop w →
            stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
              ENNReal.ofReal (C * |g|) := by
  obtain ⟨d,hd,C,hC,hCap⟩ := selectedFiniteWindow_stagedOrdinaryCap_of_checklist
    P ε hε hsmall H κ ρ Q c A B hH hHρ hκ hQ hc hA hB
  refine ⟨d,hd,C,hC,?_⟩
  intro u v i g hg hSeed hStep hPlane hTransfer
  refine hCap u v i g hg hSeed hStep ?_ hTransfer
  filter_upwards [hPlane] with L hL₀
  intro hL
  filter_upwards [hL₀ hL] with M hM
  exact hM.to_planeBudget hκκ'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
