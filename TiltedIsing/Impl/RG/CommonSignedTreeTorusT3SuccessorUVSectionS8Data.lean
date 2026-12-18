-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneOddVanishing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitRateCappedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyPlaneExitPositiveReindex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalJointMemberInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalFixedActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixPatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSelectorCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSelectedWindows
public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CriticalFlowProposition10
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceMatchedBase
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePlanarSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSelector
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm

/-! # S-8 receiving data and selected native comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3
open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal FirstSourceGaussianBanach Topology
attribute [local instance] siteVacuumRing siteVacuumExternalSMul
local instance s8DataOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))
variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}

/-- Constants and chart estimate selected before the temperature and the physical tuple. -/
structure S8Selection (F : Family) (W : CoefficientRgCompactLiquidWeightSet) where
  (support floorRate s κ decay radius amp cm A H Cd cd : Pos)
  (ρ b Y : ℝ)
  P : VacuumPacketOneMember W support.val s b
  ε : ConditionalRGDegreeParameter
  pressure : VacuumPacketOneOuterPressure P ε
  half : ε.val ≤ 1/2
  scaleCap : s.val ≤ (uvSectionS8JointMemberScaleInverseCap support floorRate).val
  longNativeChartCaps :
    s.val ≤ Classical.choose (physicalTorusUVNativeBudgets_of_supportBound support.val support.property) ∧
    s.val ≤ Classical.choose (physicalTorusUVJetFactors_of_supportBound support.val support.property)
  star : b ≤ 1
  rho : 2 ≤ ρ
  shape : F.D.shapeConstant ≤ H
  cdCap : cd.val ≤ cm.val
  yNonneg : 0 ≤ Y
  ratio : 8 * (ρ * Real.sqrt s.val / radius.val) < 1
  chart : ∀ {C c Z : ℝ}, 0 < C → 0 < c → c ≤ cm.val → 0 ≤ Z →
    UVPlaneChartMassAt F.D P (κ.val + κ.val) decay ρ radius amp C c Z
/-- The marked first-change degree weight of the selected pressure parameter. -/
noncomputable abbrev S8Selection.markDegree (S : S8Selection F W) : Pos :=
  ⟨16/S.ε.val, div_pos (by norm_num) S.ε.property.1⟩

variable (S : S8Selection F W)

/-- Physical points of the selected member, with their sampled frame and jet coordinates. -/
structure S8SelectorPoint (Nseed : ℕ) (β : ℝ) where
  hβ : β ∈ (F.D.slice β).betaRange
  ξ : F.K
  i : W.weights
  y : DressedSourceParameter S.s.val S.b
  tuned : ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β
  sites : ℕ ≃ HexCoord
  T : RGTorusShape
  hT : T ∈ (F.D.slice β).tori
  size : Nseed ≤ T.scale
  shape : rgTorusShapeNorm T ≤ S.H.val
  G : CoefficientRgSampledPhysicalGrid T
  unit : IsUnitTwist G.twist
  frame : LastModeMovingCoordinates T G.twist
  hf : frame.family = S.P.fast i
  member_eq : (hf ▸ frame.member :
    DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = y
  m : ℕ
  ix : Fin m ≃ JetLeg × (Pt ⧸ Γ[T])
section
variable {S : S8Selection F W} {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β)
@[expose] noncomputable def S8SelectorPoint.cert := Classical.choice (propFermionInputCoefficientSplitting
  (F.D.slice β) β p.hβ p.ξ.val (coefficientRgSlopeMemSlice F.range p.ξ.property β))
abbrev S8SelectorPoint.Marked := firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
  (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 < ⊤
@[expose] noncomputable def S8SelectorPoint.kernel (hw : p.Marked) := physicalNativeUVBulkKernel (S.P.O p.i p.y)
  (physicalT2OuterInput p.cert S.P p.i p.y p.sites S.A S.markDegree hw)
@[expose] noncomputable def S8SelectorPoint.input (hw : p.Marked) :=
  PhysicalT2BulkHistory.input (movingNativeChart (S.P.O p.i p.y)) (p.kernel hw) 0
@[expose] def S8SelectorPoint.Finite (hw : p.Marked) := (p.input hw).FiniteAt S.κ S.ρ
  (infraredScale (physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))).shell 0)
end
section
variable {S : S8Selection F W} {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β)

/-- The total projected plane series required by the receiving contract. -/
@[expose] noncomputable def S8SelectorPoint.ReceivingPlane (hw : p.Marked)
    (h : p.Finite hw) (plane : ℕ → Algebra p.G.modes) : Prop :=
  let O := S.P.O p.i p.y
  let D := physicalNativeShellChart (movingNativeChart O)
  let proj := ExteriorAlgebra.map (p.G.projection D 0)
  let planeJet := bilinearForm p.G.modes (Matrix.diagonal
    (physicalT3NativePlanarUVResidualDiagonal p.G O (sourceFastSetup (S.P.fast p.i) p.y)))
  let hρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) S.rho
  HasSum (fun k => proj (plane k))
    (proj (p.G.read D S.κ S.ρ 0 (p.G.periodize D S.κ.property.le hρ 0 (p.input hw) h) - planeJet))

/-- The projected signed limit at each connected order. -/
@[expose] noncomputable def S8SelectorPoint.ReceivingLog
    (r : ℝ) (plane : ℕ → Algebra p.G.modes) : Prop :=
  let O := S.P.O p.i p.y
  let D := physicalNativeShellChart (movingNativeChart O)
  let proj := ExteriorAlgebra.map (p.G.projection D 0)
  let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
  let win := physicalT3UVSignedDerivativeWindow p.cert S.P p.i p.y p.sites p.hT p.G p.frame p.ix
  ∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial p.G D (win r t k))) 𝓕
    (𝓝 (proj (physicalTorusUVSiteFieldLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) r p.G.sites X 0 k - physicalTorusUVSiteLogOrder (F.D.slice β) β
      p.ξ.val p.hT p.G p.frame O (S.P.cut p.i) r p.G.sites X 0 k • 1 - plane k)))

end

section
variable {S : S8Selection F W} {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β)

/-- The signed receiving contract at each finite point of the canonical input. -/
@[expose] noncomputable def S8SelectorPoint.ReceivingSigned (hw : p.Marked)
    (r : p.Finite hw → ℝ) (plane : p.Finite hw → ℕ → Algebra p.G.modes)
    (row : p.Finite hw → ℕ → FiniteVolumeJetIndex Γ[p.T] → ℂ) : Prop :=
  let win := physicalT3UVSignedDerivativeWindow p.cert S.P p.i p.y p.sites p.hT p.G p.frame p.ix
  ∀ h, r h ≠ 0 ∧ p.ReceivingPlane hw h (plane h) ∧
    (∀ k j, Tendsto (fun t => win (r h) t k j) 𝓕 (𝓝 (row h k j))) ∧
    (∀ k n (a : Fin (n + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, row h k ⟨n, a, x⟩ = 0) ∧
    p.ReceivingLog (r h) (plane h)

end

/-- Every physical selector point, finite receiving point and certified receiving tuple. -/
abbrev S8ReceiverTuple (Nseed : ℕ) (β : ℝ) :=
  Σ p : S8SelectorPoint S Nseed β,
    Σ' (hw : p.Marked) (_h₀ : p.Finite hw),
      { values : (p.Finite hw → ℝ) ×
          (p.Finite hw → ℕ → Algebra p.G.modes) ×
          (p.Finite hw → ℕ → FiniteVolumeJetIndex Γ[p.T] → ℂ) //
        p.ReceivingSigned hw values.1 values.2.1 values.2.2 }

namespace S8ReceiverTuple

variable {S} {Nseed : ℕ} {β : ℝ} (x : S8ReceiverTuple S Nseed β)

/-- The physical selector point. -/
abbrev p : S8SelectorPoint S Nseed β := x.1

/-- Finiteness of the marked first-change kernel. -/
abbrev hw : x.p.Marked := x.2.1

/-- The finite point used in the receiving contract. -/
abbrev h₀ : x.p.Finite x.hw := x.2.2.1

/-- The receiving radius as a function of the finite input proof. -/
noncomputable abbrev r : x.p.Finite x.hw → ℝ := x.2.2.2.val.1

/-- The receiving contract's plane series. -/
noncomputable abbrev plane : x.p.Finite x.hw → ℕ → Algebra x.p.G.modes := x.2.2.2.val.2.1

/-- The receiving contract's limiting jet rows. -/
noncomputable abbrev row : x.p.Finite x.hw → ℕ → FiniteVolumeJetIndex Γ[x.p.T] → ℂ :=
  x.2.2.2.val.2.2

/-- The signed receiving contract for the radius, plane series and limiting rows. -/
theorem signed : x.p.ReceivingSigned x.hw x.r x.plane x.row := x.2.2.2.property

end S8ReceiverTuple

variable {Nseed : ℕ} {β : ℝ}

private theorem s8_frameMember_cast {α : Type} (Z : α → Type) {u v : α}
    (h : u = v) (w : Z u) (y : Z v) (hy : (h ▸ w : Z v) = y) :
    Eq.mp (congrArg Z h) w = y := by
  cases h
  exact hy

/-- Construct the physical datum from the selected point and its certified receiving tuple. -/
@[expose] noncomputable def s8DatumOfTuple (x : S8ReceiverTuple S Nseed β) :
    UVSectionS8JointMemberDatum F S.P β Nseed S.H S.floorRate S.Cd S.cd S.Y
      S.κ S.κ S.decay S.ρ S.radius S.amp S.cm :=
  { hSupport := S.support.property
    hFloorRate := S.floorRate.property
    ε := S.ε
    hεHalf := S.half
    pressure := S.pressure
    hScaleCap := S.scaleCap
    hBstar := S.star
    hCd := S.Cd.property
    hcd := S.cd.property
    hY := S.yNonneg
    hβ := x.p.hβ
    ξ := x.p.ξ
    hξ := coefficientRgSlopeMemSlice F.range x.p.ξ.property β
    Q := x.p.cert
    hQ := rfl
    i := x.p.i
    y := x.p.y
    hTuned := x.p.tuned
    sites := x.p.sites
    T := x.p.T
    hT := x.p.hT
    hTScale := x.p.size
    hTShape := x.p.shape
    G := x.p.G
    hGridUnit := x.p.unit
    frame := x.p.frame
    hFrameFamily := x.p.hf
    hScale := rfl
    hStar := rfl
    hFrameMember := by
      exact s8_frameMember_cast (fun z : DressedDispersionSourceFastFamily =>
        DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) x.p.hf x.p.frame.member
        x.p.y x.p.member_eq
    nativeSize := x.p.m
    nativeIx := x.p.ix
    V := x.p.kernel x.hw
    receivingExponent := S.κ
    receivingRadiusScale := S.ρ
    hκ := S.κ.property.le
    hρ := lt_of_lt_of_le (by norm_num) S.rho
    hReceiverPoint := x.h₀
    receiverRadius := x.r
    hReceiverNonzero := (x.signed x.h₀).1
    hPlaneExponent := S.κ.property
    hPlaneSpace := S.κ.property
    hPlaneEqual := rfl
    hPlaneDecay := S.decay.property
    hPlaneρ := S.rho
    hPlaneRadius := S.radius.property
    hPlaneAmplitude := S.amp.property
    hPlaneBudgetCap := S.cm.property
    hPlaneRatio := S.ratio
    hPlaneChartMass := S.chart }

/-- The receiving contract's radius at the tuple's finite point. -/
theorem s8DatumOfTuple_receivingRadius (x : S8ReceiverTuple S Nseed β) :
    (s8DatumOfTuple S x).toPhysicalDatum.receivingRadius = x.r x.h₀ := rfl

/-- The corrected S-8 component rows of the selected receiving tuple. -/
@[expose] noncomputable def S8ReceiverTuple.rows (x : S8ReceiverTuple S Nseed β) :
    UVSectionS8PhysicalRows S.P Γ[x.p.T] :=
  uvSectionS8JointMemberRowsOfDatum (s8DatumOfTuple S x).toPhysicalDatum
    (Classical.decPred _)

/-- The physical section comparison at the receiver's radius. -/
@[expose] noncomputable def S8ReceiverTuple.comparison (x : S8ReceiverTuple S Nseed β) :
    (ℕ × Finset HexVertex) → ℕ → FiniteVolumeJetIndex Γ[x.p.T] → ℂ :=
  uvSectionS8PhysicalComparison (s8DatumOfTuple S x).toPhysicalDatum

/-- The plane rate after transferring the full chart estimate to the half-scale chart. -/
@[expose] noncomputable def S8Selection.planeRate : ℝ :=
  S.decay.val * Real.sqrt (min (1 / (144 * S.H.val)) F.D.cstar)

/-- The factor-two plane budget from the full-scale chart on the selected member. -/
@[expose] noncomputable def S8Selection.planeBudget : ℝ :=
  2 * (Real.exp (S.decay.val * Real.sqrt S.s.val) *
    uvPlaneSeriesConst S.s.val S.radius.val S.ρ
      (6 * S.P.C.externalMass * (S.amp.val / S.Cd.val)) S.Y)

private theorem s8PlaneBudget_nonneg : 0 ≤ S.planeBudget := by
  have hρ : 0 ≤ S.ρ := by linarith [S.rho]
  have hCoef := uvPlaneChartCoef_nonneg hρ S.s.property.le 0
  have hRatio := sub_pos.mpr S.ratio
  have hMass := S.P.C.externalMass_pos
  unfold S8Selection.planeBudget uvPlaneSeriesConst
  have hY := S.yNonneg
  have hs := S.s.property
  have hC := S.Cd.property
  have ha := S.amp.property
  exact mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _)
    (add_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hRatio.le)))
      (mul_nonneg hCoef (by positivity))))

private theorem s8PlaneRate_pos : 0 < S.planeRate := by
  apply mul_pos S.decay.property (Real.sqrt_pos.mpr _)
  exact lt_min (one_div_pos.mpr (mul_pos (by norm_num) S.H.property)) F.D.cstar_pos

local notation "Rows₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8ReceiverTuple.rows sel x)
local notation "T₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

/-- A cap on joint-member datums at the producer's torus floor holds on every
receiving tuple at that floor. -/
theorem s8Input_of_jointMember (Nseed : ℕ) {rate budget : ℝ} {component : Fin 6}
    (hCap : Input (Data := fun β => UVSectionS8JointMemberDatum F S.P β Nseed
      S.H S.floorRate S.Cd S.cd S.Y S.κ S.κ S.decay S.ρ S.radius S.amp S.cm)
      S.P (fun _ d => d.T)
      (fun _ d => uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum (Classical.decPred _))
      S.κ S.ρ S.Cd S.cd rate component budget) :
    Input S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd rate component budget :=
  hCap.mono fun _ h x => h (s8DatumOfTuple S x)

/-- Transfer the selected chart's plane estimate and undo the positive-order shift. -/
theorem s8PlaneExitInput (Nseed : ℕ) :
    exitCapAtWindow S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd S.planeRate S.planeBudget := by
  have hRows := uvSectionS8JointMemberPlaneExitRowsAtWindow (Nseed := Nseed) F S.P
    (floorRate := S.floorRate.val) (Cd := S.Cd.val) (cd := S.cd.val) (Y := S.Y)
    (planeExponent := S.κ.val) (planeSpace := S.κ.val)
    (planeDecay := S.decay.val) (planeρ := S.ρ) (planeRadius := S.radius.val)
    (planeAmplitude := S.amp.val) (planeBudgetCap := S.cm.val) S.H.property S.shape S.κ.property S.κ.property
    S.decay.property S.rho S.radius.property S.amp.property S.cm.property S.ratio S.chart
    S.Cd.property S.cd.property S.cdCap S.yNonneg
  have hκ : (S.κ.val + S.κ.val) / 2 = S.κ.val := by ring
  refine physicalT3_uvSectionS8_exitCapAtWindow_of_jointPlaneExitContract_positiveReindex
    S.P T₈[S,Nseed] Rows₈[S,Nseed]
    S.κ S.ρ S.Cd S.cd S.planeRate S.planeBudget (S.κ.val + S.κ.val) S.planeBudget
    S.planeRate (by rw [hκ]) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) S.rho) S.Cd.property.le
    (s8PlaneBudget_nonneg S) le_rfl (s8PlaneRate_pos S) le_rfl
    (fun _ x => uvSectionS8Component (x.rows S) 5) (fun _ x => (x.rows S).planeExit)
    (fun _ x w _ j => uvSectionS8WindowCut x.p.sites w j.1) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hRows] with β hβ
    intro x I
    rw [hκ]
    exact hβ (s8DatumOfTuple S x) (Classical.decPred _) I
  · intro β x w k j
    have hcut := le_max_right
      (Fintype.card (JetLeg × uvSectionS8WindowSites x.p.sites w)) (j.1 + 2)
    change j.1 + 2 ≤ 2 * max _ _
    omega
  · intro β x w k j hj
    simp [uvSectionS8Component, hj]
  · intro β x w k j hj _
    simp [uvSectionS8Component, uvSectionS8RawComponent, hj]
    rfl
  · intros
    rfl

/-- The exceptional budget is zero and the plane budget is the transferred chart budget. -/
@[expose] noncomputable def s8ComponentBudget (budgets : Fin 6 → ℝ≥0) (l : Fin 6) : ℝ :=
  if l = 3 then 0 else if l = 5 then S.planeBudget else (budgets l : ℝ)

/-- Each selected component budget is nonnegative. -/
theorem s8ComponentBudget_nonneg (budgets : Fin 6 → ℝ≥0) (l : Fin 6) :
    0 ≤ s8ComponentBudget S budgets l := by
  unfold s8ComponentBudget
  split
  · exact le_rfl
  split
  · exact s8PlaneBudget_nonneg S
  · exact (budgets l).property

/-- The long-native and plane rates use their respective physical decay bounds. -/
@[expose] noncomputable def s8ComponentRate (rates : Fin 6 → Pos) (l : Fin 6) : ℝ :=
  if l = 1 then ((8 * Real.sqrt 3 * S.H.val) * S.κ.val) / (2 * Real.sqrt (24 * S.H.val))
  else if l = 5 then S.planeRate else (rates l).val

/-- A positive common rate, fixed before temperature and no larger than any component rate. -/
@[expose] noncomputable def s8CommonRate (rates : Fin 6 → Pos) : Pos :=
  ⟨Finset.univ.inf' Finset.univ_nonempty (s8ComponentRate S rates), by
    apply (Finset.lt_inf'_iff _).2
    intro l _
    unfold s8ComponentRate
    split
    · have hH := S.H.property
      have hκ := S.κ.property
      positivity
    split
    · exact s8PlaneRate_pos S
    · exact (rates l).property⟩

/-- The physical positive-even readback on every selected receiving tuple. -/
abbrev S8PositiveEvenReadback (Nseed : ℕ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β, ∀ k,
    ∀ j : FiniteVolumeJetIndex Γ[x.p.T], k ≠ 0 → Even (j.1 + 2) → ∀ᶠ t in 𝓕,
      x.comparison S t k j = ∑ l : Fin 6, uvSectionS8Component (x.rows S) l t k j

/-- The physical entry on all receiving tuples of one selection, with budgets and rates fixed
before temperature. The inputs are the positive-even readback and the six component caps. -/
abbrev S8PhysicalEntry (Nseed : ℕ) : Prop :=
  ∀ (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos),
    S8PositiveEvenReadback S Nseed →
    ShortInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd
      (s8ComponentRate S rates 0) (s8ComponentBudget S budgets 0) →
    LongNativeInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd
      (s8ComponentRate S rates 1) (s8ComponentBudget S budgets 1) →
    LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd
      (s8ComponentRate S rates 2) (s8ComponentBudget S budgets 2) →
    ExceptionalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd
      (s8ComponentRate S rates 3) (s8ComponentBudget S budgets 3) →
    NativeOmissionInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd
      (s8ComponentRate S rates 4) (s8ComponentBudget S budgets 4) →
    exitCapAtWindow S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd
      (s8ComponentRate S rates 5) (s8ComponentBudget S budgets 5) →
    ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
        (∑ l, s8ComponentBudget S budgets l) (s8CommonRate S rates).val
        (coefficientRgMovingScale S.Cd S.cd β) (x.comparison S)

/-- Assemble the six component caps at one certified receiving tuple. -/
theorem S8ReceiverTuple.mass_of_componentCaps (x : S8ReceiverTuple S Nseed β)
    (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos)
    (hReadback : ∀ k (j : FiniteVolumeJetIndex Γ[x.p.T]), k ≠ 0 → Even (j.1 + 2) →
      ∀ᶠ t in 𝓕, x.comparison S t k j = ∑ l : Fin 6, uvSectionS8Component (x.rows S) l t k j)
    (hCaps : ∀ l : Fin 6,
      PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
        (s8ComponentBudget S budgets l) (s8ComponentRate S rates l)
        (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) l)) :
    PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
      (∑ l, s8ComponentBudget S budgets l) (s8CommonRate S rates).val
      (coefficientRgMovingScale S.Cd S.cd β) (x.comparison S) := by
  let R := s8ComponentRate S rates
  let B := s8ComponentBudget S budgets
  let rate := (s8CommonRate S rates).val
  intro I
  let f := uvSectionS8Component (x.rows S)
  have hδ : 0 ≤ coefficientRgMovingScale S.Cd S.cd β := by
    unfold coefficientRgMovingScale
    exact mul_nonneg S.Cd.property.le (Real.exp_pos _).le
  have hr (l : Fin 6) : rate ≤ R l :=
    Finset.inf'_le R (Finset.mem_univ l)
  have hm := PhysicalT3Successor.physicalT3_uvSectionS8Mass_of_finiteComponentCaps (Γ := Γ[x.p.T])
    S.κ S.ρ (S.s.val / 2) x.p.T.scale (∑ l, B l) rate (coefficientRgMovingScale S.Cd S.cd β)
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) S.rho) (half_pos S.s.property) hδ
    B le_rfl (fun t k j => ∑ l, f l t k j) f (fun _ _ _ => rfl)
    (fun l J => (hCaps l J).mono fun _ ht => ht.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hr l))
        (Real.sqrt_nonneg _))) (mul_nonneg (s8ComponentBudget_nonneg S budgets l) hδ))) I
  have eqs : ∀ q ∈ I, ∀ᶠ t in 𝓕, x.comparison S t q.1 q.2 = ∑ l, f l t q.1 q.2 := by
    rintro ⟨k,j⟩ _
    change ∀ᶠ t in 𝓕, x.comparison S t k j = ∑ l, f l t k j
    cases k with
    | zero => exact Filter.Eventually.of_forall fun t => by
                simp [f, uvSectionS8Component, S8ReceiverTuple.comparison,
                  uvSectionS8PhysicalComparison, physicalT3UVSectionDerivativeComparison]
    | succ k =>
      by_cases e : Even (j.1+2)
      · exact hReadback _ j (Nat.succ_ne_zero _) e
      · exact Filter.Eventually.of_forall fun t => by
          have h := physicalT3_uvSectionDerivativeComparison_eq_zero_of_odd x.p.cert S.P x.p.i
            x.p.y x.p.sites x.p.hT x.p.G x.p.frame x.p.ix (x.r x.h₀)
            (fun w => uvFieldPlanarSectionSites x.p.sites w.1) t k j e
          have hz : x.comparison S t (k+1) j = 0 := h
          rw [hz]
          simp [f, uvSectionS8Component, e]
  filter_upwards [hm, (Filter.eventually_all_finset I).2 eqs] with t ht eqt
  change ∑ q ∈ I, finiteVolumeJetChartWeight Γ[x.p.T] S.κ S.ρ (S.s.val / 2) q.2 * ‖x.comparison S t q.1 q.2‖ ≤ _
  calc
    _ = ∑ q ∈ I, finiteVolumeJetChartWeight Γ[x.p.T] S.κ S.ρ (S.s.val / 2) q.2 * ‖∑ l, f l t q.1 q.2‖ :=
      Finset.sum_congr rfl (fun q hq => by rw [eqt q hq])
    _ ≤ _ := ht

/-- Assemble the physical S-8 mass estimate over every receiving tuple of the selected member. -/
theorem physicalT3_uvSectionS8Mass_of_selectorRows (Nseed : ℕ) : S8PhysicalEntry S Nseed := by
  intro budgets rates hReadback hShort hLongNative hLongPrincipal hExceptional hNativeOmission hExit
  let R := s8ComponentRate S rates
  let B := s8ComponentBudget S budgets
  let rate := (s8CommonRate S rates).val
  have hall : ∀ᶠ β : ℝ in atTop, ∀ l ∈ (Finset.univ : Finset (Fin 6)), ∀ x : S8ReceiverTuple S Nseed β,
      PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
        (B l) (R l) (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) l) :=
    (Filter.eventually_all_finset _).2 (fun l _ => by
      fin_cases l
      · exact hShort
      · exact hLongNative
      · exact hLongPrincipal
      · exact hExceptional
      · exact hNativeOmission
      · exact hExit)
  filter_upwards [hall, hReadback] with β hb he
  intro x
  exact x.mass_of_componentCaps S budgets rates (he x) (fun l => hb l (Finset.mem_univ l) x)

example (x : S8ReceiverTuple S Nseed β) :
    infraredScale
      (physicalNativeShellChart (movingNativeChart (S.P.O x.p.i x.p.y))).shell 0 =
      S.s.val / 2 :=
  uvPlaneExit_infraredScale_zero_member S.P x.p.i x.p.y

example (x : S8ReceiverTuple S Nseed β) (C Buv z δ : ℝ) (hCB : C < Buv) (hδ : 0 < δ) :=
  physicalT3_nativeUVReceivingWindows_of_derivativeLimits_and_sectionS8Mass
    x.p.cert S.P x.p.i x.p.y x.p.sites x.p.hT x.p.G x.p.frame x.p.ix (x.p.kernel x.hw)
    S.κ.property.le (show 0 < S.ρ by linarith [S.rho]) (rate := z) hCB hδ
    (fun t => uvFieldPlanarSectionSites x.p.sites t.1) x.r x.plane x.row x.signed

section

variable {S : S8Selection F W} {β : ℝ} (hβ : β ∈ (F.D.slice β).betaRange)
  (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord)

/-- The marked norm of the canonical first step for the selected physical parameters. -/
abbrev S8MarkedAt :=
  let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
  let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val hξ)
  firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
    (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤

/-- The outer kernel for the selected marked first step. -/
@[expose] noncomputable def s8NativeKernel (hw : S8MarkedAt hβ ξ i y sites) :=
  let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
  let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val hξ)
  physicalNativeUVBulkKernel (S.P.O i y) (physicalT2OuterInput Q S.P i y sites S.A S.markDegree hw)

/-- A causal match for the very kernel and activity used by the S-8 selector. -/
@[expose] def S8NativeMatchedAt (hw : S8MarkedAt hβ ξ i y sites) (C r : ℝ) : Prop :=
  let V := s8NativeKernel hβ ξ i y sites hw
  let D := physicalNativeShellChart (movingNativeChart (S.P.O i y))
  ∃ (κFlow ρFlow : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
    flow.FlowIsCausal ∧ V.PhysicalReal ∧ flow.initialInteraction = V ∧
    flow.UniformBounds C r ∧ flow.dBeta ≤ coefficientRgMovingScale S.Cd S.cd β

/-- Receiving windows on each sufficiently large sampled torus of the selected point. -/
@[expose] def S8NativeWindowsAt (hw : S8MarkedAt hβ ξ i y sites) (Nseed : ℕ)
    (Buv rate : ℝ) : Prop :=
  ∀ {T : RGTorusShape} (hT : T ∈ (F.D.slice β).tori), Nseed ≤ T.scale →
    rgTorusShapeNorm T ≤ S.H.val → ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = S.P.fast i),
      (hf ▸ frame.member : DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = y ∧
      PhysicalT3NativeUVReceivingWindows 𝓕 (F.D.slice β) β ξ.val hT G frame (S.P.O i y) (S.P.cut i)
        (s8NativeKernel hβ ξ i y sites hw) (sourceFastSetup (S.P.fast i) y)
        S.κ.property.le (lt_of_lt_of_le (by norm_num) S.rho) Buv rate
        (coefficientRgMovingScale S.Cd S.cd β)

end

/-- Native comparison, bulk normalization and the boundary product for the
marked kernel of a selected S-8 point. -/
@[expose] def S8NativeComparisonAt (S : S8Selection F W) {β : ℝ}
    (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord)
    (hw : S8MarkedAt hβ ξ i y sites)
    (lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ) (N₀ : ℕ) : Prop :=
  let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
  let V := s8NativeKernel hβ ξ i y sites hw
  let u := PhysicalT2BulkHistory.state (movingNativeChart (S.P.O i y)) V
  let cGram := lastMode_physicalShellGramCost S.H I lo c₁ cΓ
  let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i y V u S.ρ cGram
  let setup := sourceFastSetup (S.P.fast i) y
  let p := hmsosTunedDressedPressure setup + Δ.re
  let B := Cdet * Real.exp 1
  let cLower := B⁻¹ * (g^2/8)
  let CUpper := 4 * (B * ((A + U)^2 + U) + 1)
  PhysicalT3NativeZeroSourceAt hβ hξ S.P i y Δ u S.H lo (2*lo) 1
    Cdet A U g S.Cd S.cd Cr Cu Cq K L N₀ ∧
  0 < cLower ∧ HmsosTunedBulkNormalizationAt hβ hξ i.val N₀ cLower CUpper p ∧
  HmsosTunedBoundaryProductAt hβ hξ i.val setup N₀ L S.Cd S.cd Δ p

/-- The native comparison, normalization and boundary product on the S-8 packet.
The Gram constants precede the UV and endpoint budgets, and the caller supplies
the marked source parameter subject to its tuning bound. -/
@[expose] def S8SelectedNativeComparison (S : S8Selection F W) (lo I c₁ cΓ : ℝ) : Prop :=
  ∀ (Buv rate C r : ℝ), 0 ≤ Buv → 0 < rate → 0 ≤ C → 0 < r →
  ∃ (Cdet A U g Cr Cu Cq K L : ℝ),
    0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g/2) (g^2/8) ∧
    0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
  ∀ᶠ β : ℝ in atTop, let Fβ := F.D.slice β
  ∀ (hβ : β ∈ Fβ.betaRange) (Nseed : ℕ), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
  ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
  ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
  ∃ hw : S8MarkedAt hβ ξ i y sites,
    S8NativeMatchedAt hβ ξ i y sites hw C r →
    S8NativeWindowsAt hβ ξ i y sites hw Nseed Buv rate →
    S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀

/-- Supplies a tuned source together with a causal endpoint at its history exponent. -/
@[expose] def S8SelectedCausalMatch (S : S8Selection F W) (C : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop,
  ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
  ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hβ ξ i y sites),
    ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
    S8NativeMatchedAt hβ ξ i y sites hw C criticalHistoryExponent

end TiltedIsing.Impl.RG.Packet3
