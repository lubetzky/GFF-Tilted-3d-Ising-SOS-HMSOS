-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionSlottedIdentity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneExitRowBridge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberLongNativeAggregate
public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedBudgets
public import TiltedIsing.Impl.Dimers.PatternAlgebra
import Mathlib.Tactic

/-! # Positive-even S-8 readback on the selected joint member -/

public section

open Classical Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Transfer
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local instance s8OccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Win" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

local notation "Caps" => VacuumPlanarMemberScaleCaps
local notation "Shell" => VacuumPlanarSelectedShellBudgets

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {v b : ℝ} {s : Pos}
variable {P : VacuumPacketOneMember W v s b} {N : ℕ} {H f Cd cd Y u w l p r A C : ℝ}

local notation "D[" z "]" =>
  UVSectionS8JointMemberDatum F P z N H f Cd cd Y u w l p r A C

private abbrev Tag {β : ℝ} (d : D[β]) :=
  FiniteVolumeJetIndex (torusFirstStepModePeriodLattice d.T)
private abbrev Keep {β : ℝ} (d : D[β]) :=
  DecidablePred (UVSectionKeep (F.D.slice β) d.T 0)
private abbrev Eq6 {β : ℝ} (d : D[β]) (q : Keep d) (t : Win) (k : ℕ) (j : Tag d) :=
  uvSectionS8PhysicalComparison d.toPhysicalDatum t k j =
    ∑ i : Fin 6, uvSectionS8Component (uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum q)
      i t k j
private abbrev Prep {β : ℝ} (d : D[β]) (e : ConditionalRGDegreeParameter) :=
  ∃ (a c : Pos) (K ρ δ I G L I' G' L' : ℝ) (m : NNReal) (B : ℝ≥0∞) (R o : ℝ),
    0 < K ∧ 0 < ρ ∧ 0 < δ ∧ Caps e s.val b ρ δ I G I' G' L' ∧
    Shell (P.O d.i d.y) K I G L I' G' L' ∧ VacuumPlanarSelectedActivitiesAt
      d.Q (P.K d.i) P.packingSize (P.packing d.i) d.sites d.y (P.O d.i d.y)
      a c (min K (a.val/8)) ρ m B R o δ d.T ((0,0),0)

theorem s8UniformShells_of_datum {z : ℝ} (d : D[z]) :
    ∃ K ρ δ I G L I' G' L' : ℝ, 0 < K ∧ 0 < ρ ∧ 0 < δ ∧ 0 ≤ L' ∧
      Caps d.ε s.val b ρ δ I G I' G' L' ∧
        ∀ i y, Shell (P.O i y) K I G L I' G' L' := by
  let εbase : ConditionalRGDegreeParameter := ⟨1/2, by norm_num, by norm_num⟩
  let hBase := vacuumPlanar_memberScaleCaps_of_supportBound εbase v d.hSupport 1 one_pos
  let hInverse := vacuumPlanar_memberInverseReserves_of_supportBound v f d.hSupport d.hFloorRate
  let scaleCap := Classical.choose hBase
  let inverseCap := Classical.choose hInverse
  rcases Classical.choose_spec hBase with
    ⟨κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hScalePos, hScaleLe, hκ, hρ, hδ, hCi,
      hCg, hCp, hCi', hCg', hCp', hCapsFor, hShellFor⟩
  rcases Classical.choose_spec hInverse with ⟨hInversePos, hInverseFor⟩
  have hSelected : s.val ≤ min (scaleCap / 4) inverseCap := by
    have hCap := d.hScaleCap
    change s.val ≤ (uvSectionS8JointMemberScaleInverseCap
      ⟨v, d.hSupport⟩ ⟨f, d.hFloorRate⟩).val at hCap
    simp only [uvSectionS8JointMemberScaleInverseCap, hBase, hInverse, scaleCap,
      inverseCap] at hCap
    exact hCap
  have hsScale : s.val ≤ scaleCap := by
    calc
      s.val ≤ scaleCap / 4 := hSelected.trans (min_le_left _ _)
      _ ≤ scaleCap := by linarith
  have hCapsBase := hCapsFor s.val b s.property hsScale d.hBstar
  have hCaps := vacuumPlanarMemberScaleCaps_of_halfParameter d.ε d.hεHalf hCapsBase
  have hShell : ∀ i y, Shell (P.O i y) κ Ci Cg Cp Ci' Cg' Cp' := by
    intro i y
    have hFastScale : (P.fast i).s₀ = s := by rfl
    have hFastSupport : firstStepFamilyMovingSupportConstant (P.fast i).source = v :=
      P.support_eq i
    exact hShellFor i.val (P.fast i) (by rfl)
      (by rw [hFastSupport]) (by rw [hFastScale]; exact hsScale)
      y (P.O i y) (P.chart i y)
  exact ⟨κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hκ, hρ, hδ, hCp'.le, hCaps, hShell⟩

theorem s8Activities_of_outerInputs {z : ℝ} (d₀ : D[z])
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput) :
    ∀ᶠ β : ℝ in atTop, ∀ d : D[β],
      ∃ (a c : Pos) (K ρ δ I G L I' G' L' : ℝ) (m : NNReal)
        (B : ℝ≥0∞) (R o : ℝ),
        0 < K ∧ 0 < ρ ∧ 0 < δ ∧
          Caps d₀.ε s.val b ρ δ I G I' G' L' ∧
          Shell (P.O d.i d.y) K I G L I' G' L' ∧
          VacuumPlanarSelectedActivitiesAt d.Q (P.K d.i) P.packingSize
            (P.packing d.i) d.sites d.y (P.O d.i d.y) a c (min K (a.val/8))
            ρ m B R o δ d.T ((0,0),0) := by
  obtain ⟨K, ρ, δ, I, G, L, I', G', L', hK, hρ, hδ, hL'nonneg, hCaps, hShell⟩ :=
    s8UniformShells_of_datum d₀
  let c : Pos := ⟨16 / d₀.ε.val, div_pos (by norm_num) d₀.ε.property.1⟩
  have hc : 1 ≤ c.val := by
    dsimp [c]
    apply (le_div_iff₀ d₀.ε.property.1).2
    nlinarith [d₀.hεHalf]
  have hmargin : VacuumPlanarMemberOuterCap P.C c.val d₀.pressure.floor := by
    change firstStepFamilyExternalCostConstant P.C
      (2 * Real.exp 1 * (16 / d₀.ε.val)) * Real.sqrt P.C.scale ≤
        d₀.pressure.floor / 32
    exact d₀.pressure.margin ⟨d₀.i⟩
  obtain ⟨aCap, m, B, R, hm, hB, hR, hOuter⟩ :=
    vacuumPlanar_memberOuterBudgets_of_outerCap P.K F.D hL hP c hc
      d₀.pressure.floor d₀.pressure.positive d₀.pressure.pressure hmargin
  let o := vacuumPlanarMemberOrdinaryBudget s.val aCap.val δ
  have ho : 0 < o := by
    simpa only [o] using
      vacuumPlanarMemberOrdinaryBudget_pos s.property aCap.property hδ
  filter_upwards [hOuter o ho] with β hOuterβ
  intro d
  obtain ⟨hOrd, hMarked, hsum⟩ :=
    hOuterβ d.hβ d.ξ.val d.hξ d.Q d.i d.y P.packingSize (P.packing d.i)
      d.sites aCap le_rfl
  have hAt := vacuumPlanar_memberActivitiesAt_of_caps d.Q (P.fast d.i) d.y
    (P.O d.i d.y) (P.chart d.i d.y) (P.K d.i) P.packingSize (P.packing d.i)
    d.sites d₀.ε aCap hK hρ hδ hL'nonneg hCaps (hShell d.i d.y)
    m B R hm hB hOrd hMarked hsum
  have hFastScale : (P.fast d.i).s₀ = s := by rfl
  have hInfrared : infraredScale (P.O d.i d.y).shell 0 = s.val := by
    have hOuterScale : (P.O d.i d.y).shell.dStar.val = s.val :=
      congrArg Subtype.val ((P.chart d.i d.y).1.trans hFastScale)
    simpa only [infraredScale, pow_zero, div_one] using hOuterScale
  let shapeBound := max 1 (rgTorusShapeNorm d.T)
  let lowerScale := (d.T.scale : ℝ) * (s.val / 2)
  have hshapeBound : 0 < shapeBound := by positivity [shapeBound]
  have hTscale : 0 < (d.T.scale : ℝ) := by exact_mod_cast d.T.scale.property
  have hlowerScale : 0 < lowerScale := by
    dsimp [lowerScale]
    exact mul_pos hTscale (half_pos s.property)
  have hshape : rgTorusShapeNorm d.T ≤ shapeBound := le_max_right _ _
  have hsize : lowerScale ≤ (d.T.scale : ℝ) * (infraredScale (P.O d.i d.y).shell 0 / 2) := by
    rw [hInfrared]
  have hActivity := hAt d.T shapeBound lowerScale hshapeBound hlowerScale hshape hsize
    ((0,0),0)
  exact ⟨aCap, c, K, ρ, δ, I, G, L, I', G', L', m, B, R, o,
    hK, hρ, hδ, hCaps, hShell d.i d.y, hActivity⟩

theorem s8WindowSupport (sites : ℕ ≃ Pt) (t : Win) :
    let V := uvSectionS8WindowSites sites t
    let n := uvSectionS8WindowDepth sites t
    (∀ x : V, sites.symm (-x.val) < n) ∧
      ∀ x : Fin 2 × V,
        vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites n := by
  change
    (∀ x : uvSectionS8WindowSites sites t,
      sites.symm (-x.val) < uvSectionS8WindowDepth sites t) ∧
      ∀ x : Fin 2 × uvSectionS8WindowSites sites t,
        vacuumPlanarSpatial_originalOccurrence (uvSectionS8WindowSites sites t) x ∈
          firstTreeWindowSupport sites (uvSectionS8WindowDepth sites t)
  have hdepth : ∀ x : uvSectionS8WindowSites sites t,
      sites.symm (-x.val) < uvSectionS8WindowDepth sites t := by
    intro x
    have hle : sites.symm (-x.val) ≤
        (uvSectionS8WindowSites sites t).sup (fun y => sites.symm (-y)) :=
      Finset.le_sup (f := fun y : Pt => sites.symm (-y)) x.property
    have hlt := Nat.lt_succ_of_le hle
    simpa [uvSectionS8WindowDepth, Nat.add_comm] using hlt
  refine ⟨hdepth, ?_⟩
  intro x
  rcases x with ⟨c, v⟩
  let i := sites.symm (-v.val)
  have hi : i < uvSectionS8WindowDepth sites t := hdepth v
  have hcoord : sites i = -v.val := sites.apply_symm_apply (-v.val)
  fin_cases c
  · apply Finset.mem_image.mpr
    refine ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
    simp [vacuumPlanarSpatial_originalOccurrence, firstTreeWindowOutput,
      firstTreeWindowSite, i, hi, hcoord]
  · apply Finset.mem_image.mpr
    refine ⟨⟨uvSectionS8WindowDepth sites t + i, by omega⟩, Finset.mem_univ _, ?_⟩
    simp [vacuumPlanarSpatial_originalOccurrence, firstTreeWindowOutput,
      firstTreeWindowSite, i, hi, hcoord]

theorem s8SignedRows_of_even {Γ : AddSubgroup Pt}
    (rows : UVSectionS8PhysicalRows P Γ) (t : Win) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ) (he : Even (j.1 + 2)) :
    let n := k + 1
    (∑ a : Fin 6, uvSectionS8Component rows a t n j) =
      rows.short t n j + rows.longNative t n j - rows.longPrincipal t n j +
        rows.exceptional t n j + rows.nativeOmission t n j + rows.planeExit t n j := by
  dsimp
  simp [uvSectionS8Component, uvSectionS8RawComponent, Nat.succ_ne_zero,
    he, Fin.sum_univ_succ]
  abel

theorem s8ReadbackAt_of_activities {β : ℝ} (d : D[β]) {ε : ConditionalRGDegreeParameter}
    (ha : ∃ (a c : Pos) (K ρ δ I G L I' G' L' : ℝ) (m : NNReal)
      (B : ℝ≥0∞) (R o : ℝ),
      0 < K ∧ 0 < ρ ∧ 0 < δ ∧ Caps ε s.val b ρ δ I G I' G' L' ∧
        Shell (P.O d.i d.y) K I G L I' G' L' ∧ VacuumPlanarSelectedActivitiesAt
          d.Q (P.K d.i) P.packingSize (P.packing d.i) d.sites d.y (P.O d.i d.y)
          a c (min K (a.val/8)) ρ m B R o δ d.T ((0,0),0))
    (q : DecidablePred (UVSectionKeep (F.D.slice β) d.T 0))
    (t : ℕ × Finset HexVertex) (k : ℕ)
    (j : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice d.T))
    (hn : Fintype.card (UVNativeFieldEndpoint d.T) ≤ t.1)
    (he : Even (j.1+2)) :
    uvSectionS8PhysicalComparison d.toPhysicalDatum t (k+1) j =
      ∑ i : Fin 6, uvSectionS8Component
        (uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum q) i t (k+1) j := by
  classical
  rcases ha with
    ⟨a, c, K, ρ, δ, I, Gc, L, I', G', L', m, B, R, o,
      hK, hρ, hδ, hCaps, hShell, hActivities⟩
  let physical := d.toPhysicalDatum
  let O := P.O d.i d.y
  let κ := min K (a.val / 8)
  let r := infraredScale O.shell 0
  rcases hActivities with ⟨hbound, hMarked, hSummable, hSigned, hOuter⟩
  rcases hOuter with ⟨hSep, hOrdinaryEnv, hCompensated, hSector, hExpanded⟩
  let E := (vacuumPlanarOuterOrdinaryInteraction d.Q (P.K d.i) P.packingSize
    (P.packing d.i) d.sites d.y a c (movingNativeScale O.shell.dStar) O.shell.p hSep
    hOrdinaryEnv).toJetKernel
  let env := vacuumPlanarCompensatedEnvelope E
    (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet d.y.val))
  have hCompNorm : env.normAt κ ρ r ≤ ENNReal.ofReal δ := by
    have hr0 : r = O.shell.dStar.val := by simp [r, infraredScale]
    rw [hr0]
    exact hCompensated
  have hEnvFinite : env.FiniteAt κ ρ r := hCompNorm.trans_lt ENNReal.ofReal_lt_top
  let S := (env.normAt κ ρ r).toReal
  have hSnonneg : 0 ≤ S := ENNReal.toReal_nonneg
  have hSle : S ≤ δ := by
    dsimp [S]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCompNorm).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  rcases hCaps with ⟨_, hScaleCap, _, _, _, hNumerical⟩
  rcases hNumerical with ⟨_, hUnary, hUnaryFour, _, hNumericalFor⟩
  rcases hNumericalFor S hSnonneg hSle with ⟨hRatioS, _⟩
  have hSmall : (I / Gc) * S / 2 < 1 := by
    nlinarith
  have hEnv : ∀ n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      ‖E.value n γ z‖ =
        ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (vacuumPlanarOuterOrdinaryEnvelope d.Q (P.K d.i) P.packingSize
            (P.packing d.i) d.sites d.y) O.shell.p) n γ z‖ := by
    intro n γ z
    simpa only [E] using vacuumPlanarOuterOrdinaryInteraction_value_norm d.Q
      (P.K d.i) P.packingSize (P.packing d.i) d.sites d.y a c
      (movingNativeScale O.shell.dStar) O.shell.p hSep hOrdinaryEnv n γ z
  rcases hShell with ⟨⟨hControlK⟩, ⟨_⟩, hPointK, _⟩
  have hκpos : 0 < κ := lt_min hK (by positivity [a.property])
  have hκle : κ ≤ K := min_le_left _ _
  have hFastScale : (P.fast d.i).s₀ = s := by rfl
  have hOScale : O.shell.dStar.val = s.val :=
    congrArg Subtype.val ((P.chart d.i d.y).1.trans hFastScale)
  have hr : r = s.val := by
    simp [r, infraredScale, hOScale]
  have hSqrt : Real.sqrt s.val ≤ 1 := by
    calc
      Real.sqrt s.val ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hScaleCap
      _ = 1 := by simp
  have hκRate : κ * Real.sqrt r ≤ a.val := by
    calc
      κ * Real.sqrt r ≤ κ * 1 := by
        rw [hr]
        exact mul_le_mul_of_nonneg_left hSqrt hκpos.le
      _ = κ := by simp
      _ ≤ a.val / 8 := min_le_right _ _
      _ ≤ a.val := by nlinarith [a.property]
  have hrle : r ≤ 1 := by rw [hr]; exact hScaleCap
  let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  have hControl : JetKernelTreeShellControl gc κ r I Gc := by
    simpa [gc, r] using hControlK.shrinkSpatialExponent hκpos.le hκle
  have hPoint : ∀ u v : JetLeg × Pt,
      ‖gc.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
        L * r ^ (1 + (u.1.2.order + v.1.2.order)) := by
    intro u v
    have hWeight : jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
        jetKernelOneStepLineWeight K r (u.2-v.2) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hκle (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left hWeight (norm_nonneg _)).trans
      (by simpa [gc, r] using hPointK u v)
  rcases uvSectionS8JointMemberPlanarReserves d with
    ⟨κReserve, ρReserve, δReserve, CiReserve, CgReserve, CpReserve,
      Ci'Reserve, Cg'Reserve, Cp'Reserve, _, _, hInverse⟩
  let M := CpReserve + Cp'Reserve + f / 320
  have hInverse' : VacuumPlanarMemberInverseReserves
      (sourceFastSetup (P.fast d.i) d.y) O M := by
    simpa [M] using hInverse
  let patch := uvSectionS8WindowPatch t
  let layout := uvSectionS8WindowLayoutOfPatch d.sites t
  let n := layout.n
  let loc := layout.loc
  let x := layout.x
  let V := uvFieldPlanarSectionSites d.sites t.1
  let ix : Fin (Fintype.card (JetLeg × V)) ≃ JetLeg × V := (Fintype.equivFin _).symm
  let depth := uvSectionS8WindowDepth d.sites t
  rcases s8WindowSupport d.sites t with ⟨hd, hVWindow⟩
  have hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport d.sites depth := by
    change ∀ v : Fin 2 × uvFieldPlanarSectionSites d.sites t.1,
      vacuumPlanarSpatial_originalOccurrence (uvFieldPlanarSectionSites d.sites t.1) v ∈
        firstTreeWindowSupport d.sites (uvSectionS8WindowDepth d.sites t)
    exact hVWindow
  let cut := uvSectionS8WindowCut d.sites t j.1
  have hcut₂ : 2 ≤ 2 * cut := by
    dsimp [cut, uvSectionS8WindowCut]
    omega
  have hcut : Fintype.card (JetLeg × V) ≤ 2 * cut := by
    dsimp [cut, uvSectionS8WindowCut]
    calc
      Fintype.card (JetLeg × V) ≤
          max (Fintype.card (JetLeg × V)) (j.1 + 2) := Nat.le_max_left _ _
      _ ≤ 2 * max (Fintype.card (JetLeg × V)) (j.1 + 2) := by omega
  have hDegree : j.1 + 2 ≤ 2 * cut := by
    dsimp [cut, uvSectionS8WindowCut]
    omega
  have hsite := layout.hsite
  have hpatch : t.2 = patch.image firstTreePatchVertexEquiv := by
    dsimp [patch, uvSectionS8WindowPatch]
    rw [Finset.image_image]
    simp
  let U₀ := uvNativeFieldEndpointWindow d.T t.1
  have hU₀ : U₀ = uvNativeFieldEndpointWindow d.T t.1 := rfl
  let Uₙ := uvSectionEndpoints (F.D.slice β) d.T 0 patch
  have hUₙ : Uₙ = uvSectionEndpoints (F.D.slice β) d.T 0 patch := rfl
  have hRoot : 0 ∈ V := by simp [V, uvSectionS8WindowSites, uvFieldPlanarSectionSites]
  let keep : TorusFirstTreesPlanarInput → Prop := UVSectionKeep (F.D.slice β) d.T 0
  letI : DecidablePred keep := q
  have hkeep : keep = UVSectionKeep (F.D.slice β) d.T 0 := rfl
  let owners := uvSectionOwners d.T 0
  have howners : owners = uvSectionOwners d.T 0 := rfl
  rcases d.hGridUnit with ⟨hy₀, hy₁, hy₂⟩
  let m' := Fintype.card (JetLeg × V)
  let rootIx : Fin m' := ix.symm (j.2.1 0, ⟨0, hRoot⟩)
  let slot : Fin (2 * m') := ⟨rootIx.val, by omega⟩
  let len := fun σ : Equiv.Perm (Fin (j.1+2)) =>
    fun h : UVNativeFieldHistory d.T k => uvSectionFieldLength (F.D.slice β) d.hT 0 σ h
  have hSlotted := physicalT3_uvSectionDerivativeComparison_eq_slottedSectionComparison_of_memberReserves
    physical.Q P d.i d.y (fun _ => (0,0)) d.sites a c (ENNReal.ofReal o)
    ENNReal.ofReal_ne_top hbound E hEnv hρ patch loc x hsite V ix hd hV
    cut hcut₂ hcut he hDegree d.G d.hT d.frame d.nativeIx
    (d.receiverRadius d.hReceiverPoint) t hn hpatch
    (fun w => uvFieldPlanarSectionSites d.sites w.1) rfl U₀ Uₙ hU₀ hUₙ
    hRoot keep hkeep owners howners hy₀ hy₁ hy₂ slot j.2.1 j.2.2 M hInverse' k
    hControl hPoint hκRate hrle hEnvFinite hUnary hUnaryFour hSmall len
  have hPlaneExit := physicalT3_uvPlaneExit_eq_maskedRow_sub_row
    physical.Q P d.i d.y (fun _ => (0,0)) d.sites a c (ENNReal.ofReal o)
    ENNReal.ofReal_ne_top hbound E hEnv hρ patch keep loc x hsite V ix hd hV
    cut hcut₂ hcut he hDegree d.G j.2.1 j.2.2 M hInverse' k hControl hPoint
    hκRate hrle hEnvFinite hUnary hUnaryFour hSmall
  let sectionJ := vacuumPlanarSpatial_windowCompensator
    (sourceFastSetup (P.fast d.i) d.y) V ix
  let sectionC := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
  let sectionA : Matrix (Fin (Fintype.card (JetLeg × V)))
      (Fin (Fintype.card (JetLeg × V))) ℂ := 1 + sectionJ.transpose * sectionC
  let sectionInverse := uvSectionS8MatrixGeneratorInverses sectionJ sectionC
  let sectionK : Matrix (Fin (Fintype.card (JetLeg × V)))
      (Fin (Fintype.card (JetLeg × V))) ℂ :=
    sectionC * (sectionA⁻¹ : Matrix (Fin (Fintype.card (JetLeg × V)))
      (Fin (Fintype.card (JetLeg × V))) ℂ)
  let sectionR := firstStepGaussianLinearGeneratorMap sectionInverse.1 sectionInverse.2
  let sectionFast : Matrix (Fin n) (Fin n) ℂ := fun u v =>
    (P.K d.i).covariance.kernel d.y (x u - x v)
  let sectionB := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
    (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (x u - v.val))
  let sectionW := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
    (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (v.val - x u))
  let sectionL := firstStepGaussianLinearGeneratorMap sectionB sectionW
  let sectionSite : Matrix (Fin n) (Fin n) ℂ := sectionFast + Matrix.of
    (fun u v => ∑ a, ∑ b, sectionB u a * sectionK a b * sectionW v b)
  let sectionLift := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
  let sectionBₙ (j₀ : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis d.T))))
      (a : Fin n) :=
    if a = loc (whiteVertex (sectionLift j₀)) then
      torusFirstTreesWhiteSiteGauge d.G.twist (sectionLift j₀) else 0
  let sectionWₙ (j₀ : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis d.T))))
      (a : Fin n) :=
    if a = loc (blackVertex (sectionLift j₀)) then
      torusFirstTreesBlackSiteGauge d.G.twist (sectionLift j₀) else 0
  let sectionF := firstStepGaussianLinearGeneratorMap sectionBₙ sectionWₙ
  let sectionPrincipal := Matrix.of fun j₀ l₀ =>
    torusFirstTreesWhiteSiteGauge d.G.twist (sectionLift j₀) *
      sectionSite (loc (whiteVertex (sectionLift j₀))) (loc (blackVertex (sectionLift l₀))) *
      torusFirstTreesBlackSiteGauge d.G.twist (sectionLift l₀)
  let sectionReceive (p : Fin (Fintype.card
      (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis d.T))) × Fin 2) (u : JetLeg × V) :=
    (sectionR.comp sectionL).comp sectionF (physicalTorusOuterWordVector p)
      (uvResidualSectionSlot ix u)
  let shellChart := physicalNativeShellChart (movingNativeChart O)
  let sectionReceiveSection := uvFieldSectionImageReceiving d.G shellChart V hRoot
    j.2.1 j.2.2 sectionReceive
  let rowNativeCov := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
    (d.receiverRadius d.hReceiverPoint) d.G.sites 0
  let rowXNative : Fin (j.1 + 2) → Pt ⧸ torusFirstStepModePeriodLattice d.T :=
    Fin.cons 0 j.2.2
  let rowGauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
    finiteVolumeBBFLegGauge (torusFirstStepModePeriodLattice d.T)
      (d.G.flavorTwist shellChart) (j.2.1 i.succ).1 (j.2.2 i))
  let rowReceiveNative (p : Fin (Fintype.card
      (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis d.T))) × Fin 2) (i : Fin (j.1 + 2)) :=
    uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i)
      (d.receiverRadius d.hReceiverPoint) p (j.2.1 i, rowXNative i) / rowGauge i
  let rowChanges (σ : Equiv.Perm (Fin (j.1 + 2))) (h : UVNativeFieldHistory d.T k) :=
    uvFieldPrincipalHistoryFirstChanges (F.D.slice β) β physical.ξ d.hT (P.cut d.i)
      d.G.twist rowNativeCov sectionPrincipal rowReceiveNative sectionReceiveSection h σ
  let rowNative (σ : Equiv.Perm (Fin (j.1 + 2))) (h : UVNativeFieldHistory d.T k) :=
    uvFieldPrincipalHistoryRow (F.D.slice β) β physical.ξ d.hT (P.cut d.i)
      d.G.twist rowNativeCov rowReceiveNative h σ
  let rowPrincipal (σ : Equiv.Perm (Fin (j.1 + 2))) (h : UVNativeFieldHistory d.T k) :=
    uvFieldPrincipalHistoryRow (F.D.slice β) β physical.ξ d.hT (P.cut d.i)
      d.G.twist sectionPrincipal sectionReceiveSection h σ
  have hSplit (A : Finset (Equiv.Perm (Fin (j.1 + 2))))
      (S : Finset (UVNativeFieldHistory d.T k))
      {weight : Equiv.Perm (Fin (j.1 + 2)) → ℂ}
      {short native principal exceptional : Equiv.Perm (Fin (j.1 + 2)) →
        UVNativeFieldHistory d.T k → ℂ}
      {isShort isLong isExceptional : Equiv.Perm (Fin (j.1 + 2)) →
        UVNativeFieldHistory d.T k → Bool} {omitted exit : ℂ} :
      (∑ σ ∈ A, weight σ * ∑ h ∈ S,
        ((if isShort σ h then short σ h else 0) +
          (if isLong σ h then native σ h - principal σ h else 0) +
          (if isExceptional σ h then native σ h - principal σ h else 0))) + omitted + exit =
        (∑ σ ∈ A, weight σ * ∑ h ∈ S,
          if isShort σ h then short σ h else 0) +
        (∑ σ ∈ A, weight σ * ∑ h ∈ S,
          if isLong σ h then native σ h else 0) -
        (∑ σ ∈ A, weight σ * ∑ h ∈ S,
          if isLong σ h then principal σ h else 0) +
        (∑ σ ∈ A, weight σ * ∑ h ∈ S,
          if isExceptional σ h then native σ h - principal σ h else 0) + omitted + exit := by
    have hLong (σ : Equiv.Perm (Fin (j.1 + 2))) (h : UVNativeFieldHistory d.T k) :
        (if isLong σ h then native σ h - principal σ h else 0) =
          (if isLong σ h then native σ h else 0) -
            (if isLong σ h then principal σ h else 0) := by
      cases isLong σ h <;> simp
    simp only [hLong, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    abel
  let rows := uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum
    (show DecidablePred (fun p : TorusFirstTreesPlanarInput =>
      UVSectionKeep (F.D.slice β) d.toPhysicalDatum.T 0 p) from q)
  change physicalT3UVSectionDerivativeComparison physical.Q P d.i d.y d.sites d.hT d.G
    d.frame d.nativeIx (d.receiverRadius d.hReceiverPoint)
    (fun w => uvFieldPlanarSectionSites d.sites w.1) t (k+1) j = _
  rw [← hSlotted]
  rw [s8SignedRows_of_even rows t k j he]
  simp only [uvFieldSlottedSectionComparison]
  conv_lhs =>
    arg 2
    rw [hPlaneExit]
  simp only [rows, uvSectionS8JointMemberRowsOfDatum,
    uvSectionS8JointMemberRowsAt, uvSectionS8PhysicalLongNativeRowAt,
    uvSectionS8PhysicalLongNativePermWindow,
    uvSectionS8PhysicalPlaneExitAt, uvSectionS8WindowPatch,
    uvSectionS8WindowLayoutOfPatch, V, U₀, Uₙ, keep, owners]
  apply hSplit Finset.univ
    (Finset.univ.filter fun h : UVNativeFieldHistory d.T k =>
      ∀ v, h.val.1 v ∈ uvSectionEndpoints (F.D.slice β) d.T 0 patch)
    (weight := fun σ => (σ.sign : ℂ))
    (short := rowChanges) (native := rowNative) (principal := rowPrincipal)
    (exceptional := rowNative)
    (isShort := fun σ h => (len σ h).any (fun L => decide (L < vacuumTreeSystole d.T / 4)))
    (isLong := fun σ h => (len σ h).any (fun L => decide (vacuumTreeSystole d.T / 4 ≤ L)))
    (isExceptional := fun σ h => (len σ h).isNone)

theorem s8PositiveEven_of_outerInputs (hL : FreeLiquidLawExistenceInput)
    (hP : HoneycombTorusParitySignInput) (Data : ℝ → Type*)
    (d : ∀ β, Data β → D[β])
    (q : ∀ β x, DecidablePred (UVSectionKeep (F.D.slice β) (d β x).T 0)) :
    ∀ᶠ β : ℝ in atTop, ∀ x : Data β, ∀ k,
      ∀ j : FiniteVolumeJetIndex
        (torusFirstStepModePeriodLattice (d β x).T),
      k ≠ 0 → Even (j.1 + 2) →
        ∀ᶠ t in 𝓕,
          uvSectionS8PhysicalComparison (d β x).toPhysicalDatum t k j =
            ∑ i : Fin 6, uvSectionS8Component
              (uvSectionS8JointMemberRowsOfDatum (d β x).toPhysicalDatum (q β x)) i t k j := by
  classical
  by_cases hData : ∃ z : ℝ, Nonempty (Data z)
  · obtain ⟨z, hz⟩ := hData
    obtain ⟨x₀⟩ := hz
    filter_upwards [s8Activities_of_outerInputs (d z x₀) hL hP] with β hActivities
    intro x k j hk he
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hLarge : ∀ᶠ t : Win in 𝓕,
        Fintype.card (UVNativeFieldEndpoint (d β x).T) ≤ t.1 := by
      exact tendsto_fst.eventually
        (eventually_ge_atTop (Fintype.card (UVNativeFieldEndpoint (d β x).T)))
    filter_upwards [hLarge] with t ht
    exact s8ReadbackAt_of_activities (d β x) (hActivities (d β x)) (q β x)
      t k' j ht he
  · apply Filter.Eventually.of_forall
    intro β x
    exact False.elim (hData ⟨β, ⟨x⟩⟩)

end TiltedIsing.Impl.RG.Packet3
