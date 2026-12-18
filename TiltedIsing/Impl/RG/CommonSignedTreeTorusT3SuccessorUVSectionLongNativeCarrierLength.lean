-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeJointMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeJointInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionConsumerLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectedMarkovInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsPhysicalMember
import Mathlib.Tactic

/-! # The all-orders carrier with the consumer's pinned length -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

attribute [local instance] Classical.propDecidable
noncomputable local instance carrierLengthOrbitDecidableEq (T : RGTorusShape) :
    DecidableEq (RGTorusEdgeOrbit T) := Classical.decEq _

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The ordered coefficient before chart weighting, written in the quotient form used by the
all-orders theorem. -/
@[expose] noncomputable def uvSectionS8AllOrdersRawCoefficientAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k n : ℕ)
    (α : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → Q[d.T]) : ℂ :=
  (∑ σ : Equiv.Perm (Fin (n + 2)), (σ.sign : ℂ) *
    uvLongWindowGen F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
      d.receivingRadius k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t))
      (fun h => uvSectionConsumerCarrierLength F d.hT 0 (σ.symm 0) h)
      (vacuumTreeSystole d.T / 4) (n + 2) (fun i => α (σ i))
      (fun i => ((Fin.cons (0 : Q[d.T]) q : Fin (n + 2) → Q[d.T]) (σ i)))) /
    ∏ j : Fin (n + 1), finiteVolumeBBFLegGauge Γ[d.T]
      (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
      (α j.succ).1 (q j)

/-- The absolute chart mass written in the index order of the generic all-orders theorem. -/
@[expose] noncomputable def uvSectionS8AllOrdersRawChartMassAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (κ ρ sc : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal
    (∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → Q[d.T],
      finiteVolumeJetChartWeight Γ[d.T] κ ρ sc ⟨n, α, q⟩ *
        ‖uvSectionS8AllOrdersRawCoefficientAt d t k n α q‖)

/-- The all-orders permutation carrier with the consumer's `regularLength + emitterDistance + 1`
cut at the pinned slot. -/
@[expose] noncomputable def uvSectionS8AllOrdersConsumerCarrierAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) : ℂ :=
  (∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
    uvLongWindowGen F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
      d.receivingRadius k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t))
      (fun h => uvSectionConsumerCarrierLength F d.hT 0 (σ.symm 0) h)
      (vacuumTreeSystole d.T / 4) (j.1 + 2) (j.2.1 ∘ σ)
      (((Fin.cons (0 : Q[d.T]) j.2.2 : Fin (j.1 + 2) → Q[d.T]) ∘ σ))) *
    (∏ i : Fin (j.1 + 1), finiteVolumeBBFLegGauge Γ[d.T]
      (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
      (j.2.1 i.succ).1 (j.2.2 i))⁻¹

/-- Replacing the literal section length by the consumer length preserves the all-orders
permutation carrier on every positive-degree coefficient. -/
theorem uvSectionS8AllOrdersCarrierAt_eq_consumerCarrierAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    uvSectionS8AllOrdersCarrierAt d t k j =
      uvSectionS8AllOrdersConsumerCarrierAt d t k j := by
  classical
  unfold uvSectionS8AllOrdersCarrierAt uvSectionS8AllOrdersConsumerCarrierAt
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  have hpin : σ (σ.symm 0) = 0 := Equiv.apply_symm_apply σ 0
  have hwindow := uvLongWindowGen_eq_of_sectionLength
    (F := F) d.hT 0 (i := σ.symm 0) σ hpin β d.ξ d.G d.frame
    (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius k
    (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) (vacuumTreeSystole d.T / 4)
    (fun i => j.2.1 (σ i))
    (fun i => ((Fin.cons (0 : Q[d.T]) j.2.2 : Fin (j.1 + 2) → Q[d.T]) (σ i)))
    (uvSectionFieldLength_dom_at_consumer_degree d.hT 0 σ)
  exact congrArg (fun z : ℂ => (σ.sign : ℂ) * z) hwindow

/-- The fixed-order raw coefficient is the same permutation carrier used by the finite-volume
chart index, with the pinned source coordinate removed from the gauge product. -/
theorem uvSectionS8AllOrdersRawCoefficientAt_eq_consumerCarrierAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k n : ℕ)
    (α : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → Q[d.T]) :
    uvSectionS8AllOrdersRawCoefficientAt d t k n α q =
      uvSectionS8AllOrdersConsumerCarrierAt d t k ⟨n, α, q⟩ := by
  classical
  unfold uvSectionS8AllOrdersRawCoefficientAt uvSectionS8AllOrdersConsumerCarrierAt
  rw [div_eq_mul_inv]
  rfl

/-- The generic `(k,n,labels)` sum is exactly the all-orders carrier mass on the dependent index
`FiniteVolumeJetIndex`; no coefficient or permutation multiplicity changes in this reindexing. -/
theorem uvSectionS8AllOrdersRawChartMassAt_eq_consumerCarrierMass
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (κ ρ sc : ℝ)
    (hρ : 0 < ρ) (hsc : 0 < sc) :
    uvSectionS8AllOrdersRawChartMassAt d t κ ρ sc =
      ∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[d.T] κ ρ sc j *
          ‖uvSectionS8AllOrdersConsumerCarrierAt d t k j‖) := by
  classical
  unfold uvSectionS8AllOrdersRawChartMassAt
  apply tsum_congr
  intro k
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_prod']
  simp_rw [tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro α hα
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [uvSectionS8AllOrdersRawCoefficientAt_eq_consumerCarrierAt]
    · intro q hq
      exact mul_nonneg (le_of_lt (finiteVolumeJetChartWeight_pos Γ[d.T] κ ρ sc hρ hsc
        ⟨n, α, q⟩)) (norm_nonneg _)
  · intro α hα
    exact Finset.sum_nonneg fun q hq =>
      mul_nonneg (le_of_lt (finiteVolumeJetChartWeight_pos Γ[d.T] κ ρ sc hρ hsc
        ⟨n, α, q⟩)) (norm_nonneg _)

/-- The selector's analytic line data gives summability, while the eventual activity denominator
also needs one member-uniform numerical ceiling for this planar weighted norm. -/
@[expose] def UVSectionLongNativeFastLineNormCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (κline Lfast : ℝ) : Prop :=
  firstStepPlanarWeightedNorm
      ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2))
      (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) ≤ Lfast

/-- A raw all-orders Markov mass on the pinned consumer carrier transfers to the physical
`LongNativeInput`; the consumer length identity and the root-gauge cancellation are both retained. -/
theorem uvSectionS8LongNativeInput_of_uniform_rawCarrierMass
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (F : Family) (P : VacuumPacketOneMember W support s b)
    (Nseed : ℕ) (H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap κ ρ a budget : ℝ)
    (hρ : 0 < ρ) (hCd : 0 ≤ Cd) (hbudget : 0 ≤ budget)
    (hRawMass : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent
        planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap,
      ∀ᶠ t in (SProd.sprod (Filter.atTop : Filter ℕ)
          (Filter.atTop : Filter (Finset HexVertex))),
        uvSectionS8AllOrdersRawChartMassAt d.toPhysicalDatum t κ ρ (s.val / 2) ≤
          ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
              Real.sqrt (d.toPhysicalDatum.T.scale * (s.val / 2))))) :
    LongNativeInput P
      (fun β (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent
        planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) =>
          d.toPhysicalDatum.T)
      (fun _ d => uvSectionS8PhysicalRowsOfDatum d.toPhysicalDatum)
      κ ρ Cd cd (a / (2 * Real.sqrt (24 * H))) budget := by
  have hCarrierMass : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent
        planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap,
      ∀ᶠ t in (SProd.sprod (Filter.atTop : Filter ℕ)
          (Filter.atTop : Filter (Finset HexVertex))),
        (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
          ENNReal.ofReal (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
              Real.sqrt (d.toPhysicalDatum.T.scale * (s.val / 2)))) := by
    filter_upwards [hRawMass] with β hβ
    intro d
    filter_upwards [hβ d] with t ht
    have hReindex := uvSectionS8AllOrdersRawChartMassAt_eq_consumerCarrierMass
      d.toPhysicalDatum t κ ρ (s.val / 2) hρ (half_pos s.property)
    have hLength : ∀ k j,
        uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j =
          uvSectionS8AllOrdersConsumerCarrierAt d.toPhysicalDatum t k j :=
      fun k j => uvSectionS8AllOrdersCarrierAt_eq_consumerCarrierAt
        d.toPhysicalDatum t k j
    calc
      _ = ∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
          ENNReal.ofReal (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] κ ρ (s.val / 2) j *
            ‖uvSectionS8AllOrdersConsumerCarrierAt d.toPhysicalDatum t k j‖) := by
        apply tsum_congr
        intro k
        apply tsum_congr
        intro j
        rw [hLength]
      _ = uvSectionS8AllOrdersRawChartMassAt d.toPhysicalDatum t κ ρ (s.val / 2) :=
        hReindex.symm
      _ ≤ _ := ht
  exact uvSectionS8LongNativeInput_of_jointMember_allOrdersCarrierMass
    F P Nseed H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap κ ρ a budget hρ hCd hbudget hCarrierMass

/-- The named site, seed, chart, and stencil caps, together with the selected fast-line and
weighted-leg data, produce all six Markov premises and the required `A₀` smallness. -/
theorem uvSectionLongNativeSelectedMarkovInputs_withSmallness_of_contracts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (η Msite siteRate Bsite : ℝ) (Nsite : ℕ) (lo : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η)
    (hSite : UVSectionLongNativeSiteBudget d η Msite siteRate Bsite)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hChart : UVSectionLongNativeChartCaps d)
    (hStencil : UVSectionLongNativeStencilCaps d Nsite lo η hH hlo hη)
    {κline Ci Cg Mline a : ℝ}
    (ha : 0 ≤ a) (hFloor : a ≤ floorRate)
    (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κline)
    (hFastData : UVSectionLongNativeFastLineData d κline Ci Cg Mline)
    (hExternal : UVSectionLongNativeExternalRate d)
    (hWeightedRate : UVSectionLongNativeWeightedLegRateCap d a) :
    ∃ (chart : ∀ p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)], Bool →
        TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
      (Mspec A₀ Lfast : ℝ) (Bw : ℝ≥0∞),
      let V := (Fintype.card X[d.T] : ℝ)
      let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
      let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
      0 ≤ Mspec ∧ 0 ≤ A₀ ∧ Real.sqrt A₀ ≤ η / 4 ∧
      V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ Mspec ∧
      V⁻¹ * (∑ χ : χs,
        ‖kasteleynSymbol (P.K d.i).weights
          (torusFirstStepActualModeMomentum d.G.twist χ) * symbol χ - 1‖) ≤ A₀ ∧
      (∀ p tag, vacuumTorusEndpointSplitMass d.Q d.hT (P.K d.i).weights d.G.twist tag p ≠ 0 →
        ‖((chart p tag).patchMatrix (P.K d.i).weights d.G.twist).det‖ ≠ 0) ∧
      (∀ x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        (∑' p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)],
          if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
            ENNReal.ofReal (Real.exp (siteRate * vacuumTorusInputSize p)) *
              ENNReal.ofReal
                (uvUnaryTorusPatchActivity d.Q d.hT (P.K d.i).weights d.G.twist
                  η Msite chart p)
          else 0) ≤
        ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β)) ∧
      (let f (q : HexCoord ⧸ Γ[d.T]) :=
        (Fintype.card X[d.T] : ℂ)⁻¹ * ∑ χ : χs, symbol χ * χ (-q)
       firstStepTorusWeightedNorm Γ[d.T] (a * Real.sqrt (s.val / 2)) f ≤ Lfast) ∧
      (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        uvWeightedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          (d.receiverRadius d.hReceiverPoint) a (s.val / 2) 1
          (fun x => uvSectionOwnerDist d.T 0 x.1) x) ≤ Bw := by
  obtain ⟨chart, hdet, hsite, hsize, ⟨Mspec, hMspec, hspec⟩, _⟩ :=
    uvSectionLongNativeMarkovCore_of_threeContracts d η Msite siteRate Bsite Nsite
      hSite hSeed hChart
  obtain ⟨Mstencil, hMstencil, _, hstencil⟩ :=
    uvSectionLongNativeStencilInput_of_caps d Nsite lo η hH hlo hη hStencil hSeed
  let Lfast := firstStepPlanarWeightedNorm
      ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2))
      (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) +
    8 * ((Ci * 4 ^ jetMaxOrder) / (s.val / 2))
  have hfast := uvSectionLongNativeFastLine_of_selectedData d hFastRate hFastData
  obtain ⟨Bw, hBw⟩ := uvSectionLongNativeWeightedLeg_of_selectedCaps d ha hFloor hExternal
    hWeightedRate
  have hA0 : 0 ≤ (η / 4) ^ 2 := sq_nonneg _
  have hA0η : Real.sqrt ((η / 4) ^ 2) ≤ η / 4 := by
    rw [Real.sqrt_sq (by positivity : 0 ≤ η / 4)]
  refine ⟨chart, Mspec, (η / 4) ^ 2, Lfast, Bw, ?_⟩
  dsimp only
  exact ⟨hMspec.le, hA0, hA0η, hspec, hstencil, hdet, hsite, hfast, hBw⟩

/-- The effective rate requested by both selected fast-line producers after the floor-rate cap. -/
@[expose] def UVSectionLongNativeEffectiveFastRateCap
    (a κline floorRate : ℝ) : Prop :=
  Real.rpow 2 (1 / 4 : ℝ) * a ≤ min κline floorRate

/-- Compatibility of the analytic shell line constant with the coefficient used by the
receiver-column estimate. -/
@[expose] def UVSectionLongNativeReceiverLineCoefficientCap
    (Ci c₁ : ℝ) : Prop := Ci ≤ c₁

/-- The receiver coefficient cap enlarges the analytic line bound used by the stencil while
leaving the fast-line smallness constant unchanged. -/
theorem uvSectionLongNativeDiagonalControl_of_receiverCoefficientCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    {a κline Ci c₁ Cg M : ℝ}
    (hRate : UVSectionLongNativeEffectiveFastRateCap a κline floorRate)
    (hLine : UVSectionLongNativeFastLineData d (min κline floorRate) Ci Cg M)
    (hCoeff : UVSectionLongNativeReceiverLineCoefficientCap Ci c₁) :
    UVSectionLongNativeEffectiveFastRateCap a κline floorRate ∧
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (P.O d.i d.y)
          (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
        (min κline floorRate) s.val c₁ Cg) := by
  rcases hLine with ⟨_, hControl, _, _, _⟩
  exact ⟨hRate, hControl.map (fun C => C.monoConst hCoeff le_rfl)⟩

/-- The receiver cap and external-column contract give the all-orders stencil condition and
the same-member column bound on the selected physical datum. -/
theorem uvSectionLongNativeEntryColumnAndCompensator_of_receiverCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (c₁ extBound : ℝ) (hc₁ : 0 < c₁)
    (hReceiverCap : b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁))
    (hColumn : ∀ (i : W.weights) (_z : DressedSourceParameter s.val b)
      (T : RGTorusShape) (twist : Fin 3 → ℂ),
      uvExternalL1 T (P.cut i) twist *
        uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound) :
    2 * ((Fintype.card JetMultiIndex : ℝ) * (c₁ / s.val)) *
        (6 * b * s.val + s.val * (12 * b * s.val)) < 1 ∧
      uvExternalL1 d.T (P.cut d.i) d.G.twist *
        uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hCaps, _, _⟩ :=
    uvSectionS8JointMemberPlanarReserves d
  let setup := sourceFastSetup d.frame.family d.frame.member
  have hScale : setup.s0.val = s.val := by
    change (sourceFastSetup d.frame.family d.frame.member).s0.val = s.val
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rfl
  have hSmall : setup.s0.val ≤ 1 := by rw [hScale]; exact hCaps.scale
  have hY : ‖setup.y‖ ≤ b * setup.s0.val := by
    change ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤
      b * (sourceFastSetup d.frame.family d.frame.member).s0.val
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rw [show (sourceFastSetup (P.fast d.i) d.y).y = d.y.val by rfl,
      show (sourceFastSetup (P.fast d.i) d.y).s0.val = s.val by rfl]
    calc
      ‖d.y.val‖ ≤ physicalChartParameterNorm d.y.val :=
        vacuumPlanar_memberParameter_norm_le _
      _ ≤ b * s.val := d.y.property
  have hCol := uvReceivingColumnConst_le_four_of_compensatorNorm setup hSmall hc₁
    P.hb.le hY hReceiverCap
  have hq : 2 * ((Fintype.card JetMultiIndex : ℝ) * (c₁ / s.val)) *
      (6 * b * s.val + s.val * (12 * b * s.val)) < 1 := by
    simpa [setup, hScale, mul_assoc, mul_left_comm, mul_comm] using hCol.1
  exact ⟨hq, hColumn d.i d.y d.T d.G.twist⟩

end TiltedIsing.Impl.RG.Packet3
