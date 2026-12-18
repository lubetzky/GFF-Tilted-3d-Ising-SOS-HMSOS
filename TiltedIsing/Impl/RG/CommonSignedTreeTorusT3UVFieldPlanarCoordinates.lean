-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarProjectedWindowMember
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldZeroOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarEndpointOrders
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedDegree
import Mathlib.Tactic

/-! # The planar receiving limits and their endpoint sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

local instance nativeUVPlanarWindowEndpointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The independent planar patch windows converge on each receiving coordinate,
and their limiting rows have balanced labels. Their projected readouts,
with the order-zero residual subtracted, sum to the corrected endpoint. -/
theorem physicalT3_uvPlanarFieldCoordinateLimits_of_memberBounds
    [JetSamplingKernel]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (ε : ConditionalRGDegreeParameter)
    (hw : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤)
    (κ : {x : ℝ // 0 < x}) {ρ η Ci Cg Cp d : ℝ}
    (hs : s.val ≤ 1) (hη : 0 < η) (hSpace : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hd : 0 ≤ d)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ ENNReal.ofReal d)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let r := infraredScale O.shell 0
    let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
    let input := PhysicalT2BulkHistory.input (movingNativeChart O) V 0
    let radius := infraredScale D.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    let Γ := torusFirstStepModePeriodLattice T
    let phase := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D)
    let window (k : ℕ) (t : Finset HexVertex) (j : FiniteVolumeJetIndex Γ) :=
      let n := j.1
      let α := j.2.1
      let q := j.2.2
      ∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ h, phase (α h.succ).1 (u.1 h)) *
          physicalT3NativeUVPlanarTaggedRoot g (K t) k u.2 (n+2) α
            (@Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let jet (k : ℕ) := if k = 0 then
      bilinearForm G.modes (Matrix.diagonal
        (physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y))) else 0
    JetKernelTreeShellControl g κ.val r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ.val r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    ∀ x : ℝ, 0 ≤ x →
    16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹ * d +
      (6 * ρ ^ 2 + ρ ^ 4) * ‖y.val‖ ≤ x →
    (Ci / Cg) * x ≤ 1 →
    (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    ∀ h₀ : input.FiniteAt κ.val ρ radius,
    ∃ (plane : ℕ → Algebra G.modes) (row : ℕ → FiniteVolumeJetIndex Γ → ℂ),
      HasSum (fun k => proj (plane k))
        (proj (G.read D κ.val ρ 0 (G.periodize D κ.property.le hρ 0 input h₀) - jet 0)) ∧
      (∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window k t) - jet k))
        atTop (𝓝 (proj (plane k)))) ∧
      (∀ k j, Tendsto (fun t => window k t j) atTop (𝓝 (row k j))) ∧
      (∀ k n (α : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun h => (α h).1) →
        ∀ q, row k ⟨n,α,q⟩ = 0) ∧
      (∀ t j, window 0 t j = row 0 j) := by
  intro O D r V input radius g K Γ phase window proj jet control hPoint
    x hx hBudget hSmallEndpoint hReserve h₀
  have hdO : O.shell.dStar = s := (P.chart i y).1
  have hScale : r = s.val := by
    simp only [r, infraredScale, pow_zero, div_one, hdO]
  have hrLe : r ≤ 1 := hScale.trans_le hs
  have hSpatial : κ.val * Real.sqrt r ≤ a.val := by
    rw [hScale]
    linarith only [hSpace, hη, mul_nonneg κ.property.le (Real.sqrt_nonneg s.val)]
  have hReserve' : 1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 := by
    rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, ← one_div] at hReserve
  have hRootLower : (15 / 11 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hRootInv : 1 / Real.sqrt 2 ≤ (11 / 15 : ℝ) :=
    (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by linarith)
  have hUnary : 1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 := by
    linarith only [hReserve', hRootInv]
  obtain ⟨hE, hEnvelope, _⟩ := vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_anchored
    Q (P.K i) P.packingSize (P.packing i) sites y a c
    (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O)
    ε s κ η ρ hs hη hSpace hc hρ.le hρε (ENNReal.ofReal d) ENNReal.ofReal_ne_top hbound
  let E := (vacuumPlanarOuterOrdinaryInteraction Q (P.K i) P.packingSize (P.packing i)
    sites y a c (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O)
    hE).toJetKernel
  let cost := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹
  have hCost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hEbound : E.normAt κ.val ρ s.val ≤ ENNReal.ofReal (cost * d) := by
    rw [ENNReal.ofReal_mul hCost]
    exact hEnvelope
  let A := vacuumPlanarCompensatedEnvelope E
    (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
  have hCompensation := vacuumPlanarCompensatedEnvelope_normAt_le_of_ordinaryBudget E y.val
    s.property le_rfl hEbound (mul_nonneg hCost hd)
  change (vacuumPlanarCompensatedEnvelope E
    (JetKernel.localize O.shell.p s.val (coefficientRgCompensatingJet y.val))).normAt
      κ.val ρ s.val ≤ _ at hCompensation
  have hA : A.normAt κ.val ρ r ≤ ENNReal.ofReal x := by
    simpa only [A, hScale, hdO] using hCompensation.trans (ENNReal.ofReal_le_ofReal hBudget)
  have hFin : A.FiniteAt κ.val ρ r := hA.trans_lt ENNReal.ofReal_lt_top
  have hSmall : (Ci / Cg) * (A.normAt κ.val ρ r).toReal / 2 < 1 := by
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
    rw [ENNReal.toReal_ofReal hx] at hReal
    have hMul := mul_le_mul_of_nonneg_left hReal (div_nonneg control.line_pos.le control.gram_pos.le)
    linarith only [hMul.trans hSmallEndpoint]
  have hJet : HasSum (fun k => proj (jet k)) (proj (jet 0)) := by
    refine (hasSum_ite_eq (0 : ℕ) (proj (jet 0))).congr_fun ?_
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [jet, hk]
  obtain ⟨hMass, hSeries⟩ := physicalT3_nativeUVPlanarProjected_hasSum_of_sameMemberOuterBounds
    Q P i y sites a c ε hw G κ hs hη hSpace hc hρ hρε hd hbound hx hBudget
    hSmallEndpoint hReserve control
  let I := jetKernelCanonicalIntegration (fun _ => g)
  let term := untrimmedRootTerms I 0
    (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c
      (ENNReal.ofReal d) ENNReal.ofReal_ne_top hbound) 1
  let row (k : ℕ) (j : FiniteVolumeJetIndex Γ) :=
    ∑' z : {z // physicalT3NativeUVPrimitiveOrder I id z = k},
      (term z.val).periodizedRelativeRow Γ (j.1+1) j.2.1
        (fun h => phase (j.2.1 h.succ).1) j.2.2
  have hPointLimit : ∀ k j, Tendsto (fun t => window k t j) atTop (𝓝 (row k j)) := by
    rintro k ⟨n, α, q⟩
    have hRadius : radius = r/2 := by
      simp only [radius, r, infraredScale, pow_zero, div_one]
      rfl
    have hRootMass : (∑' z, (term z).normAt κ.val ρ (r/2)) < ⊤ := by
      rw [← hRadius]
      exact hMass
    exact physicalT3_nativeUVPlanarTaggedRootImages_tendsto_canonicalFiber_of_memberEnvelope
      Q P i y sites a c (ENNReal.ofReal d) ENNReal.ofReal_ne_top hbound E
      (vacuumPlanarOuterOrdinaryInteraction_value_norm Q (P.K i) P.packingSize (P.packing i)
        sites y a c (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) hE)
      hρ Γ n α (fun h => phase (α h.succ).1)
      (fun h => finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
        (torusFirstStepOrientationCharacter G.twist)⁻¹
        (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) (α h.succ).1)
      q k control hPoint hSpatial hrLe hFin hUnary hReserve' hSmall hRootMass
  refine ⟨_, row, hSeries h₀ jet hJet, ?_, hPointLimit, ?_, ?_⟩
  · intro k
    exact physicalT3_nativeUVPlanarProjectedWindow_tendsto_of_memberEnvelope
      Q P i y sites a c (ENNReal.ofReal d) ENNReal.ofReal_ne_top hbound E
      (vacuumPlanarOuterOrdinaryInteraction_value_norm Q (P.K i) P.packingSize (P.packing i)
        sites y a c (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) hE)
      hρ G k (jet k) control hPoint hSpatial hrLe hFin hUnary hReserve' hSmall hMass
  · intro k n α ha q
    simp only [row]
    calc
      _ = ∑' _ : {z // physicalT3NativeUVPrimitiveOrder I id z = k}, (0 : ℂ) := by
        apply tsum_congr
        intro z
        exact (term z.val).periodizedRelativeRow_zero_of_not_balanced Γ phase n
          (fun h => (α h).1) ha (fun h => (α h).2) q
      _ = 0 := tsum_zero
  · rintro t ⟨n, α, q⟩
    have hEq (t' : Finset HexVertex) : window 0 t' ⟨n,α,q⟩ = window 0 t ⟨n,α,q⟩ := by
      dsimp only [window]
      refine tsum_congr fun u => ?_
      rw [physicalT3_uvPlanarTaggedRoot_zero_congr g
        (U := K t') (V := K t) rfl u.2]
    exact tendsto_nhds_unique tendsto_const_nhds
      ((hPointLimit 0 ⟨n,α,q⟩).congr fun t' => hEq t' )

end TiltedIsing.Impl.RG.Packet3
