-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneOrderedTupleFactorial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareOrderedRooting
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries
import Mathlib.Tactic

/-! # The native weighted planar field mass for every positive source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- All labelled source images and compatible planar field histories
are summed together on the original bare carrier. The incidence reserve
preserves geometric control in source order. The length weight includes
the connecting paths of the endpoints that emit the fields. -/
theorem physicalFieldBarePlanarCutoff_weightedWordMass_of_rootedReserve_with_factorial
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (internal : TorusFirstTreesPlanarInput → ℝ) (hInternal : ∀ P, 0 ≤ internal P)
    {κ s η : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 < η)
    (hJet : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2)
    (out : Finset (Fin (2*G.modes))) (hOut : out.Nonempty)
    {n : ℕ} (e : Fin (n+1) → CoefficientRgEdge)
    {δ v R : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hR : 0 ≤ R) (Pline : ℝ≥0∞) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let fw (x : HexCoord) := (firstIntegrationSpatialWeight (κ * Real.sqrt s) x : ℂ) * f x
    let line := vacuumPlanarAbsorbedLine fw
    let A P := (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P) *
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * internal P) + 2*η*P.edges.card))
    let reserve P := ENNReal.ofReal (Real.exp (δ * P.edges.card)) * A P
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x : HexVertex, (∑' P, if x ∈ P.support then reserve P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) P.support else 0) ≤ ENNReal.ofReal R) →
    4 * (Pline * ENNReal.ofReal R / ENNReal.ofReal v) ≤ 1/4 →
    let J k (owner : Fin (n+1) → Fin (k+1)) :=
      Σ p : VacuumPlanarTuple T e owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let I := Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), J k owner
    let length (i : I) := (∑ v, internal (i.2.2.1.val.1 v)) +
      physicalFieldBarePlanarLineLength i.2.2.1.val.1 i.2.2.2
    let row (i : I) := physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O e i.2.1 i.2.2.1 i.2.2.2 j out
    let major (i : I) := Real.exp (κ * Real.sqrt (s * length i)) * ‖row i‖
    let CE := max 5 (2 * Real.exp 1 / η)
    let Z := (out.card.factorial : ℝ) * CE^out.card / (Real.sqrt s)^out.card
    Summable major ∧ (∑' i, major i) ≤ (2*R*Z) * ((2 * max 1 δ⁻¹)/a)^(n+1) := by
  intro f fw line A reserve hline hroot hbranch J I length row major CE Z
  have hZ : 0 ≤ Z := by unfold Z CE; positivity
  have hCoeff : 0 < a^(n+1) := pow_pos ha _
  let F (i : I) := (((a^(n+1) * Real.exp (κ * Real.sqrt (s * length i))) : ℝ) : ℂ) * row i
  have hgeom (k : ℕ) (o : Fin (n+1) → Fin (k+1)) :
      (∑' i : J k o, ENNReal.ofReal ‖F ⟨k,o,i⟩‖) ≤
        ENNReal.ofReal ((R*Z) * (max 1 δ⁻¹)^(n+1) * (1/4)^k * sourceAllocationFactor o) := by
    have h := fieldTreeSplit_planarAllocated_mass_le_of_tupleBounds T e o
      (ι := fun p => PhysicalFieldBarePlanarHistory p G.modes)
      (fun p i => ENNReal.ofReal ‖F ⟨k,o,p,i⟩‖) (ENNReal.ofReal Z) A line hδ
      (fun p => physicalFieldBarePlanarCutoff_weightedOrderedTupleBound_of_localMass_with_factorial
        Q G S O j K hK u W B hGram L M m a hm ha ha₁ hdet hlocal hmass
        internal hInternal hκ hs hs₁ hη hJet out hOut e k o p)
    have hmass := vacuumTreeSplit_fixedOwner_rootedOrder_le k (o 0)
      TorusFirstTreesPlanarInput.support reserve line
      (fun x y => by dsimp only [line,vacuumPlanarAbsorbedLine]; rw [add_comm])
      v hv Pline (ENNReal.ofReal R) hline hroot (blackVertex (e 0).1)
    rw [ENNReal.tsum_sigma']
    refine h.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hmass.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left' hbranch k) bot_le)) bot_le) bot_le).trans ?_)
    have hquarter : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      simp
    rw [hquarter, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/4)]
    have hfac : 0 ≤ sourceAllocationFactor o := by unfold sourceAllocationFactor; positivity
    rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR (by positivity)),
      ← ENNReal.ofReal_mul hZ]
    apply ENNReal.ofReal_le_ofReal
    have hp : δ⁻¹ ^ n ≤ (max 1 δ⁻¹)^(n+1) :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (le_max_right ..) _).trans
        (pow_le_pow_right₀ (le_max_left ..) (Nat.le_succ _))
    calc
      _ = (R * Z * (1/4)^k * sourceAllocationFactor o) * δ⁻¹ ^ n := by ring
      _ ≤ (R * Z * (1/4)^k * sourceAllocationFactor o) * (max 1 δ⁻¹)^(n+1) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  obtain ⟨hsum,hbound⟩ := vacuumSigmaAllocatedOrders_norm_le J F (mul_nonneg hR hZ)
    (zero_le_one.trans (le_max_left _ _)) hgeom
  have hnorm (i : I) : ‖F i‖ = a^(n+1) * major i := by
    unfold F major
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg hCoeff.le (Real.exp_nonneg _)), mul_assoc]
  refine ⟨(summable_mul_left_iff hCoeff.ne').mp (hsum.congr hnorm),?_⟩
  have hreal : a^(n+1) * (∑' i, major i) ≤ 2*(R*Z)*(2*max 1 δ⁻¹)^(n+1) := by
    simp_rw [hnorm] at hbound
    rwa [tsum_mul_left] at hbound
  exact ((le_div_iff₀' hCoeff).mpr hreal).trans_eq (by rw [div_pow]; ring)

end TiltedIsing.Impl.RG.Packet3

