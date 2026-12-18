-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarTupleLengthReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareOrderedRooting
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries
import Mathlib.Tactic

/-! # All connected orders with the planar winding reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Sum the actual bare planar chart with both the primitive-size and
tree-length reserves. The constants are uniform in the labelled source word
and every positive emitted degree participates in the same sum. -/
theorem physicalFieldBarePlanarSmoothChart_series_lengthMass_le_of_rootedReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart S.family S.member O)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    {n : ℕ} (e : Fin (n+1) → CoefficientRgEdge) {κ ρ s R δ σ τ θ v R₀ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hR : 0 ≤ R) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hθ : 0 < θ) (hv : 0 < v) (hR₀ : 0 ≤ R₀) (Pline : ℝ≥0∞) :
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s)
      (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ R) →
    let c := κ * Real.sqrt 2 + τ
    let t := 2 * R * ρ * Real.sqrt s
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    let selected x := (firstIntegrationSpatialWeight (c * Real.sqrt s) x : ℂ) * fast x
    let size P := ENNReal.ofReal (Real.exp (σ * P.edges.card))
    let reserve P := ENNReal.ofReal (Real.exp (c^2*s/(2*δ)) * Real.exp (δ * P.edges.card))
    let act P := (size P * reserve P) * ENNReal.ofReal (Real.exp (2 * (t * Real.exp 1) * P.edges.card)) *
      ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let line := vacuumPlanarAbsorbedLine selected
    let reserved P := ENNReal.ofReal (Real.exp (θ * P.edges.card)) * act P
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x : HexVertex, (∑' P, if x ∈ P.support then reserved P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) P.support else 0) ≤ ENNReal.ofReal R₀) →
    4 * (Pline * ENNReal.ofReal R₀ / ENNReal.ofReal v) ≤ 1/4 →
    let I (k : ℕ) (owner : Fin (n+1) → Fin (k+1)) :=
      Σ p : VacuumPlanarTuple T e owner, {h : UVPlaneFastTupleHistory p.val.1 // 2 ≤ h.degree}
    let row (i : Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) :=
      let p := i.2.2.1
      let h := i.2.2.2
      let src (j : Fin (n+1)) : Q[T] := torusFirstStepModeCoordinates (vacuumLiftedSourceEdge T e p.val.2 j).1
      ((∏ v, Real.exp (σ * (p.val.1 v).edges.card)) * Real.exp (τ * Real.sqrt (s * h.val.length))) *
        ‖physicalFieldBarePlanarSmoothChart D β ξ K.weights G S O e i.2.1 p h.val
          (Nat.sub_add_cancel h.property) src κ ρ s hρ hs‖
    Summable row ∧ (∑' i, row i) ≤ (2*R₀) * (2 * max 1 θ⁻¹ / a)^(n+1) / s^2 := by
  intro g hg c t fast selected size reserve act line reserved hline hroot hbranch I row
  let factor := a^(n+1) * s^2
  have hfactor : 0 < factor := by unfold factor; positivity
  let F (i : Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) : ℂ := (factor * row i : ℝ)
  have hgeom (k : ℕ) (owner : Fin (n+1) → Fin (k+1)) :
      (∑' i : I k owner, ENNReal.ofReal ‖F ⟨k,owner,i⟩‖) ≤
        ENNReal.ofReal (R₀ * (max 1 θ⁻¹)^(n+1) * (1/4)^k * sourceAllocationFactor owner) := by
    let mass (p : VacuumPlanarTuple T e owner)
        (h : {h : UVPlaneFastTupleHistory p.val.1 // 2 ≤ h.degree}) :=
      ENNReal.ofReal ‖F ⟨k,owner,p,h⟩‖
    have htuple (p : VacuumPlanarTuple T e owner) :
        (∑' h, mass p h) ≤
          1 * (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act line p.val.1 /
            ((k+1).factorial : ℝ≥0∞) / ((n+1).factorial : ℝ≥0∞)) := by
      have h := physicalFieldBarePlanarSmoothChart_tupleLengthMass_le_of_patchGram Q G S O hO K hK
        u W B hGram L M m a hm ha ha₁ hdet hlocal hmass e owner p hκ hρ hs hR hδ hσ hτ hg
      rw [one_mul]
      refine le_trans ?_ h
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro v
      change ENNReal.ofReal ‖F ⟨k,owner,p,v⟩‖ ≤ _
      let chart := physicalFieldBarePlanarSmoothChart D β ξ K.weights G S O e owner p v.val
        (Nat.sub_add_cancel v.property) (fun i =>
          (torusFirstStepModeCoordinates (vacuumLiftedSourceEdge T e p.val.2 i).1 : Q[T])) κ ρ s hρ hs
      let Wlen := Real.exp (τ * Real.sqrt (s * v.val.length))
      have hpos : 0 ≤ ((∏ i, Real.exp (σ * (p.val.1 i).edges.card)) * Wlen) * ‖chart‖ :=
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (Real.exp_nonneg _))
          (norm_nonneg _)
      change ENNReal.ofReal ‖((factor * (((∏ i, Real.exp (σ * (p.val.1 i).edges.card)) * Wlen) *
        ‖chart‖) : ℝ) : ℂ)‖ ≤ (∏ v, size (p.val.1 v)) * ENNReal.ofReal (a^(n+1)) *
          (ENNReal.ofReal Wlen * ENNReal.ofReal (s^2 * ‖chart‖))
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hfactor.le hpos)]
      unfold factor size
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (pow_nonneg ha.le _))]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      ring
    have h := fieldTreeSplit_planarAllocated_mass_le_of_tupleBounds T e owner
      (ι := fun P => {h : UVPlaneFastTupleHistory P // 2 ≤ h.degree}) mass 1 act line hθ htuple
    have hcount := vacuumTreeSplit_fixedOwner_rootedOrder_le k (owner 0)
      TorusFirstTreesPlanarInput.support reserved line
      (fun x y => by dsimp only [line, vacuumPlanarAbsorbedLine]; rw [add_comm])
      v hv Pline (ENNReal.ofReal R₀) hline hroot (blackVertex (e 0).1)
    rw [ENNReal.tsum_sigma']
    refine h.trans ?_
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_right
      (hcount.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hbranch k) bot_le)) bot_le).trans ?_
    have hquarter : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      simp
    rw [hquarter, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/4)]
    have hfac : 0 ≤ sourceAllocationFactor owner := by unfold sourceAllocationFactor; positivity
    rw [← ENNReal.ofReal_mul hR₀, ← ENNReal.ofReal_mul (mul_nonneg hR₀ (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    have hp : θ⁻¹ ^ n ≤ (max 1 θ⁻¹)^(n+1) :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hθ.le) (le_max_right ..) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_succ _))
    calc
      _ = (R₀ * (1/4)^k * sourceAllocationFactor owner) * θ⁻¹ ^ n := by ring
      _ ≤ (R₀ * (1/4)^k * sourceAllocationFactor owner) * (max 1 θ⁻¹)^(n+1) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  obtain ⟨hsum,hbound⟩ := vacuumSigmaAllocatedOrders_norm_le I F hR₀
    (zero_le_one.trans (le_max_left _ _)) hgeom
  have hnorm i : ‖F i‖ = factor * row i := by
    exact Complex.norm_real _ |>.trans (Real.norm_of_nonneg (mul_nonneg hfactor.le
      (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (Real.exp_nonneg _))
        (norm_nonneg _))))
  refine ⟨(summable_mul_left_iff hfactor.ne').mp (hsum.congr hnorm),?_⟩
  simp_rw [hnorm] at hbound
  rw [tsum_mul_left] at hbound
  refine ((le_div_iff₀' hfactor).mpr hbound).trans_eq ?_
  unfold factor
  rw [div_pow]
  ring

end TiltedIsing.Impl.RG.Packet3
