-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongRooted
import Mathlib.Tactic

/-! # The size and branching factors of the long-plane vacuum sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal

/-- The weighted line bound follows from the lattice covariance mass.
There are two colours and two line orientations as in the unweighted sum. -/
theorem vacuumPlanarAbsorbedWeightedLine_row_le (f : HexCoord → ℂ)
    {a b M : ℝ} (hab : a ≤ b)
    (hm : Summable (fun x => firstIntegrationSpatialWeight b x * ‖f x‖))
    (hM : (∑' x, firstIntegrationSpatialWeight b x * ‖f x‖) ≤ M) (x : HexVertex) :
    (∑' y, vacuumPlanarAbsorbedLine (fun d => (firstIntegrationSpatialWeight a d : ℂ) * f d) x y) ≤
      ENNReal.ofReal (8 * Real.exp 2 * M) := by
  rw [vacuumPlanarAbsorbedLine_row_sum]
  have h (d : HexCoord) : ‖(firstIntegrationSpatialWeight a d : ℂ) * f d‖ ≤
      firstIntegrationSpatialWeight b d * ‖f d‖ := by
    rw [norm_mul, Complex.norm_real]
    unfold firstIntegrationSpatialWeight
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
  have hsum := hm.of_nonneg_of_le (fun _ => norm_nonneg _) h
  have hle := (hsum.tsum_le_tsum h hm).trans hM
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.exp 2),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)), ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle) bot_le

/-- Bound the actual long-plane rows using the planar patches
and a common rooted spatial activity cap. The bound keeps the allocation
factor and starts at the unary connected order. -/
theorem physicalVacuumTreeSplit_longPlane_allocated_mass_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hweight : cut.cutoff.weights = K.weights)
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
    {E : Finset CoefficientRgEdge} {n k : ℕ} (word : Fin (n+1) → E)
    (owner : Fin (n+1) → Fin (k+1)) {s H c δ η : ℝ}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hη : 0 < η) (Pline d : ℝ≥0∞) :
    let weight := firstIntegrationSpatialWeight (c * Real.sqrt s)
    let line := vacuumPlanarAbsorbedLine (fun x =>
      (weight x : ℂ) * physicalVacuumNativeLatticeRow S.family S.member O j x)
    let reserved (P : TorusFirstTreesPlanarInput) := ENNReal.ofReal (Real.exp ((δ + 2*c) * P.edges.card)) *
      ∑ t, vacuumPlanarSplitActivity Q K.weights L M B u m a t P
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x : HexVertex, (∑' P, if x ∈ P.support then reserved P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) P.support else 0) ≤ d) →
    4 * (Pline * d / ENNReal.ofReal η) ≤ 1/4 →
    let A := VacuumRegularTorusAllocatedTuple D T word owner
    let I := Σ (p : A) (h : VacuumTorusTupleHistory p.val),
      let a : VacuumRegularAllocatedHistory D T (k := k+1) word := ⟨owner,p,h⟩
      {v : a.Lifts hT // vacuumTreeSystole T / 4 ≤ a.treeLength hT v}
    let row (i : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
      (.longPlane j ⟨owner,i.1,i.2.1⟩ i.2.2.val i.2.2.property)
    let decay := Real.exp (-c * (Real.sqrt (1 / (24*H)) * Real.sqrt ((T.scale : ℝ)*s)))
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (decay / a^(n+1)) *
      (d * (1/4)^k * ENNReal.ofReal (δ⁻¹ ^ n * sourceAllocationFactor owner)) := by
  intro weight line reserved hline hroot hbranch A I row decay
  let F (P : TorusFirstTreesPlanarInput) := Real.exp (2*c * P.edges.card)
  have hF (P : TorusFirstTreesPlanarInput) : 0 ≤ F P := Real.exp_nonneg _
  have hres (P : TorusFirstTreesPlanarInput) :
      ENNReal.ofReal (Real.exp (δ * P.edges.card)) *
        (ENNReal.ofReal (F P) * ∑ t, vacuumPlanarSplitActivity Q K.weights L M B u m a t P) =
        reserved P := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    dsimp only [F, reserved]
    rw [← Real.exp_add, ← add_mul]
  have habs := physicalVacuumBarePlanarCutoff_weightedAllocatedMass_of_rootedActivity
    Q S O j K hK u W B hGram L M m a hm ha ha₁ hdet weight (fun _ => Real.exp_nonneg _)
    hlocal hmass (Subtype.val ∘ word) owner F hF hδ hη Pline d hline
    (by intro x; simpa only [hres] using hroot x) hbranch
  have hlong := physicalVacuumTreeSplit_longPlane_allocated_mass_le_weightedBare
    D β ξ hT G cut S O r word owner j hs hs₁ hH hc
  let P := VacuumPlanarTuple T (Subtype.val ∘ word) owner
  let f (v : P) (h : VacuumBarePlanarHistory v.val.1) :=
    (∏ l, F (v.val.1 l)) * vacuumBarePlanarLineWeight v.val.1 weight h *
      ‖physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O (Subtype.val ∘ word) owner v h j‖
  let B₀ := d * (1/4)^k * ENNReal.ofReal (δ⁻¹ ^ n * sourceAllocationFactor owner)
  have hpositive : 0 < a^(n+1) := pow_pos ha _
  have hbulk : (∑' v : P, ∑' h : VacuumBarePlanarHistory v.val.1, ENNReal.ofReal (f v h)) ≤
      ENNReal.ofReal ((a^(n+1))⁻¹) * B₀ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left habs bot_le)
    rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro z
    apply ENNReal.tsum_le_tsum
    intro h
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpositive.le)]
    apply ENNReal.ofReal_le_ofReal
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpositive.le]
    field_simp
    exact le_rfl
  have hlong' : (∑' i : I, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal decay *
      (∑' v : P, ∑' h, ENNReal.ofReal (f v h)) := by
    have h := hlong
    dsimp only at h
    simpa only [f, F, ← hweight] using h
  refine hlong'.trans ?_
  change ENNReal.ofReal decay * (∑' v : P, ∑' h, ENNReal.ofReal (f v h)) ≤ _
  calc
    _ ≤ ENNReal.ofReal decay * (ENNReal.ofReal ((a^(n+1))⁻¹) * B₀) :=
      mul_le_mul_of_nonneg_left hbulk bot_le
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ decay from Real.exp_nonneg _), ← div_eq_mul_inv]

end TiltedIsing.Impl.RG.Packet3

