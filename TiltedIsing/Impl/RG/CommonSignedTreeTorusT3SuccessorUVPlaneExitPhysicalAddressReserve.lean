-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOriginalPlaneDatumReserveBridge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneQuarticSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionNestedMass
import Mathlib.Tactic

/-! # The pinned reserve of the original address rows at the quartet level

The pinned address reserve of `uvOriginalPlaneQuartetRowsOfAddress` (carry, self and branch data)
is assembled from the physical child pinned reserve on the original fast addresses
(`physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks`) through the generic
nested-child bound and the layout series, exactly as in the prepared physical quartet, but with the
section mask retained on the fast children.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal Classical

private theorem addressChild_normalize {t : ℝ} (ht : 0 < t) (m : ℕ) (A Q : ℝ≥0∞) :
    (m.factorial : ℝ≥0∞)⁻¹ *
      (((m.factorial : ℝ≥0∞)*A + (if m = 2 then Q else 0)) / ENNReal.ofReal (t^m)) =
        (ENNReal.ofReal t)⁻¹ ^ m * (if m = 2 then A + Q/2 else A) := by
  have hf : (m.factorial : ℝ≥0∞) * (m.factorial : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top _)
  rw [ENNReal.ofReal_pow ht.le, div_eq_mul_inv, ENNReal.inv_pow, ← mul_assoc,
    mul_comm _ ((ENNReal.ofReal t)⁻¹ ^ m), mul_add]
  rw [← mul_assoc, mul_comm _ (m.factorial : ℝ≥0∞), hf, one_mul]
  by_cases hm : m = 2
  · subst m
    norm_num [Nat.factorial, div_eq_mul_inv, mul_comm]
  · simp [hm]

private theorem addressQuartic_layoutNormalization {r k : ℕ}
    (d : UVPlaneQuarticDatum r k) {t : ℝ} (ht : 0 < t) (G C A Q : ℝ≥0∞) :
    let m (i : Fin (r+1)) := (d.val.family.words i).length
    let N i := (((m i).factorial : ℝ≥0∞) * A + (if m i = 2 then Q else 0)) /
      ENNReal.ofReal (t^(m i))
    ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))⁻¹) *
      (G^k * (C^r * ∏ i, N i)) ≤
      ((r+1).factorial : ℝ≥0∞)⁻¹ *
        (G^k * C^r * (ENNReal.ofReal t)⁻¹ ^ (2*(r+k)+4) * (A * (A + Q/2)^r)) := by
  intro m N
  have hfac :
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))⁻¹) =
        ((r+1).factorial : ℝ≥0∞)⁻¹ * ∏ i, ((m i).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    simp only [ENNReal.ofReal_natCast]
    have hEq (i : Fin (r+1)) :
        (((m i).factorial : ℝ≥0∞)⁻¹) = ENNReal.ofReal (((m i).factorial : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    have hP : (∏ i, ((m i).factorial : ℝ≥0∞))⁻¹ =
        ∏ i, ((m i).factorial : ℝ≥0∞)⁻¹ := by
      calc
        _ = ENNReal.ofReal ((∏ i, ((m i).factorial : ℝ))⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
          simp only [ENNReal.ofReal_natCast]
        _ = _ := by
          rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
          simp only [hEq]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top (fun _ _ => ENNReal.natCast_ne_top _)))
      (Or.inl (ENNReal.natCast_ne_top _)), hP]
  rw [hfac]
  calc
    _ = ((r+1).factorial : ℝ≥0∞)⁻¹ *
        (G^k * C^r * ∏ i, (((m i).factorial : ℝ≥0∞)⁻¹ * N i)) := by
      rw [Finset.prod_mul_distrib]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      rw [mul_assoc (G^k * C^r)]
      apply mul_le_mul' le_rfl
      exact uvPlaneQuarticDatum_childProduct_le d le_self_add
        (fun i => ((m i).factorial : ℝ≥0∞)⁻¹ * N i)
        (fun i => (addressChild_normalize ht (m i) A Q).le)

/-- The layout reserve of one original correction datum, history and output order on the masked
fast address rows is paid by the all-marks child cap. -/
theorem uvOriginalPlaneAddress_layoutReservedMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b r : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (V : Finset Pt) (F : PhysicalT3PlaneShellCutoff)
    (d : JetKernelOneStepColorDatum (r+1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (π : Equiv.Perm (Fin d.external)) (pin : Fin d.external) (x₀ : Pt) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let S := uvPlaneSupportSites sites
    let wave := uvUnaryPlaneWindowEmit (d := b) site sites u emit
    let amp (P : TorusFirstTreesPlanarInput) := vacuumPlanarAllocatedAmplitude D β ξ weights P []
    let fastRow : UVPlaneFastRawAddress inputs orders b → SourceWord → (k : ℕ) →
        (Fin k → JetLeg) → (Fin k → Pt) → ℂ :=
      fun j w k a x => if ∀ i, x i ∈ V then
        j.weight (fun i j => fast (site i - site j)) loc wave amp S J w k a x else 0
    let m (i : Fin (r+1)) := (d.family.words i).length
    let comp (i : Fin (r+1)) :=
      if m i = 2 then ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*(l.magnitude : ℝ)) else 0
    let N i := (((m i).factorial : ℝ≥0∞) * cap + comp i) / ENNReal.ofReal (t^(m i))
    uvPlaneCorrectionLayoutReservedMass F g (uvPlaneRawRowsOfAddress fastRow)
        (fun _ _ _ => UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S)
        κ s c d π h pin x₀ ≤
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))⁻¹) *
        (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
          ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i) := by
  classical
  intro l J S wave amp fastRow m comp N
  have hL (j : UVPlaneFastRawAddress inputs orders b) :
      0 ≤ UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S j := by
    rcases j with j | ⟨k,I,P,h⟩
    · cases j
      exact le_rfl
    · change 0 ≤ UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
        (.inr ⟨k,I,P,h⟩ : UVPlaneFastRawAddress inputs orders b)
      rw [UVPlaneFastRawAddress.length_eq_assignedChildLength]
      exact uvPlaneAssignedChildLength_nonneg sites h
  unfold uvPlaneCorrectionLayoutReservedMass
  refine uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren g G hκ hc d.family h
    (F.internal d.pairs) π pin x₀ d.mask
    (fun i v => (uvPlaneRawRowsOfAddress fastRow) [] (d.family.words i).length
      (Prod.fst ∘ v) (Prod.snd ∘ v))
    (fun _ _ j => UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S j)
    (fun _ _ j => hL j) N ?_
  intro i j x
  have hm : 0 < m i := by
    change 0 < (d.family.words i).length
    rw [d.length]
    omega
  have hchild := physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks
    D β ξ weights (d := b) (p := p) hm fast emit site loc sites u inputs orders hsite j x y ht κ s c
    G.scale_pos cap (hCap x) (fun v _ => ∀ k, (v k).2 ∈ V)
  have hdiv : ∀ z : ℝ≥0∞, z ≤ _ / ENNReal.ofReal (t^(m i)) → z ≤ N i := fun z hz => hz
  refine le_trans (le_of_eq (tsum_congr fun v => ?_)) hchild
  apply congrArg (ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
    jetPositionWeight κ s (Prod.snd ∘ v.val)) * ·)
  unfold PhysicalT3PlaneRows.reservedMass
  change (∑ a : UVPlaneFastRawAddress inputs orders b, _) = _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hv : ∀ k, (v.val k).2 ∈ V
  · simp only [fastRow, uvPlaneRawRowsOfAddress, Function.comp_apply, ite_eq_left hv]
    rw [ite_eq_left (show ∀ k : Fin (m i), (v.val k).2 ∈ V from hv)]
  · simp only [fastRow, uvPlaneRawRowsOfAddress, Function.comp_apply, ite_eq_right hv, enorm_zero,
      mul_zero]
    rw [ite_eq_right (show ¬ ∀ k : Fin (m i), (v.val k).2 ∈ V from hv)]

/-- The layout series of the masked original address rows is bounded by the geometric budget of
the physical prepared quartet. -/
theorem uvOriginalPlaneAddress_layoutSeries_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (V : Finset Pt)
    (F : PhysicalT3PlaneShellCutoff) (pin : Fin 4) (x₀ : Pt) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let S := uvPlaneSupportSites sites
    let wave := uvUnaryPlaneWindowEmit (d := b) site sites u emit
    let amp (P : TorusFirstTreesPlanarInput) := vacuumPlanarAllocatedAmplitude D β ξ weights P []
    let fastRow : UVPlaneFastRawAddress inputs orders b → SourceWord → (k : ℕ) →
        (Fin k → JetLeg) → (Fin k → Pt) → ℂ :=
      fun j w k a x => if ∀ i, x i ∈ V then
        j.weight (fun i j => fast (site i - site j)) loc wave amp S J w k a x else 0
    let T := (ENNReal.ofReal t)⁻¹
    let Q := ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ))
    let b₀ := 512*T^2*((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s))*(cap + Q/2)
    let g₀ := 1024*T^2*ENNReal.ofReal (Cg*s)
    (∑' r, ∑' k, ∑ d : UVPlaneQuarticDatum r k, ∑ π, ∑ h,
      uvPlaneCorrectionLayoutReservedMass F g (uvPlaneRawRowsOfAddress fastRow)
        (fun _ _ _ => UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S)
        κ s c d.val π h (Fin.cast d.property.1.symm pin) x₀) ≤
      (24576*T^4*cap) / ((1-b₀)*(1-g₀)) := by
  classical
  intro l J S wave amp fastRow T Q b₀ g₀
  refine uvPlaneQuarticDatum_totalMass_le_of_layoutCap
    (fun r k d π h => uvPlaneCorrectionLayoutReservedMass F g (uvPlaneRawRowsOfAddress fastRow)
      (fun _ _ _ => UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S)
      κ s c d.val π h (Fin.cast d.property.1.symm pin) x₀)
    T (ENNReal.ofReal (Cg*s)) ((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s)) cap
    (cap + Q/2) ?_
  intro r k d π h
  have hq : d.val.pairs - h.1.val.toList.length = k := by
    rw [uvPlaneCorrectionHistory_treeLength d.val h, d.property.2]
    omega
  have hl := uvOriginalPlaneAddress_layoutReservedMass_le_of_allMarks D β ξ weights (b := b)
    fast emit site loc sites u inputs orders hsite y g G hκ hc ht cap hCap V F d.val h π
      (Fin.cast d.property.1.symm pin) x₀
  refine hl.trans ?_
  rw [hq, ENNReal.ofReal_pow (mul_nonneg G.gram_pos.le G.scale_pos.le)]
  simpa only [mul_assoc, Q, l, T] using
    addressQuartic_layoutNormalization d ht (ENNReal.ofReal (Cg*s))
      ((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s)) cap Q

/-- The pinned address reserve of the original carry, self and branching rows, with the section
mask retained on the fast children, is at most the carry cap plus twice the layout budget. This
is the quartet-level `hres` for `uvPlaneTaggedSectionMaskComplement_support_coeffMass_le_of_pinDecay`
at every pin and every pinned site, independently of the window `V`. -/
theorem uvOriginalPlaneQuartet_pinnedAddressReservedMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (V : Finset Pt)
    (A : AdaptedInfraredCutoffData) (V₀ : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l₀ : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (pin : Fin 4) (x₀ : Pt) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let S := uvPlaneSupportSites sites
    let wave := uvUnaryPlaneWindowEmit (d := b) site sites u emit
    let amp (P : TorusFirstTreesPlanarInput) := vacuumPlanarAllocatedAmplitude D β ξ weights P []
    let fastRow : UVPlaneFastRawAddress inputs orders b → SourceWord → (k : ℕ) →
        (Fin k → JetLeg) → (Fin k → Pt) → ℂ :=
      fun j w k a x => if ∀ i, x i ∈ V then
        j.weight (fun i j => fast (site i - site j)) loc wave amp S J w k a x else 0
    let T := (ENNReal.ofReal t)⁻¹
    let Q := ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ))
    let b₀ := 512*T^2*((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s))*(cap + Q/2)
    let g₀ := 1024*T^2*ENNReal.ofReal (Cg*s)
    let B := (24576*T^4*cap) / ((1-b₀)*(1-g₀))
    uvPlanePinnedReservedMass (uvOriginalPlaneQuartetRowsOfAddress F.correction g fastRow)
      (fun _ _ => UVPlaneQuartetNestedAddress.length (F := F.correction)
        (UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S)) κ s c pin x₀ ≤
      (24 : ℝ≥0∞) * cap / ENNReal.ofReal (t^4) + B + B := by
  classical
  intro l J S wave amp fastRow T Q b₀ g₀ B
  have hSeries := uvOriginalPlaneAddress_layoutSeries_le_of_allMarks D β ξ weights (b := b)
    fast emit site loc sites u inputs orders hsite y g G hκ hc ht cap hCap V F.correction pin x₀
  have hEq := uvOriginalPlaneQuartet_pinnedAddressReservedMass_eq_prepared A V₀ F l₀ g fastRow
    (UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S) κ s c pin x₀
  have hPrepared := uvPlanePreparedQuartic_pinnedReservedMass_le_of_layoutSeries A V₀ F l₀ g
    (uvPlaneRawRowsOfAddress fastRow)
    (fun _ _ _ => UVPlaneFastRawAddress.length (P := inputs) (O := orders) (d := b) S)
    κ s c G.scale_pos.le pin x₀ (B := B) hSeries
  rw [hEq]
  refine hPrepared.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  -- the carry row
  have hchild := physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks
    D β ξ weights (d := b) (p := p) (m := 4) (by norm_num) fast emit site loc sites u inputs orders
    hsite pin x₀ y ht κ s c G.scale_pos cap (hCap x₀) (fun v _ => ∀ k, (v k).2 ∈ V)
  have h24 : (((4 : ℕ).factorial : ℝ≥0∞) * cap +
      (if (4 : ℕ) = 2 then ENNReal.ofReal (t^2) *
        ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)) else 0)) /
        ENNReal.ofReal (t^4) = (24 : ℝ≥0∞) * cap / ENNReal.ofReal (t^4) := by
    norm_num [Nat.factorial]
  refine le_trans (le_of_eq ?_) (hchild.trans (le_of_eq h24))
  unfold uvPlanePinnedReservedMass
  refine tsum_congr fun v => ?_
  apply congrArg (ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
    jetPositionWeight κ s (Prod.snd ∘ v.val)) * ·)
  unfold PhysicalT3PlaneRows.reservedMass
  change (∑ a : UVPlaneFastRawAddress inputs orders b, _) = _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hv : ∀ k, (v.val k).2 ∈ V
  · simp only [fastRow, uvPlaneRawRowsOfAddress, Function.comp_apply, ite_eq_left hv]
    rfl
  · simp only [fastRow, uvPlaneRawRowsOfAddress, Function.comp_apply, ite_eq_right hv, enorm_zero,
      mul_zero]

end TiltedIsing.Impl.RG.Packet3
