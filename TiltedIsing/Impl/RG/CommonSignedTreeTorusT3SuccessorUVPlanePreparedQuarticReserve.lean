-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlanePreparedRowLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneQuarticCorrectionMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticSelfIncidence
import Mathlib.Tactic

/-! # Pinned length reserve for the original prepared plane quartet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

private theorem fieldDatum_pinnedReservedMass_cast
    (F : PhysicalT3PlaneShellCutoff) {p} (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) {r n : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (hd : n = d.external) (pin : Fin n) (site : Pt) :
    uvPlanePinnedReservedMass (F.fieldDatumRows g d R) (F.fieldDatumRowLength g R L d _)
        κ s c pin site =
      uvPlanePinnedReservedMass (F.fieldDatumRows g d R) (F.fieldDatumRowLength g R L d _)
        κ s c (Fin.cast hd pin) site := by
  cases hd
  rfl

private theorem reservedMass_eq_zero_of_eq_empty {R : PhysicalT3PlaneRows}
    (h : R = PhysicalT3PlaneRows.empty) (L : R.Index → ℝ) (s c : ℝ) :
    R.reservedMass L s c = 0 := by
  subst R
  let : IsEmpty PhysicalT3PlaneRows.empty.Index := inferInstanceAs (IsEmpty PEmpty)
  exact Finset.sum_of_isEmpty _

/-- Every finite window of original quartic correction data sums a
subset of the complete layout budget with its own internal windows. -/
theorem uvPlaneCorrectionWindow_pinnedQuarticReservedMass_le_layoutSeries
    (F : PhysicalT3PlaneShellCutoff) {p} (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) (hs : 0 ≤ s) (pin : Fin 4) (site : Pt)
    (W : Finset (Σ r : ℕ, JetKernelOneStepColorDatum (r+1))) :
    (∑ a : W, uvPlanePinnedReservedMass (F.fieldDatumRows g a.val.2 R)
      (F.fieldDatumRowLength g R L a.val.2 _) κ s c pin site) ≤
      ∑' r, ∑' k, ∑ d : UVPlaneQuarticDatum r k, ∑ π, ∑ h,
        uvPlaneCorrectionLayoutReservedMass F g R L κ s c d.val π h
          (Fin.cast d.property.1.symm pin) site := by
  let I := Σ r : ℕ, JetKernelOneStepColorDatum (r+1)
  let J := Σ r : ℕ, Σ k : ℕ, UVPlaneQuarticDatum r k
  let fits (a : W) := a.val.2.external = 4 ∧ a.val.1 ≤ a.val.2.pairs
  let mass (a : W) := uvPlanePinnedReservedMass (F.fieldDatumRows g a.val.2 R)
    (F.fieldDatumRowLength g R L a.val.2 _) κ s c pin site
  let term (j : J) := ∑ π, ∑ h, uvPlaneCorrectionLayoutReservedMass F g R L κ s c j.2.2.val π h
    (Fin.cast j.2.2.property.1.symm pin) site
  have hZero (a : W) (ha : ¬fits a) : mass a = 0 := by
    by_cases he : a.val.2.external = 4
    · have hn : ¬a.val.1 ≤ a.val.2.pairs := fun hr => ha ⟨he,hr⟩
      let : IsEmpty (JetKernelOneStepWickHistories a.val.2.family.blackVertex a.val.2.family.whiteVertex) :=
        ⟨fun h => hn (uvPlaneCorrectionHistory_arity_le_pairs a.val.2 h)⟩
      dsimp only [mass]
      rw [fieldDatum_pinnedReservedMass_cast F g R L κ s c a.val.2 he.symm,
        uvPlaneCorrectionDatum_pinnedReservedMass_eq_layoutSum F g R L κ s c _ _ _ hs]
      simp only [Finset.sum_of_isEmpty, Finset.sum_const_zero]
    · let Y := {v : Fin 4 → JetLeg × Pt // (v pin).2 = site}
      unfold mass uvPlanePinnedReservedMass
      trans (∑' _ : Y, (0 : ℝ≥0∞))
      · apply tsum_congr
        intro v
        have hEmpty :
            F.fieldDatumRows g a.val.2 R [] 4 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val) =
              PhysicalT3PlaneRows.empty := by
          unfold PhysicalT3PlaneShellCutoff.fieldDatumRows
          rw [dite_eq_right (Ne.symm he)]
        rw [reservedMass_eq_zero_of_eq_empty hEmpty, mul_zero]
      · exact tsum_zero
  let embed (a : {a : W // fits a}) : J :=
    ⟨a.val.val.1, a.val.val.2.pairs - a.val.val.1, ⟨a.val.val.2, a.property.1,
      (Nat.add_sub_of_le a.property.2).symm⟩⟩
  have hInject : Function.Injective embed := by
    intro a b hab
    let forget (d : J) : I := ⟨d.1,d.2.2.val⟩
    exact Subtype.ext (Subtype.ext (congrArg forget hab))
  have hterm (a : {a : W // fits a}) : mass a.val = term (embed a) := by
    have hc := fieldDatum_pinnedReservedMass_cast F g R L κ s c a.val.val.2 a.property.1.symm pin site
    exact hc.trans (uvPlaneCorrectionDatum_pinnedReservedMass_eq_layoutSum F g R L κ s c
      a.val.val.2 (Fin.cast a.property.1.symm pin) site hs)
  change (∑ a : W, mass a) ≤ _
  calc
    _ = ∑ a ∈ Finset.univ.filter fits, mass a := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases ha : fits a
        · rw [ite_eq_left ha]
        · rw [ite_eq_right ha, hZero a ha]
    _ = ∑' a : {a : W // fits a}, term (embed a) := by
      rw [tsum_fintype]
      simpa only [hterm] using Finset.sum_subtype (p := fits) (Finset.univ.filter fits) (by simp) mass
    _ ≤ ∑' a : J, term a := ENNReal.tsum_comp_le_tsum_of_injective hInject term
    _ = _ := by simp only [J, ENNReal.tsum_sigma', term, tsum_fintype]

/-- At shell zero, the original prepared quartet inherits the pinned
carry reserve and the full correction layout majorant. -/
theorem uvPlanePreparedQuartic_pinnedReservedMass_le_of_layoutSeries
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (g : JetKernelOneStepPairingData p) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) (hs : 0 ≤ s) (pin : Fin 4) (site : Pt) {B : ℝ≥0∞}
    (hB : (∑' r, ∑' k, ∑ d : UVPlaneQuarticDatum r k, ∑ π, ∑ h,
        uvPlaneCorrectionLayoutReservedMass F.correction g R L κ s c d.val π h
          (Fin.cast d.property.1.symm pin) site) ≤ B) :
    let D := physicalKernelChart A false
    let H (k : ℕ) := (PhysicalT2BulkHistory.state A V k).1
    uvPlanePinnedReservedMass (physicalT3PlanePreparedRows D F H l g R 0)
      (physicalT3PlanePreparedZeroRowLength D F H l g R L _) κ s c pin site ≤
      uvPlanePinnedReservedMass R (L _) κ s c pin site + B + B := by
  intro D H
  let C := F.correction
  let I := Σ r : ℕ, JetKernelOneStepColorDatum (r+1)
  let selfEmbed : JetKernelOneStepCanonicalSelfIndex ↪ I :=
    ⟨fun d => ⟨0,d.datum⟩, fun a b h =>
      canonicalSelf_datum_injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
  let branchEmbed : (Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) ↪ I :=
    ⟨fun d => ⟨d.1+1,d.2⟩, fun _ _ h =>
      Sigma.ext (Nat.add_right_cancel (congrArg Sigma.fst h)) (Sigma.mk.inj_iff.mp h).2⟩
  let mass (d : I) := uvPlanePinnedReservedMass (C.fieldDatumRows g d.2 R)
    (C.fieldDatumRowLength g R L d.2 _) κ s c pin site
  have hMap {K : Type} (W : Finset K) (e : K ↪ I) :
      (∑ a : W, mass (e a.val)) ≤ B := calc
    _ = ∑ a ∈ W, mass (e a) := Finset.sum_coe_sort W (mass ∘ e)
    _ = ∑ a ∈ W.map e, mass a := (Finset.sum_map W e mass).symm
    _ = ∑ a : W.map e, mass a.val := (Finset.sum_coe_sort _ mass).symm
    _ ≤ _ := (uvPlaneCorrectionWindow_pinnedQuarticReservedMass_le_layoutSeries
      C g R L κ s c hs pin site (W.map e)).trans hB
  have hS : (∑ a : C.self, mass (selfEmbed a.val)) ≤ B := hMap C.self selfEmbed
  have hJ : (∑ a : C.branch, mass (branchEmbed a.val)) ≤ B := hMap C.branch branchEmbed
  let Y := {v : Fin 4 → JetLeg × Pt // (v pin).2 = site}
  let W (v : Y) := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
    jetPositionWeight κ s (Prod.snd ∘ v.val))
  let SR (v : Y) (d : C.self) :=
    (C.fieldDatumRows g d.val.datum R [] _ (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
      (C.fieldDatumRowLength g R L d.val.datum _ _ _) s c
  let BR (v : Y) (d : C.branch) :=
    (C.fieldDatumRows g d.val.2 R [] _ (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
      (C.fieldDatumRowLength g R L d.val.2 _ _ _) s c
  have hSelf : (∑' v : Y, W v * ∑ d, SR v d) = ∑ d : C.self, mass (selfEmbed d.val) := by
    simp_rw [Finset.mul_sum, ← tsum_fintype (L := SummationFilter.unconditional C.self)]
    rw [ENNReal.tsum_comm]
    simp only [tsum_fintype]
    rfl
  have hBranch : (∑' v : Y, W v * ∑ d, BR v d) = ∑ d : C.branch, mass (branchEmbed d.val) := by
    simp_rw [Finset.mul_sum, ← tsum_fintype (L := SummationFilter.unconditional C.branch)]
    rw [ENNReal.tsum_comm]
    simp only [tsum_fintype]
    rfl
  let prepared := physicalT3PlanePreparedRows D F H l g R 0
  let len := physicalT3PlanePreparedZeroRowLength D F H l g R L 4
  let carry (v : Y) := (R [] 4 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
    (L 4 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)) s c
  have hsplit (v : Y) :
      W v * (prepared [] 4 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
          (len (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)) s c =
        W v * (carry v + (∑ d, SR v d) + ∑ d, BR v d) :=
    congrArg (W v * ·) (physicalT3_planePreparedZero_reservedMass_eq_branches A V F l g R L 4
      (Prod.fst ∘ v.val) (Prod.snd ∘ v.val) s c)
  change (∑' v : Y, W v * (prepared [] 4 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
    (len (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)) s c) ≤ _
  simp_rw [hsplit, mul_add, ENNReal.tsum_add]
  change _ + (∑' v : Y, W v * ∑ d, SR v d) + (∑' v : Y, W v * ∑ d, BR v d) ≤ _
  rw [hSelf, hBranch]
  exact add_le_add (add_le_add le_rfl hS) hJ

/-- The original mixed shell-zero plane quartic rows have a uniform
per-history length reserve. The carry is paid by the pinned bare tuple
majorant. Each correction keeps its original ordered children, including
local compensators, and uses the summed layout budget. -/
theorem physicalT3_uvPlanePreparedQuartic_pinnedReservedMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (y : PhysicalChartParameter) (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (pin : Fin 4) (x₀ : Pt) :
    let J := JetKernel.localize p s (coefficientRgCompensatingJet y)
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (d := b) (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs
    let L (k : orders) (U : Finset (Fin (2*b))) (j : (R k.val [] U).Index) :=
      uvPlaneAssignedChildLength sites j.2.2
    let raw := physicalT3PlaneOuterRawRows J (uvPlaneSupportSites sites) orders R
    let len (m : ℕ) (a : Fin m → JetLeg) (x : Fin m → Pt) :=
      uvPlaneOuterRawRowLength J (uvPlaneSupportSites sites) orders R L a x
    let chart := physicalKernelChart A false
    let hist (k : ℕ) := (PhysicalT2BulkHistory.state A V k).1
    let T := (ENNReal.ofReal t)⁻¹
    let Q := ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ))
    let b₀ := 512*T^2*((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s))*(cap + Q/2)
    let g₀ := 1024*T^2*ENNReal.ofReal (Cg*s)
    let B := (24576*T^4*cap) / ((1-b₀)*(1-g₀))
    uvPlanePinnedReservedMass (physicalT3PlanePreparedRows chart F hist l g raw 0)
      (physicalT3PlanePreparedZeroRowLength chart F hist l g raw len _) κ s c pin x₀ ≤
      (24 : ℝ≥0∞)*cap / ENNReal.ofReal (t^4) + B + B := by
  intro J R L raw len chart hist T Q b₀ g₀ B
  have hSeries := physicalT3_uvPlaneQuarticCorrection_reservedMass_le_of_allMarks
    D β ξ weights (b := b) fast emit site loc sites u inputs orders hsite y g G hκ hc ht cap hCap
      (fun _ _ d => F.correction.internal d.val.pairs)
      (fun _ _ d => Fin.cast d.property.1.symm pin) x₀
  have hPrepared := uvPlanePreparedQuartic_pinnedReservedMass_le_of_layoutSeries
    A V F l g raw len κ s c G.scale_pos.le pin x₀ (B := B) hSeries
  refine hPrepared.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht _))) (Or.inl ENNReal.ofReal_ne_top)).mpr
  unfold uvPlanePinnedReservedMass
  rw [← ENNReal.tsum_mul_right]
  have hCarry := physicalT3_uvPlaneChild_rawReservedMass_le_of_allMarks D β ξ weights (d := b)
    (m := 4) (by decide) fast emit site loc sites u inputs orders hsite pin x₀ (p := p) y ht.le κ s c
      G.scale_pos cap (hCap x₀)
  calc
    _ = ∑' v : {v : Fin 4 → JetLeg × Pt // (v pin).2 = x₀},
        ENNReal.ofReal (t^4) * (ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val)) *
          ENNReal.ofReal (jetPositionWeight κ s (Prod.snd ∘ v.val)) *
          (raw [] 4 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
            (len 4 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)) s c) := by
      apply tsum_congr
      intro v
      rw [ENNReal.ofReal_mul (pow_nonneg G.scale_pos.le _)]
      exact mul_comm _ _
    _ ≤ _ := by norm_num [Nat.factorial] at hCarry ⊢; exact hCarry

end TiltedIsing.Impl.RG.Packet3
