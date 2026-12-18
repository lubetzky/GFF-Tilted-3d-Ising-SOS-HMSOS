-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneRawChildPinnedMass
import Mathlib.Tactic

/-! # The pinned nested plane correction bound on ordinary and local children -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal Classical

/-- At one original correction datum, compatible history and output order,
the nested reserved mass is paid by the all-marks bare tuple cap and the
actual local compensating quadratic at the original pin of each child. -/
theorem physicalT3_uvPlaneCorrectionLayout_reservedMass_le_of_allMarks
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
    (d : JetKernelOneStepColorDatum (r+1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (S : Finset (Fin (d.pairs+d.pairs) → JetLeg × Pt))
    (π : Equiv.Perm (Fin d.external)) (pin : Fin d.external) (x₀ : Pt) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (d := b)
      (fun a b => fast (site a - site b)) loc (uvUnaryPlaneWindowEmit site sites u emit) inputs
    let L (k : orders) (U : Finset (Fin (2*b))) (j : (R k.val [] U).Index) :=
      uvPlaneAssignedChildLength sites j.2.2
    let m (i : Fin (r+1)) := (d.family.words i).length
    let raw (i : Fin (r+1)) (v : Fin (m i) → JetLeg × Pt) :=
      physicalT3PlaneOuterRawRows J (uvPlaneSupportSites sites) orders R [] (m i)
        (Prod.fst ∘ v) (Prod.snd ∘ v)
    let len (i : Fin (r+1)) (v : Fin (m i) → JetLeg × Pt) :=
      uvPlaneOuterRawRowLength J (uvPlaneSupportSites sites) orders R L (Prod.fst ∘ v) (Prod.snd ∘ v)
    let comp (i : Fin (r+1)) :=
      if m i = 2 then ENNReal.ofReal (t^2) * ENNReal.ofReal (14 * s * (l.magnitude : ℝ)) else 0
    let N i := (((m i).factorial : ℝ≥0∞) * cap + comp i) / ENNReal.ofReal (t^(m i))
    let a := d.family
    let vertex (z : S) : PhysicalT3ProductionVertex a [] S := ⟨Fin.elim0,π,z,h⟩
    let word (v : Fin d.external → JetLeg × Pt) (z : S) (i : Fin (r+1)) :=
      physicalT3PlaneChildWord (Prod.fst ∘ v) (Prod.snd ∘ v) (vertex z) i
    let child (v : Fin d.external → JetLeg × Pt) (z : S) (i : Fin (r+1)) := raw i (word v z i)
    letI childFinite v z i : Fintype (child v z i).Index := (child v z i).finite
    (∑' v : {v : Fin d.external → JetLeg × Pt // (v pin).2 = x₀}, ∑ z : S,
      if ∀ i, d.mask i (Prod.fst ∘ word v.val z i) then
        ∑ j : (i : Fin (r+1)) → (child v.val z i).Index,
          ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
            ((∑ i, len i (word v.val z i) (j i)) + physicalT3PlaneVertexSelectedLength (vertex z)))) *
            jetPositionWeight κ s (Prod.snd ∘ v.val) * s ^ jetWordOrder (Prod.fst ∘ v.val)) *
            ‖physicalT3PlaneVertexFactor g.value (vertex z) *
              ∏ i, (child v.val z i).amplitude (j i)‖ₑ
      else 0) ≤
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))⁻¹) *
        (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
          ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i) := by
  classical
  intro l J R L m raw len comp N a vertex word child
  refine uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren g G hκ hc a h S π pin x₀
    d.mask raw len ?_ N ?_
  · intro i v j
    exact uvPlaneOuterRawRowLength_nonneg J (uvPlaneSupportSites sites) orders R L
      (fun _ _ j => uvPlaneAssignedChildLength_nonneg sites j.2.2) _ _ j
  · intro i j pin'
    have hm : 0 < m i := by
      change 0 < (d.family.words i).length
      rw [d.length]
      omega
    have hraw := physicalT3_uvPlaneChild_rawReservedMass_le_of_allMarks D β ξ weights (d := b) (p := p)
      hm fast emit site loc sites u inputs orders hsite j pin' y ht.le κ s c G.scale_pos cap (hCap pin')
    have ht' : 0 < t^(m i) := pow_pos ht _
    apply (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr ht')) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [← ENNReal.tsum_mul_right]
    refine (le_of_eq (tsum_congr fun v => ?_)).trans hraw
    let a := Prod.fst ∘ v.val
    let x := Prod.snd ∘ v.val
    let Y := (raw i v.val).reservedMass (len i v.val) s c
    let T := ENNReal.ofReal (t^(m i))
    change ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s x) * Y * T =
      T * (ENNReal.ofReal (s ^ jetWordOrder a) * ENNReal.ofReal (jetPositionWeight κ s x) * Y)
    rw [ENNReal.ofReal_mul (pow_nonneg G.scale_pos.le _)]
    exact mul_comm _ _

end TiltedIsing.Impl.RG.Packet3
