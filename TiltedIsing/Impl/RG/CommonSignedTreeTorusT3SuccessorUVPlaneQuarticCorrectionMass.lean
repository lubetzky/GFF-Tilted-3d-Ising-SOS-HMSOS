-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionPhysicalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneQuarticSeries
import Mathlib.Tactic

/-! # All degree and arity slices of the pinned plane correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal Classical

private theorem correctionChild_normalize {t : ℝ} (ht : 0 < t) (m : ℕ) (A Q : ℝ≥0∞) :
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

private theorem correctionQuartic_layoutNormalization {r k : ℕ}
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
        (fun i => (correctionChild_normalize ht (m i) A Q).le)

/-- The reserve-weighted sum of individual ordinary and compensating
plane correction histories at one literal outgoing site. The internal
assignment windows are arbitrary and may vary with the original datum. -/
theorem physicalT3_uvPlaneQuarticCorrection_reservedMass_le_of_allMarks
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
    (S : ∀ (r k : ℕ) (d : UVPlaneQuarticDatum r k),
      Finset (Fin (d.val.pairs+d.val.pairs) → JetLeg × Pt))
    (pin : ∀ (r k : ℕ) (d : UVPlaneQuarticDatum r k), Fin d.val.external) (x₀ : Pt) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (d := b)
      (fun a b => fast (site a - site b)) loc (uvUnaryPlaneWindowEmit site sites u emit) inputs
    let L (k : orders) (U : Finset (Fin (2*b))) (j : (R k.val [] U).Index) :=
      uvPlaneAssignedChildLength sites j.2.2
    let M (r k : ℕ) (datum : UVPlaneQuarticDatum r k)
        (π : Equiv.Perm (Fin datum.val.external))
        (h : JetKernelOneStepWickHistories datum.val.family.blackVertex datum.val.family.whiteVertex) :=
      let d := datum.val
      let S := S r k datum
      let pin := pin r k datum
      let m (i : Fin (r+1)) := (d.family.words i).length
      let raw (i : Fin (r+1)) (v : Fin (m i) → JetLeg × Pt) :=
        physicalT3PlaneOuterRawRows J (uvPlaneSupportSites sites) orders R [] (m i)
          (Prod.fst ∘ v) (Prod.snd ∘ v)
      let len (i : Fin (r+1)) (v : Fin (m i) → JetLeg × Pt) :=
        uvPlaneOuterRawRowLength J (uvPlaneSupportSites sites) orders R L (Prod.fst ∘ v) (Prod.snd ∘ v)
      let a := d.family
      let vertex (z : S) : PhysicalT3ProductionVertex a [] S := ⟨Fin.elim0,π,z,h⟩
      let word (v : Fin d.external → JetLeg × Pt) (z : S) (i : Fin (r+1)) :=
        physicalT3PlaneChildWord (Prod.fst ∘ v) (Prod.snd ∘ v) (vertex z) i
      let child (v : Fin d.external → JetLeg × Pt) (z : S) (i : Fin (r+1)) := raw i (word v z i)
      letI _childFinite v z i : Fintype (child v z i).Index := (child v z i).finite
      (∑' v : {v : Fin d.external → JetLeg × Pt // (v pin).2 = x₀}, ∑ z : S,
        if ∀ i, d.mask i (Prod.fst ∘ word v.val z i) then
          ∑ j : (i : Fin (r+1)) → (child v.val z i).Index,
            ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
              ((∑ i, len i (word v.val z i) (j i)) + physicalT3PlaneVertexSelectedLength (vertex z)))) *
              jetPositionWeight κ s (Prod.snd ∘ v.val) * s ^ jetWordOrder (Prod.fst ∘ v.val)) *
              ‖physicalT3PlaneVertexFactor g.value (vertex z) *
                ∏ i, (child v.val z i).amplitude (j i)‖ₑ
        else 0)
    let T := (ENNReal.ofReal t)⁻¹
    let Q := ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*(l.magnitude : ℝ))
    let b₀ := 512*T^2*((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s))*(cap + Q/2)
    let g₀ := 1024*T^2*ENNReal.ofReal (Cg*s)
    (∑' r, ∑' k, ∑ d, ∑ π, ∑ h, M r k d π h) ≤
      (24576*T^4*cap) / ((1-b₀)*(1-g₀)) := by
  classical
  intro l J R L M T Q b₀ g₀
  apply uvPlaneQuarticDatum_totalMass_le_of_layoutCap M T (ENNReal.ofReal (Cg*s))
    ((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s)) cap (cap + Q/2)
  intro r k d π h
  have hq : d.val.pairs - h.1.val.toList.length = k := by
    rw [uvPlaneCorrectionHistory_treeLength d.val h, d.property.2]
    omega
  have hl := physicalT3_uvPlaneCorrectionLayout_reservedMass_le_of_allMarks
    D β ξ weights (b := b) fast emit site loc sites u inputs orders hsite y g G hκ hc ht cap hCap
      d.val h (S r k d) π (pin r k d) x₀
  refine hl.trans ?_
  rw [hq, ENNReal.ofReal_pow (mul_nonneg G.gram_pos.le G.scale_pos.le)]
  simpa only [mul_assoc, Q, l, T] using
    correctionQuartic_layoutNormalization d ht (ENNReal.ofReal (Cg*s))
      ((Fintype.card JetLeg : ℝ≥0∞)*ENNReal.ofReal (Ci/s)) cap Q

/-- Reindex the original quartic correction sum by its residual pair
count. The compatible history and outgoing permutation are unchanged. -/
theorem uvPlaneQuarticCorrection_tsum_eq_pairSlices (r : ℕ)
    (M : (d : {d : JetKernelOneStepColorDatum (r+1) // d.external = 4}) →
      Equiv.Perm (Fin d.val.external) →
      JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex → ℝ≥0∞) :
    (∑' d, ∑ π, ∑ h, M d π h) =
      ∑' k, ∑ d : UVPlaneQuarticDatum r k, ∑ π, ∑ h, M ⟨d.val,d.property.1⟩ π h := by
  let A := {d : JetKernelOneStepColorDatum (r+1) // d.external = 4}
  let Hist (d : JetKernelOneStepColorDatum (r+1)) :=
    Equiv.Perm (Fin d.external) × JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let I := Σ d : A, Hist d.val
  let J := Σ k : ℕ, Σ d : UVPlaneQuarticDatum r k, Hist d.val
  let f (j : J) : I := ⟨⟨j.2.1.val, j.2.1.property.1⟩, j.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨k,a,x⟩ ⟨l,b,y⟩ he
      have hd : a.val = b.val := congrArg (fun i : I => i.1.val) he
      have hk : k = l := by
        have ha := a.property.2
        have hb := b.property.2
        rw [hd, hb] at ha
        omega
      subst l
      have hab : a = b := Subtype.ext hd
      subst b
      have hx : x = y := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      subst y
      rfl
    · rintro ⟨d,π,h⟩
      have hr := uvPlaneCorrectionHistory_arity_le_pairs d.val h
      refine ⟨⟨d.val.pairs-r, ⟨d.val,d.property,?_⟩,π,h⟩,rfl⟩
      omega
  let e := Equiv.ofBijective f hf
  let R (i : I) := M i.1 i.2.1 i.2.2
  have hs : (∑' j : J, R (f j)) = ∑' i : I, R i := e.tsum_eq R
  have hsum (d : A) : (∑' x : Hist d.val, M d x.1 x.2) = ∑ π, ∑ h, M d π h := by
    change (∑' x : Equiv.Perm (Fin d.val.external) ×
        JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex,
        M d x.1 x.2) = _
    rw [ENNReal.tsum_prod']
    simp only [tsum_fintype]
  calc
    _ = ∑' i : I, R i := by
      change _ = ∑' i : Σ d : A, Hist d.val, M i.1 i.2.1 i.2.2
      rw [ENNReal.tsum_sigma']
      exact tsum_congr fun d => (hsum d).symm
    _ = ∑' j : J, R (f j) := hs.symm
    _ = _ := by
      change (∑' j : Σ k : ℕ, Σ d : UVPlaneQuarticDatum r k, Hist d.val,
        M ⟨j.2.1.val, j.2.1.property.1⟩ j.2.2.1 j.2.2.2) = _
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro k
      rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun d _ => hsum ⟨d.val, d.property.1⟩

end TiltedIsing.Impl.RG.Packet3
