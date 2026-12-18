-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneVertex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionHistoryMass
import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Tactic

/-! # The original ordered vertex at one raw outgoing pin -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped BigOperators ENNReal

/-- Insert the original internal window and the permuted outgoing query
into the full occurrence configuration. The external pin moves to its
preimage under the original output alternation. The embedding retains
every position and derivative label. -/
@[expose] def uvPlanePinnedVertexEmbedding {q n : ℕ}
    (S : Finset (Fin (q+q) → JetLeg × Pt)) (π : Equiv.Perm (Fin n))
    (pin : Fin n) (site : Pt) :
    ({y : Fin n → JetLeg × Pt // (y pin).2 = site} × ↥S) ↪
      {z : Fin (q+q+n) → JetLeg × Pt // (z (sourceRetainedBlock q n (π.symm pin))).2 = site} where
  toFun v := ⟨Fin.append v.2.val (v.1.val ∘ π), by
    change (Fin.append v.2.val (v.1.val ∘ π) (Fin.natAdd (q+q) (π.symm pin))).2 = site
    rw [Fin.append_right, Function.comp_apply, π.apply_symm_apply]
    exact v.1.property⟩
  inj' := by
    intro v w h
    have he := congrArg (fun z => z.val) h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      have hi := congrFun he (Fin.natAdd (q+q) (π.symm i))
      simpa only [Fin.append_right, Function.comp_apply, π.apply_symm_apply] using hi
    · apply Subtype.ext
      funext i
      have hi := congrFun he (Fin.castAdd n i)
      simpa only [Fin.append_left] using hi

/-- The embedding reconstructs the very occurrence configuration used
by the finite ordered vertex. It does so independently of the selected
history or the source allocation. -/
theorem uvPlanePinnedVertexEmbedding_occurrences {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)} {w : SourceWord}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (pin : Fin n) (site : Pt) (y : {y : Fin n → JetLeg × Pt // (y pin).2 = site})
    (v : PhysicalT3ProductionVertex a w S) :
    (uvPlanePinnedVertexEmbedding S v.2.1 pin site (y,v.2.2.1)).val =
      physicalT3PlaneOccurrences (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) v := rfl

/-- The ordered vertex's empty-word normalization is the product of
the original input factorials times the connected-order factorial in
the denominator. The output alternation sign has unit norm. -/
theorem uvPlaneVertex_emptyWord_normalization {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (f : Fin ([] : SourceWord).length → Fin (r+1)) (π : Equiv.Perm (Fin n)) :
    ‖physicalT3CutoffVertexFactor [] f π * jetKernelOneStepDatumNormalization a‖ =
      (((r+1).factorial : ℝ) * ∏ i, ((a.words i).length.factorial : ℝ))⁻¹ := by
  have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
    simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
  have hf (i : Fin (r+1)) : subword [] f i = [] := by simp [subword]
  have hN : ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ) =
      (∏ i, ((a.words i).length.factorial : ℝ))⁻¹ := by
    simpa only [mul_one, norm_one, one_div] using jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  simp only [physicalT3CutoffVertexFactor, hf, List.length_nil, Nat.factorial_zero, Nat.cast_one,
    mul_one, Finset.prod_const_one, norm_mul, norm_inv, Complex.norm_natCast, hsign]
  rw [mul_assoc, mul_comm ((n.factorial : ℝ)⁻¹), ← div_eq_mul_inv, hN, mul_inv_rev, mul_comm]

/-- At fixed original history and output permutation the finite
internal window is dominated by the complete literal-pivot sum.
The original empty-word datum and alternation normalization is
retained throughout this bound. -/
theorem uvPlaneCorrectionVertex_reservedMass_le_of_pinnedChildren
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (S : Finset (Fin (q+q) → JetLeg × Pt)) (π : Equiv.Perm (Fin n))
    (pin : Fin n) (site : Pt)
    (K : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg × Pt) → ℂ)
    (N : Fin (r+1) → ℝ≥0∞)
    (hChild : ∀ i j t, (∑' v : {v : Fin (a.words i).length → JetLeg × Pt // (v j).2 = t},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
        jetPositionWeight κ s (Prod.snd ∘ v.val)) * ‖K i v.val‖ₑ) ≤ N i) :
    let z (u : S) : PhysicalT3ProductionVertex a [] S := ⟨Fin.elim0,π,u,h⟩
    let length (u : S) :=
      vacuumPlanarContractionLength (fun b w =>
        firstIntegrationLatticeLength ((u.val (Fin.castAdd q b)).2 -
          (u.val (Fin.natAdd q w)).2)) h.2.val
    (∑' y : {y : Fin n → JetLeg × Pt // (y pin).2 = site}, ∑ u : S,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * length u)) *
        jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val)) *
        ‖physicalT3PlaneVertexFactor g.value (z u)‖ₑ *
        ∏ i, ‖K i (physicalT3PlaneChildWord (Prod.fst ∘ y.val)
          (Prod.snd ∘ y.val) (z u) i)‖ₑ) ≤
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((a.words i).length.factorial : ℝ))⁻¹) *
        (ENNReal.ofReal ((Cg*s)^(q-h.1.val.toList.length)) *
          ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i) := by
  classical
  intro vertex length
  let e := uvPlanePinnedVertexEmbedding S π pin site
  let F : ℝ≥0∞ :=
    ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((a.words i).length.factorial : ℝ))⁻¹)
  let H (z : Fin (q+q+n) → JetLeg × Pt) :=
    let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))
    let d (b w : Fin q) := firstIntegrationLatticeLength ((z (Fin.castAdd n (Fin.castAdd q b))).2 -
      (z (Fin.castAdd n (Fin.natAdd q w))).2)
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumPlanarContractionLength d h.2.val)) *
      jetPositionWeight κ s (fun i => (z (sourceRetainedBlock q n i)).2) *
      s ^ jetWordOrder (fun i => (z (sourceRetainedBlock q n i)).1)) *
      ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ₑ *
      ∏ i, ‖K i (z ∘ (a.words i).get)‖ₑ
  let row (y : {y : Fin n → JetLeg × Pt // (y pin).2 = site}) (u : S) :=
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * length u)) *
      jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val)) *
      ‖physicalT3PlaneVertexFactor g.value (vertex u)‖ₑ *
      ∏ i, ‖K i (physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) (vertex u) i)‖ₑ
  have he (y : {y : Fin n → JetLeg × Pt // (y pin).2 = site}) (u : S) :
      row y u = F * H (e (y,u)).val := by
    have hret (i : Fin n) : (e (y,u)).val (sourceRetainedBlock q n i) = y.val (π i) :=
      Fin.append_right _ _ _
    have hint (i : Fin (q+q)) : (e (y,u)).val (Fin.castAdd n i) = u.val i :=
      Fin.append_left _ _ _
    have hpos : jetPositionWeight κ s (fun i => (y.val (π i)).2) =
        jetPositionWeight κ s (Prod.snd ∘ y.val) := by
      change jetPositionWeight κ s ((Prod.snd ∘ y.val) ∘ π) = _
      simp only [jetPositionWeight, jetPositionDiameter_permute]
    have hj : jetWordOrder (fun i => (y.val (π i)).1) = jetWordOrder (Prod.fst ∘ y.val) :=
      Equiv.sum_comp π (fun i => (y.val i).1.2.order)
    have hChildWord (i : Fin (r+1)) :
        physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) (vertex u) i =
          (e (y,u)).val ∘ (a.words i).get := rfl
    have hNorm : ‖physicalT3CutoffVertexFactor (s := r+1) [] Fin.elim0 π * jetKernelOneStepDatumNormalization a‖ₑ = F := by
      rw [← ofReal_norm, uvPlaneVertex_emptyWord_normalization]
    simp only [row, H, hChildWord, physicalT3PlaneVertexFactor, vertex, hint, hret, hpos, hj,
      length, enorm_mul, hNorm]
    ac_rfl
  change (∑' y, ∑ u, row y u) ≤ _
  simp_rw [he, ← tsum_fintype (L := SummationFilter.unconditional S)]
  rw [← ENNReal.tsum_prod' (f := fun yz => F * H (e yz).val), ENNReal.tsum_mul_left]
  apply mul_le_mul' le_rfl
  refine (ENNReal.tsum_comp_le_tsum_of_injective e.injective (fun z => H z.val)).trans ?_
  exact uvPlaneCorrectionHistory_reservedMass_le_of_pinnedChildren g G hκ hc a h (π.symm pin)
    site K N hChild

/-- Pinned child bounds measured in raw ordered words pay exactly the
input factorials. The connected-order factor remains. -/
theorem uvPlaneVertex_emptyWord_enorm_mul_childFactorials {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (f : Fin ([] : SourceWord).length → Fin (r+1)) (π : Equiv.Perm (Fin n)) :
    ‖physicalT3CutoffVertexFactor [] f π * jetKernelOneStepDatumNormalization a‖ₑ *
      (∏ i, ((a.words i).length.factorial : ℝ≥0∞)) = (((r+1).factorial : ℝ≥0∞)⁻¹) := by
  let R : ℝ := (r+1).factorial
  let B : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hB : 0 < B := Finset.prod_pos fun _ _ => by positivity
  have hcast : (∏ i, ((a.words i).length.factorial : ℝ≥0∞)) = ENNReal.ofReal B := by
    unfold B
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    simp only [ENNReal.ofReal_natCast]
  rw [← ofReal_norm, uvPlaneVertex_emptyWord_normalization, hcast,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hR.le hB.le))]
  change ENNReal.ofReal ((R*B)⁻¹ * B) = _
  rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hB.ne', one_mul,
    ENNReal.ofReal_inv_of_pos hR]
  simp [R]

end TiltedIsing.Impl.RG.Packet3
