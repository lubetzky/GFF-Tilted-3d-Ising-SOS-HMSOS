-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneAssignedTupleMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTuplePin
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneResidualProfile
import Mathlib.Tactic

/-! # The all-roots assigned plane mass from the patch-Gram envelope

`physicalT3_uvPlaneAssignedTuple_weightedMass_le_of_patchGram` bounds the assigned mass for one
fixed emitted slot per history. The caps consumed by the original-plane child reserve sum over
every emitted slot. Since `degree * t ^ degree <= (2 t) ^ degree`, the sum over the slots is paid by
the same rooted-tree argument at the doubled radius.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

namespace UVPlaneFastTupleHistory

/-- The degree is paid by doubling the radius. -/
theorem degree_mul_mass_le {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}
    (h : UVPlaneFastTupleHistory P) (fast selected : Pt → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (h.degree : ℝ≥0∞) * h.mass fast selected t ≤ h.mass fast selected (t*2) := by
  rw [h.mass_mul_radius fast selected ht (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine mul_le_mul' ?_ le_rfl
  exact_mod_cast (Nat.lt_two_pow_self (n := h.degree)).le

end UVPlaneFastTupleHistory

namespace UVPlanePositiveFastHistory

theorem assignedMass_sum_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) (fast emit : Pt → ℂ)
    (pin : Pt) (h : UVPlanePositiveFastHistory) (root : Fin h.2.2.val.degree)
    {t κ s sMax c η M : ℝ} (ht : 0 ≤ t) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hMax : s ≤ sMax) (hc : 0 ≤ c) (hη : 0 < η) :
    let a := κ * Real.sqrt 2 + c
    let g z := ENNReal.ofReal (firstIntegrationSpatialWeight (a * Real.sqrt s) z * ‖emit z‖)
    let extra (p : TorusFirstTreesPlanarInput) :=
      ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * (p.edges.card : ℝ)))
    let select z := (firstIntegrationSpatialWeight (a * Real.sqrt s) z : ℂ) * fast z
    (∑' z, g z) ≤ ENNReal.ofReal M →
    let d := h.2.2.val.emitterSite root - pin
    (∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength (h.pinnedWord root pin x)))) *
        h.assignedMass D β ξ weights fast emit t κ s pin root x) ≤
      ((∏ i, extra (h.2.1 i)) *
        (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (h.2.1 i) []‖) *
        h.2.2.val.mass fast select (t * max 1 M)) *
        (g d + g (-d))) / ((h.1+1).factorial : ℝ≥0∞) := by
  intro a g extra select hM d
  let H := h.2.2.val
  let C := ENNReal.ofReal (max 1 M)
  let F := ((h.1+1).factorial : ℝ≥0∞)
  let A := ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (h.2.1 i) []‖)
  let E := ENNReal.ofReal (Real.exp (a * Real.sqrt (s * H.length)))
  let q := g (uvPlaneEmissionDisplacement (H.emitter root).2.2 (H.emitterSite root) pin)
  have hq : q ≤ g d + g (-d) := by
    change g (uvPlaneEmissionDisplacement (H.emitter root).2.2 (H.emitterSite root) pin) ≤ _
    unfold uvPlaneEmissionDisplacement
    split
    · have he : pin - H.emitterSite root = -d := (neg_sub _ _).symm
      rw [he]
      exact le_add_self
    · exact show g d ≤ g d + g (-d) from le_self_add
  have hC : 1 ≤ C := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hpow : (∑' z, g z)^(H.degree-1) ≤ C^H.degree := by
    refine (pow_le_pow_left' (hM.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 M))) _).trans ?_
    calc
      _ ≤ C^(H.degree-1) * C := le_mul_of_one_le_right bot_le hC
      _ = _ := (pow_succ C (H.degree-1)).symm.trans (congrArg (C ^ ·) (degree_eq_sub_add_one h).symm)
  have hradius :
      H.mass fast select (t * max 1 M) = C^H.degree * H.mass fast select t :=
    H.mass_mul_radius fast select ht (le_trans zero_le_one (le_max_left 1 M))
  have hw := H.pinnedOutgoingReserve_le (degree_eq_sub_add_one h) root pin emit hκ hs hc
  change (∑' x : h.Outgoing, _) ≤ E * q * (∑' z, g z)^(H.degree-1) at hw
  have hlen := H.lengthWeight_mul_mass_le_of_sizeReserve fast hs hMax
    (show 0 ≤ a by dsimp only [a]; positivity) hη (t := t)
  let m₀ := H.mass fast fast t
  let m₁ := H.mass fast select t
  let W := ∏ i, extra (h.2.1 i)
  change E * m₀ ≤ W * m₁ at hlen
  let row (x : h.Outgoing) :=
    ENNReal.ofReal (jetPositionWeight κ s (h.pinnedWord root pin x) *
      Real.exp (c * Real.sqrt (s * H.outgoingLength (h.pinnedWord root pin x)))) *
        ∏ i, ‖emit (H.outgoingDisplacement (h.pinnedWord root pin x) i)‖ₑ
  calc
    _ = (A * m₀ / F) * ∑' x, row x := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro x
      unfold row assignedMass
      rw [ENNReal.ofReal_mul (show 0 ≤ jetPositionWeight κ s (h.pinnedWord root pin x)
        from Real.exp_nonneg _)]
      simp only [div_eq_mul_inv, A, m₀, H, F]
      ac_rfl
    _ ≤ (A * m₀ / F) * (E * q * (∑' z, g z)^(H.degree-1)) :=
      mul_le_mul' le_rfl hw
    _ = (A * (E * m₀) * (q * (∑' z, g z)^(H.degree-1))) / F := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ (A * (W * m₁) * ((g d + g (-d)) * C^H.degree)) / F :=
      ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' le_rfl hlen) (mul_le_mul' hq hpow)) F
    _ = _ := by
      rw [hradius]
      change (A * (W * m₁) * ((g d + g (-d)) * C^H.degree)) / F =
        (W * (A * (C^H.degree * m₁)) * (g d + g (-d))) / F
      congr 1
      ac_rfl

end UVPlanePositiveFastHistory

/-- The rooted tuple bound for the mass summed over every emitted slot. It is the argument of
`physicalT3_uvPlaneTuple_pinnedHistoryMass_le_of_patchGram`, run on the carrier of pairs
(history, slot), with the degree paid by the doubled radius. -/
theorem physicalT3_uvPlaneTuple_pinnedHistoryMass_allSlots_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hdet : ∀ P tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (selected : Pt → ℂ)
    (extra : TorusFirstTreesPlanarInput → ℝ≥0∞)
    {v : ℝ} (hv : 0 < v) (G δ : ℝ≥0∞)
    (hrow : (8 * ENNReal.ofReal (Real.exp 2)) * ∑' x, ENNReal.ofReal ‖selected x‖ ≤ G)
    (pin : Pt) (leg : Pt → ℝ≥0∞) :
    let A p := extra p * (ENNReal.ofReal (Real.exp ((2 * ((t * 2) * Real.exp 1)) *
      (p.edges.card : ℝ))) * ∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag p)
    (∀ x, (∑' p, if x ∈ p.support then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support else 0) ≤ δ) →
    let H (r : ℕ) (P : Fin (r+1) → TorusFirstTreesPlanarInput) :=
      {h : UVPlaneFastTupleHistory P // 0 < h.degree}
    (∑' r : ℕ, (∑' P : Fin (r+1) → TorusFirstTreesPlanarInput, ∑' h : H r P,
      ∑ i : Fin h.val.degree, ((∏ j, extra (P j)) * (ENNReal.ofReal
        (∏ j, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (P j) []‖) *
        h.val.mass (dressedSourceFastSpatialMatrixElement F z) selected t)) *
        leg (torusFirstStepModeCoordinates (h.val.emitter i).2.1 - pin)) /
          ((r+1).factorial : ℝ≥0∞)) ≤
      (δ / (1-4*(G*δ/ENNReal.ofReal v))) * (2 * ∑' x, leg x) := by
  intro A hsite H
  let K₀ := vacuumPlanarAbsorbedLine selected
  let mass r (P : Fin (r+1) → TorusFirstTreesPlanarInput) (h : H r P) :=
    (∏ i, extra (P i)) * (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (P i) []‖) *
      h.val.mass (dressedSourceFastSpatialMatrixElement F z) selected t)
  have hsymm (a b : HexVertex) : K₀ a b = K₀ b a := by
    simp only [K₀, vacuumPlanarAbsorbedLine]
    rw [add_comm]
  let mass₂ r (P : Fin (r+1) → TorusFirstTreesPlanarInput) (h : H r P) :=
    (∏ i, extra (P i)) * (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (P i) []‖) *
      h.val.mass (dressedSourceFastSpatialMatrixElement F z) selected (t*2))
  have hmass₂ r P : (∑' h : H r P, mass₂ r P h) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A K₀ P := by
    have htup := physicalT3_uvPlaneTuple_historyMass_le_of_patchGram Q F z K hK u W B hGram
      L M hm hdet P (t := t*2) (mul_nonneg ht (by norm_num)) selected
    dsimp only at htup
    have hf : ((r+1).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hf' : ((r+1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have htup := mul_le_mul' htup (le_refl ((r+1).factorial : ℝ≥0∞))
    simp only [ENNReal.div_mul_cancel hf hf'] at htup
    simp only [mass₂, ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl ((mul_le_mul' le_rfl ?_).trans htup)).trans_eq ?_
    · rw [← UVPlaneFastTupleHistory.tsum_mass]
      exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    · unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      dsimp only [A]
      rw [Finset.prod_mul_distrib (f := fun i => extra (P i))]
      dsimp only [K₀]
      ac_rfl
  have hmass r P : (∑' j : (Σ h : H r P, Fin h.val.degree), mass r P j.1) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A K₀ P := by
    have hB : (∑' j : (Σ h : H r P, Fin h.val.degree), mass r P j.1) =
        ∑' h : H r P, (h.val.degree : ℝ≥0∞) * mass r P h := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro h
      rw [tsum_fintype]
      simp
    have hD : ∀ h : H r P, (h.val.degree : ℝ≥0∞) * mass r P h ≤ mass₂ r P h := by
      intro h
      have h1 := h.val.degree_mul_mass_le (dressedSourceFastSpatialMatrixElement F z) selected ht
      calc (h.val.degree : ℝ≥0∞) * mass r P h
          = (∏ i, extra (P i)) * (ENNReal.ofReal
              (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (P i) []‖) *
              ((h.val.degree : ℝ≥0∞) * h.val.mass (dressedSourceFastSpatialMatrixElement F z)
                selected t)) := by
            simp only [mass]
            ac_rfl
        _ ≤ mass₂ r P h := mul_le_mul' le_rfl (mul_le_mul' le_rfl h1)
    rw [hB]
    exact (ENNReal.tsum_le_tsum hD).trans (hmass₂ r P)
  have h := uvRootedTupleHistory_mass_le_of_supportTrees TorusFirstTreesPlanarInput.support
    A K₀ hsymm (fun r P => Σ h : H r P, Fin h.val.degree)
    (fun r P j => mass r P j.1) (fun r P j => (j.1.val.emitter j.2).1)
    (fun r P j => (j.1.val.emitter j.2).2)
    (fun r P j => j.1.val.emitter_mem j.2) hmass
    (fun x : HexVertex => leg (torusFirstStepModeCoordinates x.1 - pin)) hv G δ
    (fun x => (vacuumPlanarAbsorbedLine_row_sum selected x).le.trans hrow) (by
      intro x
      convert hsite x using 1
      apply tsum_congr
      intro p
      by_cases hp : x ∈ p.support
      · simp only [ite_eq_left hp]
      · simp only [ite_eq_right hp])
  rw [uvUnaryPlane_outgoingProfile_tsum pin leg] at h
  refine le_trans (le_of_eq ?_) h
  apply tsum_congr
  intro r
  congr 1
  apply tsum_congr
  intro P
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro h
  rw [tsum_fintype]

/-- The sum over every primitive tuple, compatible bare history, emitted slot and ordered outgoing
assignment has a common length reserve at a fixed raw pin: the all-slots form of
`physicalT3_uvPlaneAssignedTuple_weightedMass_le_of_patchGram`, with the primitive activity budget
taken at the doubled radius. -/
theorem physicalT3_uvPlaneAssignedTuple_allSlotsMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (matching : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hdet : ∀ p tag, vacuumPlanarSplitCoefficient Q K.weights tag p ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L matching tag p).2.2 K.weights).det ≠ 0)
    (pin : Pt) (emit : Pt → ℂ) {t κ s sMax c η M v : ℝ}
    (ht : 0 ≤ t) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hMax : s ≤ sMax)
    (hc : 0 ≤ c) (hη : 0 < η) (hv : 0 < v)
    (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤) (hsmall : 4*(G*δ/ENNReal.ofReal v) < 1) :
    let fast := dressedSourceFastSpatialMatrixElement F z
    let a := κ * Real.sqrt 2 + c
    let g x := ENNReal.ofReal (firstIntegrationSpatialWeight (a * Real.sqrt s) x * ‖emit x‖)
    let select x := (firstIntegrationSpatialWeight (a * Real.sqrt s) x : ℂ) * fast x
    let extra (p : TorusFirstTreesPlanarInput) :=
      ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * (p.edges.card : ℝ)))
    let activity (p : TorusFirstTreesPlanarInput) := extra p *
      (ENNReal.ofReal (Real.exp ((2 * (((t * max 1 M) * 2) * Real.exp 1)) *
        (p.edges.card : ℝ))) *
        ∑ tag, vacuumPlanarSplitActivity Q K.weights L matching B u m 0 tag p)
    (∑' x, g x) ≤ ENNReal.ofReal M →
    (8 * ENNReal.ofReal (Real.exp 2)) * ∑' x, ENNReal.ofReal ‖select x‖ ≤ G →
    (∀ x, (∑' p, if x ∈ p.support then activity p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support else 0) ≤ δ) →
    let cap := (δ / (1-4*(G*δ/ENNReal.ofReal v))) * (4 * ∑' x, g x)
    (∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) *
          h.assignedMass D β ξ K.weights fast emit t κ s pin root x) ≤ cap ∧ cap ≠ ⊤ := by
  intro fast a g select extra activity hem hline hsite cap
  let leg (x : Pt) := g x + g (-x)
  have hlg : (∑' x, leg x) = 2 * ∑' x, g x := by
    have hg : (∑' x : Pt, g (-x)) = ∑' x, g x := (Equiv.neg Pt).tsum_eq g
    unfold leg
    rw [ENNReal.tsum_add, hg, two_mul]
  have hmain := physicalT3_uvPlaneTuple_pinnedHistoryMass_allSlots_le_of_patchGram Q F z K hK u W B
    hGram L matching hm hdet (mul_nonneg ht (le_trans zero_le_one (le_max_left 1 M))) select extra
    hv G δ hline pin leg hsite
  let major (h : UVPlanePositiveFastHistory) :=
    ∑ root : Fin h.2.2.val.degree, ((∏ i, extra (h.2.1 i)) *
      (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (h.2.1 i) []‖) *
        h.2.2.val.mass fast select (t * max 1 M)) *
      leg (h.2.2.val.emitterSite root - pin)) / ((h.1+1).factorial : ℝ≥0∞)
  have hmajor : (∑' h, major h) ≤ cap := by
    dsimp only [major, cap]
    rw [ENNReal.tsum_sigma']
    simp only [ENNReal.tsum_sigma', div_eq_mul_inv, ENNReal.tsum_mul_right, ← Finset.sum_mul] at hmain ⊢
    rw [hlg] at hmain
    refine hmain.trans_eq ?_
    rw [← mul_assoc (2 : ℝ≥0∞) 2, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
  have hSum : (∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) *
          h.assignedMass D β ξ K.weights fast emit t κ s pin root x) ≤ ∑' h, major h := by
    refine ENNReal.tsum_le_tsum fun h => Finset.sum_le_sum fun root _ => ?_
    exact UVPlanePositiveFastHistory.assignedMass_sum_le D β ξ K.weights fast emit pin h root
      ht hκ hs hMax hc hη hem
  have hcap : cap ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top hδ (ne_of_gt (tsub_pos_iff_lt.mpr hsmall)))
      (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hem))
  exact ⟨hSum.trans hmajor, hcap⟩

end TiltedIsing.Impl.RG.Packet3
