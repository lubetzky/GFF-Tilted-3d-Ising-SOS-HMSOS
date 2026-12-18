-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleOutgoingReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLongMass
import Mathlib.Tactic

/-! # The spatially assigned absolute plane child mass at an outgoing pin -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

namespace UVPlanePositiveFastHistory

/-- Ordered free outgoing positions after fixing the marked emitted slot. -/
abbrev Outgoing (h : UVPlanePositiveFastHistory) :=
  Fin (h.2.2.val.degree - 1) → Pt

/-- A positive emitted degree is one more than its free outgoing arity. -/
theorem degree_eq_sub_add_one (h : UVPlanePositiveFastHistory) :
    h.2.2.val.degree = (h.2.2.val.degree - 1) + 1 := by
  have := h.2.2.property
  omega

/-- Restore the pinned slot, keeping the original order of the assignments. -/
@[expose] noncomputable def pinnedWord (h : UVPlanePositiveFastHistory)
    (root : Fin h.2.2.val.degree) (pin : Pt)
    (x : h.Outgoing) (i : Fin h.2.2.val.degree) : Pt :=
  Fin.cons (α := fun _ => Pt) pin x ((h.2.2.val.outgoingPinEquiv (degree_eq_sub_add_one h) root).symm i)

@[simp] theorem pinnedWord_root (h : UVPlanePositiveFastHistory)
    (root : Fin h.2.2.val.degree) (pin : Pt) (x : h.Outgoing) :
    h.pinnedWord root pin x root = pin := by
  let e := h.2.2.val.outgoingPinEquiv (degree_eq_sub_add_one h) root
  have he : e.symm root = 0 :=
    e.symm_apply_eq.mpr (UVPlaneFastTupleHistory.outgoingPinEquiv_zero h.2.2.val (degree_eq_sub_add_one h) root).symm
  change Fin.cons (α := fun _ => Pt) pin x (e.symm root) = pin
  rw [he]
  rfl

/-- Ordered, spatially assigned, absolute mass of a single bare-fast
plane child in the empty source word. -/
@[expose] noncomputable def assignedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) (fast emit : Pt → ℂ) (t κ s : ℝ)
    (pin : Pt) (h : UVPlanePositiveFastHistory) (root : Fin h.2.2.val.degree) (x : h.Outgoing) : ℝ≥0∞ :=
  let z := h.pinnedWord root pin x
  ((ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (h.2.1 i) []‖) *
    h.2.2.val.mass fast fast t) / ((h.1+1).factorial : ℝ≥0∞)) *
    (ENNReal.ofReal (jetPositionWeight κ s z) *
      ∏ i, ‖emit (h.2.2.val.outgoingDisplacement z i)‖ₑ)

private theorem sum_assignedMass_le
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

/-- The sum over every primitive tuple, compatible bare history and original
ordered outgoing assignment has a common length reserve at a fixed raw
pin. The weighted selected fast lines and emitted lines each use their
own lattice mass. The primitive activity budget is taken before any
window is chosen. -/
theorem physicalT3_uvPlaneAssignedTuple_weightedMass_le_of_patchGram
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
    (root : ∀ h : UVPlanePositiveFastHistory, Fin h.2.2.val.degree)
    (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤) (hsmall : 4*(G*δ/ENNReal.ofReal v) < 1) :
    let fast := dressedSourceFastSpatialMatrixElement F z
    let a := κ * Real.sqrt 2 + c
    let g x := ENNReal.ofReal (firstIntegrationSpatialWeight (a * Real.sqrt s) x * ‖emit x‖)
    let select x := (firstIntegrationSpatialWeight (a * Real.sqrt s) x : ℂ) * fast x
    let extra (p : TorusFirstTreesPlanarInput) :=
      ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * (p.edges.card : ℝ)))
    let activity (p : TorusFirstTreesPlanarInput) := extra p *
      (ENNReal.ofReal (Real.exp ((2 * ((t * max 1 M) * Real.exp 1)) * (p.edges.card : ℝ))) *
        ∑ tag, vacuumPlanarSplitActivity Q K.weights L matching B u m 0 tag p)
    (∑' x, g x) ≤ ENNReal.ofReal M →
    (8 * ENNReal.ofReal (Real.exp 2)) * ∑' x, ENNReal.ofReal ‖select x‖ ≤ G →
    (∀ x, (∑' p, if x ∈ p.support then activity p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support else 0) ≤ δ) →
    let mass (j : Σ h : UVPlanePositiveFastHistory, h.Outgoing) :=
      j.1.assignedMass D β ξ K.weights fast emit t κ s pin (root j.1) j.2
    let length (j : Σ h : UVPlanePositiveFastHistory, h.Outgoing) :=
      j.1.2.2.val.outgoingLength (j.1.pinnedWord (root j.1) pin j.2)
    let cap := (δ / (1-4*(G*δ/ENNReal.ofReal v))) * (4 * ∑' x, g x)
    (∑' j, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * length j))) * mass j) ≤ cap ∧
      (∀ R : ℝ, (∑' j : {j // R ≤ length j}, mass j.val) ≤
        ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R))) * cap) ∧
      (∑' j, mass j) ≠ ⊤ := by
  intro fast a g select extra activity hem hline hsite mass length cap
  let leg (x : Pt) := g x + g (-x)
  have hlg : (∑' x, leg x) = 2 * ∑' x, g x := by
    have hg : (∑' x : Pt, g (-x)) = ∑' x, g x := (Equiv.neg Pt).tsum_eq g
    unfold leg
    rw [ENNReal.tsum_add, hg, two_mul]
  have hmain := physicalT3_uvPlaneTuple_pinnedHistoryMass_le_of_patchGram Q F z K hK u W B hGram
    L matching hm hdet (mul_nonneg ht (le_trans zero_le_one (le_max_left 1 M))) select extra hv G δ
    hline pin leg hsite (fun r P h => root ⟨r,P,h⟩)
  let major (h : UVPlanePositiveFastHistory) :=
    ((∏ i, extra (h.2.1 i)) *
      (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (h.2.1 i) []‖) *
        h.2.2.val.mass fast select (t * max 1 M)) *
      leg (h.2.2.val.emitterSite (root h) - pin)) / ((h.1+1).factorial : ℝ≥0∞)
  have hmajor : (∑' h, major h) ≤ cap := by
    dsimp only [major, cap, UVPlaneFastTupleHistory.emitterSite]
    rw [ENNReal.tsum_sigma']
    simpa only [ENNReal.tsum_sigma', div_eq_mul_inv, ENNReal.tsum_mul_right,
      hlg, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using hmain
  have hSum : (∑' j, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * length j))) * mass j) ≤ cap := by
    rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum (g := major) fun h => ?_).trans hmajor
    exact UVPlanePositiveFastHistory.sum_assignedMass_le D β ξ K.weights fast emit pin h (root h)
      ht hκ hs hMax hc hη hem
  refine ⟨hSum, fun R => uvRootedTupleHistory_longMass_le_of_weightedMass mass length hs hc cap hSum, ?_⟩
  have hcap : cap ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top hδ (ne_of_gt (tsub_pos_iff_lt.mpr hsmall)))
      (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hem))
  refine ne_top_of_le_ne_top hcap ((ENNReal.tsum_le_tsum fun j => ?_).trans hSum)
  have hw : 1 ≤ ENNReal.ofReal (Real.exp (c * Real.sqrt (s * length j))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _)))
  exact (one_mul (mass j)).symm.le.trans (mul_le_mul' hw le_rfl)

end TiltedIsing.Impl.RG.Packet3
