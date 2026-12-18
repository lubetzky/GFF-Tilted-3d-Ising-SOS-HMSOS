-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz

/-! # Transfer of the signed differential at a physical base point -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter Asymptotics
open scoped Topology

/-- A quadratic correction in the pencil coordinate yields first-order
contact in the outgoing Banach norm. The interpolating pencil can depend on
the displacement while its radius and norm bound are fixed. -/
theorem item4Physical_contact_of_boundedCorrections
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f tangent : ℂ → F) {r B C : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hCorrection : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ (c : ℂ) (p : ℂ → F),
      c ∈ ball (0 : ℂ) r ∧ ‖c‖ ≤ C * ‖t‖^2 ∧
      DifferentiableOn ℂ p (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, ‖p z‖ ≤ B) ∧
      p 0 = tangent t ∧ p c = f t) :
    (fun t => f t - tangent t) =o[𝓝 (0 : ℂ)] id := by
  have hPow : (fun t : ℂ => ‖t‖ ^ (2 : ℕ)) =o[𝓝 (0 : ℂ)] id := by
    apply isLittleO_norm_right.mp
    simpa only [Function.comp_def, id_eq] using
      (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto
        (tendsto_norm_zero (E := ℂ))
  refine IsBigO.trans_isLittleO (g := fun t : ℂ => ‖t‖ ^ (2 : ℕ)) ?_ hPow
  apply IsBigO.of_bound ((2 * B / r) * C)
  filter_upwards [hCorrection] with t ht
  obtain ⟨c, p, hc, hSize, hp, hBound, h₀, h₁⟩ := ht
  have hMaps : Set.MapsTo p (ball 0 r) (closedBall (p 0) (2 * B)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    linarith only [norm_sub_le (p z) (p 0), hBound z hz, hBound 0 (mem_ball_self hr)]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hp hMaps hc
  rw [dist_eq_norm, h₁, h₀, dist_zero_right] at h
  calc
    _ ≤ (2 * B / r) * ‖c‖ := h
    _ ≤ (2 * B / r) * (C * ‖t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hSize (by positivity)
    _ = _ := by rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖t‖ ^ (2 : ℕ)), mul_assoc]

private theorem physical_directionalDerivative_eq_of_tangentContact
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f g : ℂ → Y} {df dg : Y}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (h₀ : f 0 = g 0) (h : (fun t => f t - g t) =o[𝓝 0] id) :
    df = dg := by
  have he : HasDerivAt (fun t => f t - g t) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hh : (fun t : ℂ => f t - g t) =o[𝓝 (0 : ℂ)] (fun t : ℂ => t) := h
    simpa only [zero_add, h₀, sub_self, smul_zero, sub_zero] using hh
  exact sub_eq_zero.mp ((hf.fun_sub hg).unique he)

private theorem physical_affineCurve_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x v : E) :
    HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
  simpa only [id_eq, one_smul] using
    (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x)

/-- Transfer at a base point where the physical action and remainder
have first-order contact with the item-4 pencil in the outgoing norm.
Every signed occurrence and its birth-shell restriction is retained. -/
theorem Item4Pencil.hasSum_physical_of_tangentContact
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Item4Pencil D) (L : Item4Lift D Qin Qout J)
    {rWide r δ κ b C : ℝ} (hN : P.NormalReserve L rWide r)
    (hP : P.HasDifferential L r) (hMarks : P.BirthDifferential L r δ κ b C)
    {y vP : Item4EndpointCoordinates D.p Qin J} (hy : y ∈ ball 0 r)
    {B R : E → JetKernelTreeFullSpace D.p Qout}
    {dB dR : E →L[ℂ] JetKernelTreeFullSpace D.p Qout} {x v : E}
    (hB : HasFDerivAt B dB x) (hR : HasFDerivAt R dR x)
    (hB₀ : B x = L.action y) (hR₀ : R x = L.remainder y)
    (hBtan : (fun t : ℂ => B (x + t • v) - L.action (y + t • vP)) =o[𝓝 0] id)
    (hRtan : (fun t : ℂ => R (x + t • v) - L.remainder (y + t • vP)) =o[𝓝 0] id) :
    HasSum (fun a => L.marked a y vP) (dB v) ∧
    HasSum (fun a => L.trimMarked a y vP) (dR v) ∧
    (∀ a, (L.marked a y vP).val = P.mark y vP a ∧
      (L.trimMarked a y vP).val = D.rem (J + 1) (P.mark y vP a)) ∧
    ∀ k : Fin (J + 1), P.RestrictedMass y vP δ κ b C k
    := by
  have hB' : HasDerivAt (fun t : ℂ => B (x + t • v)) (dB v) 0 := by
    exact hB.comp_hasDerivAt_of_eq 0 (physical_affineCurve_hasDerivAt x v) (by simp)
  have hR' : HasDerivAt (fun t : ℂ => R (x + t • v)) (dR v) 0 := by
    exact hR.comp_hasDerivAt_of_eq 0 (physical_affineCurve_hasDerivAt x v) (by simp)
  obtain ⟨hdB,hdR,_⟩ := hP y hy
  have hpB : HasDerivAt (fun t : ℂ => L.action (y + t • vP)) (fderiv ℂ L.action y vP) 0 :=
    hdB.comp_hasDerivAt_of_eq 0 (physical_affineCurve_hasDerivAt y vP) (by simp)
  have hpR : HasDerivAt (fun t : ℂ => L.remainder (y + t • vP)) (fderiv ℂ L.remainder y vP) 0 :=
    hdR.comp_hasDerivAt_of_eq 0 (physical_affineCurve_hasDerivAt y vP) (by simp)
  have heB := physical_directionalDerivative_eq_of_tangentContact hB' hpB
    (by simpa only [zero_smul,add_zero] using hB₀) hBtan
  have heR := physical_directionalDerivative_eq_of_tangentContact hR' hpR
    (by simpa only [zero_smul,add_zero] using hR₀) hRtan
  obtain ⟨hsB,hsR,hm⟩ := hMarks y hy vP
  obtain ⟨_, _, _, _, hEnvelope⟩ := hN
  exact ⟨heB ▸ hsB,heR ▸ hsR,fun a => (((hEnvelope y hy).2.2.2 a).1 vP),hm⟩

end TiltedIsing.Impl.RG.Packet3
