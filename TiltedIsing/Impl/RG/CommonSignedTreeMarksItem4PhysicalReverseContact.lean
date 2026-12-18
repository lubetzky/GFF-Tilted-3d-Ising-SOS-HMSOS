-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCorrectionPencil
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCorrectionLine
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTransfer
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DifferentialSeries
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Centre
import Mathlib.Analysis.Asymptotics.Prod
import Mathlib.Tactic

/-! # Banach contact from the production correction pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter Asymptotics
open scoped Topology

private theorem item4Physical_unitCorrectionLine_mem {p : Fin 2 → ℝ × ℝ}
    {Q : JetKernelTreeNormParameters} {J : ℕ} {r : ℝ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) :
    Item4EndpointCoordinates.physicalCovarianceLine p Q J (fun _ => 1) z ∈
      ball (0 : Item4EndpointCoordinates p Q J) r := by
  rw [mem_ball_zero_iff] at hz ⊢
  let v : Item4EndpointCoordinates p Q J := (0, (fun _ => (1 : ℂ), 0))
  have hconst : ‖(fun _ : Fin (J + 1) => (1 : ℂ))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => (norm_one (α := ℂ)).le)
  have hv : ‖v‖ ≤ 1 := by
    simpa only [v, Prod.norm_def, norm_zero, max_le_iff, zero_le_one, true_and, and_true] using hconst
  simp only [Item4EndpointCoordinates.physicalCovarianceLine, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofReal_one]
  change ‖z • v‖ < r
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt hz

/-- Derive first-order contact in both outgoing norms. Each auxiliary
pencil is centred at the moved production point and has covariance
variation equal to the normalized quadratic error. -/
theorem KernelChart.item4Physical_contact_of_boundedReverseEndpointPencils
    (D : KernelChart) {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (x : ℂ → Item4Coordinates J)
    (B R BT RT : ℂ → JetKernelTreeFullSpace D.p Qout)
    {rWide r M C : ℝ} (hr : 0 < r) (hrR : r ≤ rWide) (hM : 0 ≤ M)
    (hZeroB : B 0 = BT 0) (hZeroR : R 0 = RT 0)
    (hPencils : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
      let u := h + (x t).history
      let U := V.add (K.smul (x t).1.1)
      ∃ (c : ℂ) (ε : ℝ) (zRef : ℂ) (V₀ : JetKernel D.p)
        (x₀ : Item4EndpointCoordinates D.p Qin J),
        c ≠ 0 ∧ c ∈ ball 0 r ∧ ‖c‖ ≤ C * ‖t‖^2 ∧
        (∀ k ≤ J, 1 + (u k).2 ≠ 0) ∧
        x₀.2 = 0 ∧ x₀ ∈ ball 0 r ∧ V₀.add (x₀.endpoint.smul (ε : ℂ)) = U ∧
        let e k := rescalePairing
          ((D.physicalItem4Pair u k).perturb
            ((D.physicalItem4Pair h k).perturb (dg k) ((x t).1.covariance k)) (-1)) (-c⁻¹)
        let P : Item4Pencil D := ⟨V₀, u, e, fun _ => 1, ε, zRef⟩
        ∃ L : Item4Lift D Qin Qout J,
          P.NormalReserve L rWide r ∧
          (∀ w ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) r,
            ‖L.action w‖ ≤ M ∧ ‖L.remainder w‖ ≤ M) ∧
          (B t).val = D.step (j := J) (fun i => u i.val) (D.prescribed U u J) ∧
          (R t).val = D.rem (J + 1) (B t).val ∧
          (BT t).val = D.item4Action V K h dg J (x t) ∧
          (RT t).val = D.rem (J + 1) (BT t).val) :
    (fun t => B t - BT t) =o[𝓝 (0 : ℂ)] id ∧
    (fun t => R t - RT t) =o[𝓝 (0 : ℂ)] id
    := by
  let X := JetKernelTreeFullSpace D.p Qout
  let E := Item4EndpointCoordinates D.p Qin J
  let v := Item4EndpointCoordinates.physicalCovarianceLine D.p Qin J (fun _ => 1)
  let f (t : ℂ) : X × X := (B t, R t)
  let g (t : ℂ) : X × X := (BT t, RT t)
  let M' := max M ‖f 0‖
  have hM' : 0 ≤ M' := hM.trans (le_max_left _ _)
  have hContact : (fun t => g t - f t) =o[𝓝 (0 : ℂ)] id := by
    apply item4Physical_contact_of_boundedCorrections g f hr hM' (C := max C 0)
    filter_upwards [hPencils] with t ht
    by_cases ht₀ : t = 0
    · subst t
      exact ⟨0, fun _ => f 0, mem_ball_self hr, by simp, differentiableOn_const _,
        fun _ _ => le_max_right _ _, rfl, Prod.ext hZeroB hZeroR⟩
    · obtain ⟨c, ε, zRef, V₀, x₀, hc, hcBall, hcSize, hu, hxZero, hxBall, hEnd, L, hN, hBound, hB, hR, hBT, hRT⟩ := ht ht₀
      let u := h + (x t).history
      let U := V.add (K.smul (x t).1.1)
      let e k := rescalePairing
        ((D.physicalItem4Pair u k).perturb
          ((D.physicalItem4Pair h k).perturb (dg k) ((x t).1.covariance k)) (-1)) (-c⁻¹)
      let P : Item4Pencil D := ⟨V₀, u, e, fun _ => 1, ε, zRef⟩
      have hMem (z : ℂ) (hz : z ∈ ball 0 r) : x₀ + v z ∈ ball (0 : E) r := by
        have h₁ := mem_ball_zero_iff.mp hxBall
        have h₂ := mem_ball_zero_iff.mp (item4Physical_unitCorrectionLine_mem
          (p := D.p) (Q := Qin) (J := J) hz)
        rw [mem_ball_zero_iff, Prod.norm_def] at ⊢
        rw [Prod.norm_def] at h₁ h₂
        change max ‖x₀.1 + (v z).1‖ ‖x₀.2 + (v z).2‖ < r
        have hzero : (v z).1 = 0 := by
          change z • (0 : JetKernelFiniteInputSpace D.p Qin) = 0
          exact smul_zero _
        rw [hzero, add_zero, hxZero, zero_add]
        exact max_lt (lt_of_le_of_lt (le_max_left _ _) h₁) (lt_of_le_of_lt (le_max_right _ _) h₂)
      let p (z : ℂ) : X × X := (L.action (x₀ + v z), L.remainder (x₀ + v z))
      refine ⟨c, p, hcBall, hcSize.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        ?_, ?_, ?_, ?_⟩
      · intro z hz
        have hv := hMem z hz
        obtain ⟨hA, hR'⟩ := hN.hasFDerivAt_ordinary hrR hv
        have hPath : HasFDerivAt (fun t => x₀ + v t) v z := v.hasFDerivAt.const_add x₀
        exact ((hA.comp z hPath).differentiableAt.prodMk
          (hR'.comp z hPath).differentiableAt).differentiableWithinAt
      · intro z hz
        have hb := hBound (x₀ + v z) (hMem z hz)
        exact (max_le hb.1 hb.2).trans (le_max_left _ _)
      · have hL' := hN.2.2.choose_spec.2 (x₀ + v 0) (hMem 0 (mem_ball_self hr))
        have hA := P.action_physicalCovarianceLine_at_endpoint x₀ 0 hxZero (fun _ _ => by norm_num)
        have he₀ := D.item4Action_zero U (JetKernel.zero D.p) u e J hu
        have hy : (((0, fun _ => (0 : ℂ)), 0) : Item4Coordinates J) = 0 := rfl
        have hval : (L.action (x₀ + v 0)).val = (B t).val := by
          rw [hL'.1, hA, hy, hEnd, he₀, hB]
        exact Prod.ext (Subtype.ext hval) (Subtype.ext (by rw [hL'.2.1, ← hL'.1, hval, hR]))
      · have hL' := hN.2.2.choose_spec.2 (x₀ + v c) (hMem c hcBall)
        have hA := P.action_physicalCovarianceLine_at_endpoint x₀ c hxZero (fun _ _ => by norm_num)
        have hRev := (D.item4Action_eq_at_reverseCorrection V K h dg J (x t) c hc hu).2
        have hSame : D.item4Action U (JetKernel.zero D.p) u e J ((0, fun _ => c), 0) =
            D.item4Action U K u e J ((0, fun _ => c), 0) := by
          have hV : U.add ((JetKernel.zero D.p).smul 0) = U.add (K.smul 0) := by
            apply JetKernel.ext_value
            funext n a x
            change U.value n a x + 0 * (JetKernel.zero D.p).value n a x =
              U.value n a x + 0 * K.value n a x
            simp only [zero_mul]
          let y : Item4Coordinates J := ((0, fun _ => c), 0)
          exact congrArg (fun W => D.item4PairedAction W
            (u + Item4Coordinates.history y)
            (D.item4Pair u (u + Item4Coordinates.history y) e y.1.covariance) J) hV
        have hval : (L.action (x₀ + v c)).val = (BT t).val := by
          rw [hL'.1, hA, hEnd, hSame, hRev, hBT]
        exact Prod.ext (Subtype.ext hval) (Subtype.ext (by rw [hL'.2.1, ← hL'.1, hval, hRT]))
  have hh : (fun t => (BT t - B t, RT t - R t)) =o[𝓝 (0 : ℂ)] id := by
    simpa only [f, g, Prod.sub_def] using hContact
  exact ⟨by simpa only [neg_sub] using hh.prod_left_fst.neg_left,
    by simpa only [neg_sub] using hh.prod_left_snd.neg_left⟩

/-- The correction at a physical centre already represented by the
pencil's endpoint uses the zero kernel displacement. -/
theorem KernelChart.item4Physical_contact_of_boundedReversePencils
    (D : KernelChart) {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (x : ℂ → Item4Coordinates J)
    (B R BT RT : ℂ → JetKernelTreeFullSpace D.p Qout)
    {rWide r M C : ℝ} (hr : 0 < r) (hrR : r ≤ rWide) (hM : 0 ≤ M)
    (hZeroB : B 0 = BT 0) (hZeroR : R 0 = RT 0)
    (hPencils : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
      let u := h + (x t).history
      let U := V.add (K.smul (x t).1.1)
      ∃ (c : ℂ) (ε : ℝ) (zRef : ℂ),
        c ≠ 0 ∧ c ∈ ball 0 r ∧ ‖c‖ ≤ C * ‖t‖^2 ∧
        (∀ k ≤ J, 1 + (u k).2 ≠ 0) ∧
        let e k := rescalePairing
          ((D.physicalItem4Pair u k).perturb
            ((D.physicalItem4Pair h k).perturb (dg k) ((x t).1.covariance k)) (-1)) (-c⁻¹)
        let P : Item4Pencil D := ⟨U, u, e, fun _ => 1, ε, zRef⟩
        ∃ L : Item4Lift D Qin Qout J,
          P.NormalReserve L rWide r ∧
          (∀ w ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) r,
            ‖L.action w‖ ≤ M ∧ ‖L.remainder w‖ ≤ M) ∧
          (B t).val = D.step (j := J) (fun i => u i.val) (D.prescribed U u J) ∧
          (R t).val = D.rem (J + 1) (B t).val ∧
          (BT t).val = D.item4Action V K h dg J (x t) ∧
          (RT t).val = D.rem (J + 1) (BT t).val) :
    (fun t => B t - BT t) =o[𝓝 (0 : ℂ)] id ∧
    (fun t => R t - RT t) =o[𝓝 (0 : ℂ)] id
 := by
  apply D.item4Physical_contact_of_boundedReverseEndpointPencils V K h dg x B R BT RT hr hrR hM
    hZeroB hZeroR (Qin := Qin)
  filter_upwards [hPencils] with t ht
  intro ht₀
  obtain ⟨c, ε, zRef, hc, hcBall, hcSize, hu, L, hN, hBound, hB, hR, hBT, hRT⟩ := ht ht₀
  let U := V.add (K.smul (x t).1.1)
  have hU : U.add ((0 : Item4EndpointCoordinates D.p Qin J).endpoint.smul (ε : ℂ)) = U := by
    apply JetKernel.ext_value
    funext n α u
    change U.value n α u + (ε : ℂ) *
      (wickJoinedReweight (JetKernel.zero D.p) (-Qin.κ) Qin.s).value n α u = U.value n α u
    simp only [wickJoinedReweight, JetKernel.zero, mul_zero, add_zero]
  exact ⟨c, ε, zRef, U, 0, hc, hcBall, hcSize, hu, rfl, mem_ball_self hr, hU,
    L, hN, hBound, hB, hR, hBT, hRT⟩

end TiltedIsing.Impl.RG.Packet3
