-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CommonReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalPullback
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReverseContact
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReverseContact
import Mathlib.Tactic

/-! # Reverse contact with the prescribed pencil retained -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter Asymptotics
open scoped Topology

/-- Use the signed tangent and the ordinary correction lifts on separate
input reserves, with a common outgoing Banach norm. The independently
encoded endpoint is fixed along both history lines. The returned contact
retains the actual pencil and direction so the shell costs can be read
using the incoming ratio at that shell. -/
theorem KernelChart.item4Physical_nativeContact_of_prefixCorrections
    (D : KernelChart) {Qin Qcorr Qout : JetKernelTreeNormParameters} {J : ℕ}
    (B R : Item4PhysicalHistory J → JetKernelTreeFullSpace D.p Qout)
    (x v : Item4PhysicalHistory J) (V : JetKernel D.p)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ)
    {ε radius δ κ b C M K rWide r : ℝ} (hε : 0 < ε) (hη : ∀ k ≤ J, 0 < η k)
    (hRadius : radius ≤ 1) (hx : x ∈ ball 0 radius) (hM : 0 ≤ M)
    (y : Item4EndpointCoordinates D.p Qin J) (hy : y.2 = 0)
    (hyV : y.endpoint.smul (ε : ℂ) = V) (hyB : y ∈ ball 0 r)
    (hValue : ∀ w ∈ ball (0 : Item4PhysicalHistory J) radius,
      let u := item4PhysicalHistory w
      (B w).val = D.step (j := J) (fun i => u i.val) (D.prescribed V u J) ∧
      (R w).val = D.rem (J + 1) (B w).val)
    (p : Item4Pencil D) (hp : p = ⟨JetKernel.zero D.p, item4PhysicalHistory x, dg, η, ε, 0⟩)
    (L : Item4Lift D Qin Qout J)
    (hN : p.NormalReserve L rWide r)
    (hD : p.HasDifferential L r)
    (hBirth : p.BirthDifferential L r δ κ b C)
    (hCorrections : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
      let u := item4PhysicalHistory (x + t • v)
      ∃ (c : ℂ) (e₀ : ℝ) (w : Item4EndpointCoordinates D.p Qcorr J),
        c ≠ 0 ∧ c ∈ ball 0 item4InnerRadius ∧ ‖c‖ ≤ K * ‖t‖^2 ∧
        w.2 = 0 ∧ w ∈ ball 0 item4InnerRadius ∧ w.endpoint.smul (e₀ : ℂ) = V ∧
        let e k := rescalePairing
          ((D.physicalItem4Pair u k).perturb
            ((D.physicalItem4Pair (item4PhysicalHistory x) k).perturb (dg k)
              (if k ≤ J then t else 0)) (-1)) (-c⁻¹)
        let P : Item4Pencil D := ⟨JetKernel.zero D.p, u, e, fun _ => 1, e₀, 0⟩
        ∃ L' : Item4Lift D Qcorr Qout J,
          P.NormalReserve L' item4OuterRadius item4InnerRadius ∧
          ∀ w' ∈ ball 0 item4InnerRadius, ‖L'.action w'‖ ≤ M ∧ ‖L'.remainder w'‖ ≤ M) :
    ∃ T : Item4PhysicalContact D Qin Qout J B R rWide r δ κ b C x v,
      T.pencil = p ∧ T.lift = L ∧ T.base = y ∧
      T.direction = item4PhysicalPrefixDirection v ε η
    := by
  let h := item4PhysicalHistory x
  let d := item4PhysicalPrefixDirection (p := D.p) (Q := Qin) v ε η
  let a (t : ℂ) := (y + t • d).pencil ε η 0
  have hInner : 0 < item4InnerRadius := by norm_num [item4InnerRadius]
  have hWide : item4InnerRadius ≤ item4OuterRadius := by norm_num [item4InnerRadius, item4OuterRadius]
  have hz {w : Item4PhysicalHistory J} (hw : w ∈ ball 0 radius) (k : ℕ) :
      1 + (item4PhysicalHistory w k).2 ≠ 0 := by
    have hNorm := (norm_snd_le (item4PhysicalHistory w k)).trans (item4PhysicalHistory_norm_le w k)
    have hlt := hNorm.trans_lt ((mem_ball_zero_iff.mp hw).trans_le hRadius)
    intro hzero
    rw [eq_neg_of_add_eq_zero_right hzero, norm_neg, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hV₀ : (JetKernel.zero D.p).add V = V := by
    apply JetKernel.ext_value
    funext n w q
    exact zero_add _
  have hV' (q : ℂ) : V.add ((JetKernel.zero D.p).smul q) = V := by
    apply JetKernel.ext_value
    funext n w u
    change V.value n w u + q * 0 = _
    rw [mul_zero, add_zero]
  have hpV : p.V.add (y.endpoint.smul (p.activity : ℂ)) = V := by
    rw [hp]
    change (JetKernel.zero D.p).add (y.endpoint.smul (ε : ℂ)) = V
    rw [hyV, hV₀]
  have hpH : p.history = h := congrArg Item4Pencil.history hp
  have hpD : p.covarianceDirection = dg := congrArg Item4Pencil.covarianceDirection hp
  have hBase : (B x).val = p.action y := by
    have hCov := p.action_physicalCovarianceLine_at_endpoint y 0 hy (by simpa only [hp] using hη)
    have hBase' := D.item4Action_zero V (JetKernel.zero D.p) h dg J (fun k _ => hz hx k)
    have hZero : (((0, fun _ => 0), 0) : Item4Coordinates J) = 0 := rfl
    have hCov' : p.action y = D.item4Action V (JetKernel.zero D.p) h dg J 0 := by
      simpa only [hpV, map_zero, add_zero, hpH, hpD, hZero] using hCov
    exact (hValue x hx).1.trans (hBase'.symm.trans hCov'.symm)
  have hVal := hN.2.2.choose_spec.2
  have hB₀ : B x = L.action y :=
    Subtype.ext (hBase.trans (hVal y hyB).1.symm)
  have hR₀ : R x = L.remainder y := by
    apply Subtype.ext
    rw [(hValue x hx).2, hBase, (hVal y hyB).2.1]
  have hLine : Continuous (fun t : ℂ => x + t • v) := by fun_prop
  have hTangentLine : Continuous (fun t : ℂ => y + t • d) := by fun_prop
  have hHistoryZero : item4PhysicalHistory (0 : Item4PhysicalHistory J) = 0 := by
    funext k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [item4PhysicalHistory, Item4Coordinates.history]
      split <;> rfl
  have hNear : ∀ᶠ t in 𝓝 (0 : ℂ),
      x + t • v ∈ ball 0 radius ∧ y + t • d ∈ ball 0 r := by
    have hf₀ : x + (0 : ℂ) • v ∈ ball 0 radius := by simpa only [zero_smul, add_zero] using hx
    have hg₀ : y + (0 : ℂ) • d ∈ ball 0 r := by simpa only [zero_smul, add_zero] using hyB
    have hf : ∀ᶠ t in 𝓝 (0 : ℂ), x + t • v ∈ ball 0 radius :=
      hLine.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hf₀)
    have hg : ∀ᶠ t in 𝓝 (0 : ℂ), y + t • d ∈ ball 0 r :=
      hTangentLine.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hg₀)
    exact hf.and hg
  have hContact := D.item4Physical_contact_of_boundedReverseEndpointPencils
    (Qin := Qcorr) (Qout := Qout) (V := V) (K := JetKernel.zero D.p) h dg a
    (fun t => B (x + t • v)) (fun t => R (x + t • v))
    (fun t => L.action (y + t • d)) (fun t => L.remainder (y + t • d))
    hInner hWide hM (by simpa only [zero_smul, add_zero] using hB₀)
    (by simpa only [zero_smul, add_zero] using hR₀) (C := K) (by
      filter_upwards [hCorrections, hNear] with t ht htNear
      intro ht₀
      obtain ⟨c, e₀, w, hc, hcBall, hcSize, hwZero, hwBall, hwV, L', hN', hBound⟩ := ht ht₀
      have hCoords := item4Physical_prefixDirection_eq v ε η 0 t hε hη y hy
      have hu : h + (a t).history = item4PhysicalHistory (x + t • v) := by
        have ha : (a t).history = item4PhysicalHistory (t • v) := hCoords.2.1
        have hs := item4PhysicalHistory_affine (0 : Item4PhysicalHistory J) v t
        rw [zero_add, hHistoryZero, zero_add] at hs
        rw [ha, hs, item4PhysicalHistory_affine]
      have hAllCov (k : ℕ) (hk : k ≤ J) : (a t).1.covariance k = t := hCoords.2.2 k hk
      have hAction := p.action_physicalPrefixDirection y hy v t (by simpa only [hp] using hε)
        (by simpa only [hp] using hη)
      have hAction' : p.action (y + t • d) =
          D.item4Action V (JetKernel.zero D.p) h dg J (a t) := by
        simp only [hpV, hpH, hpD] at hAction
        simpa only [hp, d, a] using hAction
      have hCovEq : ∀ k, (a t).1.covariance k = if k ≤ J then t else 0 := by
        intro k
        by_cases hk : k ≤ J
        · rw [ite_eq_left hk]
          exact hAllCov k hk
        · rw [ite_eq_right hk]
          exact dite_eq_right (fun h => hk (Nat.le_of_lt_succ h))
      exact ⟨c, e₀, 0, JetKernel.zero D.p, w, hc, hcBall, hcSize,
        fun k _ => hu ▸ hz htNear.1 k, hwZero, hwBall, by rw [hwV, hV₀, hV'],
        L', by simpa only [hu, hCovEq] using hN', hBound,
        by simpa only [hu, hV'] using (hValue _ htNear.1).1, (hValue _ htNear.1).2,
        (hVal _ htNear.2).1.trans hAction',
        ((hVal _ htNear.2).2.1).trans (congrArg _ (hVal _ htNear.2).1.symm)⟩)
  exact ⟨⟨p, L, y, d, hyB, hN, hD, hBirth, hB₀, hR₀, hContact.1, hContact.2⟩,
    rfl, rfl, rfl, rfl⟩

end TiltedIsing.Impl.RG.Packet3
