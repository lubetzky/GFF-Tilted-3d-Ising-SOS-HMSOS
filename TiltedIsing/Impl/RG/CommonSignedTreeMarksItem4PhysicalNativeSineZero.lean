-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSinePrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalPullback
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFlow
import Mathlib.Tactic

/-! # Exact native prescribed-history contact at depth zero -/

public section

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Metric Filter Asymptotics
open scoped Topology

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The shell-zero action is independent of the history quartic
coordinate. The endpoint and its initial old-unit pairing are fixed. -/
theorem chartTwoStartUnit_step_zero_constant
    (A : InfraredShellData) (V : JetKernel (chartTwoStartUnitCandidate A).p)
    (x y : Item4PhysicalHistory 0) :
    let D := chartTwoStartUnitCandidate A
    D.step (j := 0) (fun i => item4PhysicalHistory x i.val) V =
      D.step (j := 0) (fun i => item4PhysicalHistory y i.val) V
    := by
  intro D
  let H (v : Item4PhysicalHistory 0) : Hist 0 := fun i => item4PhysicalHistory v i.val
  change (jetKernelCanonicalIntegration (fun _ => D.pair (H x))).integration 0 (D.input (H x) V) =
    (jetKernelCanonicalIntegration (fun _ => D.pair (H y))).integration 0 (D.input (H y) V)
  have hPair : D.pair (H x) = D.pair (H y) :=
    (chartTwoStartUnit_prescribedPair A (item4PhysicalHistory x) rfl).1.trans
      (chartTwoStartUnit_prescribedPair A (item4PhysicalHistory y) rfl).1.symm
  rw [D.first_input_eq_endpoint _ rfl, D.first_input_eq_endpoint _ rfl, hPair]

end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.GMT17Native

/-- Turning on a physical shell-zero history direction does not change
the signed pencil action. Its primitive covariance derivative is zero
by uniqueness of the derivative of the actual fixed pairing. -/
theorem Item4Pencil.action_nativeZeroPrefixDirection
    (A : InfraredShellData) (Q : JetKernelTreeNormParameters)
    (x v : Item4PhysicalHistory 0) (V : JetKernel (chartTwoStartUnitCandidate A).p)
    (p : Item4Pencil (chartTwoStartUnitCandidate A))
    (hp : p.history = item4PhysicalHistory x)
    (y : Item4EndpointCoordinates (chartTwoStartUnitCandidate A).p Q 0)
    (hy : y.2 = 0) (hyV : p.V.add (y.endpoint.smul (p.activity : ℂ)) = V)
    (hε : 0 < p.activity) (hη : 0 < p.relativeActivity 0)
    (hD : ∀ l m, (p.covarianceDirection 0).value l m = 0) (t : ℂ) :
    let D := chartTwoStartUnitCandidate A
    let d := item4PhysicalPrefixDirection (p := D.p) (Q := Q) v p.activity p.relativeActivity
    p.action (y + t • d) = D.step (j := 0) (fun i => item4PhysicalHistory x i.val) V
    := by
  intro D d
  have hAct := p.action_physicalPrefixDirection y hy v t hε (fun k hk =>
    (Nat.eq_zero_of_le_zero hk).symm ▸ hη)
  rw [hyV, hp] at hAct
  rw [hAct]
  let a := (y + t • d).pencil p.activity p.relativeActivity p.ratio
  let h := item4PhysicalHistory x
  let u := h + a.history
  let hx : Hist 0 := fun i => h i.val
  let hu : Hist 0 := fun i => u i.val
  have hA := item4Physical_prefixDirection_eq v p.activity p.relativeActivity p.ratio t hε
    (fun k hk => (Nat.eq_zero_of_le_zero hk).symm ▸ hη) y hy
  have hHist : a.history = item4PhysicalHistory (t • v) := hA.2.1
  have hZ : KernelChart.z hu = 0 := by
    change (h 0).2 + (a.history 0).2 = 0
    rw [hHist]
    exact zero_add 0
  have hV (c : ℂ) : V.add ((JetKernel.zero D.p).smul c) = V := by
    apply JetKernel.ext_value
    funext n l q
    change V.value n l q + c * 0 = _
    rw [mul_zero, add_zero]
  let g := D.item4Pair h u p.covarianceDirection a.1.covariance
  have hPair : g 0 = D.pair hx := by
    have hEq : (g 0).value = (D.pair hx).value := by
      funext l m
      change (D.pair hx).value l m + a.1.covariance 0 * (p.covarianceDirection 0).value l m = _
      rw [hD, mul_zero, add_zero]
    generalize gz : g 0 = g₀ at hEq ⊢
    generalize gp : D.pair hx = g₁ at hEq ⊢
    cases g₀
    cases g₁
    cases hEq
    rfl
  change (jetKernelCanonicalIntegration g).integration 0 (D.input hu (V.add ((JetKernel.zero D.p).smul a.1.1))) =
    (jetKernelCanonicalIntegration (fun _ => D.pair hx)).integration 0 (D.input hx V)
  rw [hV, D.first_input_eq_endpoint _ hZ, D.first_input_eq_endpoint _ rfl]
  exact jetKernelTree_integration_eq_of_shell_eq _ _ 0 hPair V

/-- The actual zero-depth direction has exact Banach contact with the
signed pencil. The endpoint is held fixed and no covariance correction
estimate is needed at this depth. -/
theorem Item4Pencil.physicalContact_nativeZero
    (A : InfraredShellData) {Qin Qout : JetKernelTreeNormParameters}
    (B R : Item4PhysicalHistory 0 → JetKernelTreeFullSpace (chartTwoStartUnitCandidate A).p Qout)
    (x v : Item4PhysicalHistory 0) (V : JetKernel (chartTwoStartUnitCandidate A).p)
    {radius rWide r δ κ b C : ℝ} (hx : x ∈ ball 0 radius)
    (p : Item4Pencil (chartTwoStartUnitCandidate A))
    (hp : p.history = item4PhysicalHistory x)
    (y : Item4EndpointCoordinates (chartTwoStartUnitCandidate A).p Qin 0)
    (hy : y.2 = 0) (hyV : p.V.add (y.endpoint.smul (p.activity : ℂ)) = V)
    (hε : 0 < p.activity) (hη : 0 < p.relativeActivity 0)
    (L : Item4Lift (chartTwoStartUnitCandidate A) Qin Qout 0) (hyB : y ∈ ball 0 r)
    (hN : p.NormalReserve L rWide r)
    (hD : p.HasDifferential L r)
    (hBirth : p.BirthDifferential L r δ κ b C)
    (hPair : ∀ l m, (p.covarianceDirection 0).value l m = 0)
    (hValue : ∀ w ∈ ball 0 radius,
      let D := chartTwoStartUnitCandidate A
      (B w).val = D.step (j := 0) (fun i => item4PhysicalHistory w i.val) V ∧
      (R w).val = D.rem 1 (B w).val) :
    ∃ T : Item4PhysicalContact (chartTwoStartUnitCandidate A) Qin Qout 0 B R
      rWide r δ κ b C x v, T.pencil = p ∧ T.lift = L ∧ T.base = y ∧
      T.direction = item4PhysicalPrefixDirection v p.activity p.relativeActivity
    := by
  let D := chartTwoStartUnitCandidate A
  let d := item4PhysicalPrefixDirection (p := D.p) (Q := Qin) v p.activity p.relativeActivity
  have hVal := hN.2.2.choose_spec.2
  have hEqual (t : ℂ) (hw : x + t • v ∈ ball 0 radius)
      (hy' : y + t • d ∈ ball 0 r) :
      B (x + t • v) = L.action (y + t • d) ∧ R (x + t • v) = L.remainder (y + t • d) := by
    have hA := p.action_nativeZeroPrefixDirection A Qin x v V hp y hy hyV hε hη hPair t
    have hB : (B (x + t • v)).val = (L.action (y + t • d)).val :=
      (hValue _ hw).1.trans ((chartTwoStartUnit_step_zero_constant A V (x + t • v) x).trans
        (hA.symm.trans (hVal _ hy').1.symm))
    refine ⟨Subtype.ext hB, Subtype.ext ?_⟩
    rw [(hValue _ hw).2, hB, (hVal _ hy').1, (hVal _ hy').2.1]
  have hx₀ : x + (0 : ℂ) • v ∈ ball 0 radius := by simpa only [zero_smul, add_zero] using hx
  have hy₀ : y + (0 : ℂ) • d ∈ ball 0 r := by simpa only [zero_smul, add_zero] using hyB
  have hBase := hEqual 0 hx₀ hy₀
  simp only [zero_smul, add_zero] at hBase
  have hPLine : Continuous (fun t : ℂ => x + t • v) := by fun_prop
  have hTLine : Continuous (fun t : ℂ => y + t • d) := by fun_prop
  have hPevent : ∀ᶠ t in 𝓝 (0 : ℂ), x + t • v ∈ ball 0 radius :=
    hPLine.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx₀)
  have hTevent : ∀ᶠ t in 𝓝 (0 : ℂ), y + t • d ∈ ball 0 r :=
    hTLine.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hy₀)
  refine ⟨⟨p, L, y, d, hyB, hN, hD, hBirth, hBase.1, hBase.2, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · apply (isLittleO_zero id (𝓝 (0 : ℂ))).congr' _ EventuallyEq.rfl
    filter_upwards [hPevent, hTevent] with t htA htB
    exact (sub_eq_zero.mpr (hEqual t htA htB).1).symm
  · apply (isLittleO_zero id (𝓝 (0 : ℂ))).congr' _ EventuallyEq.rfl
    filter_upwards [hPevent, hTevent] with t htA htB
    exact (sub_eq_zero.mpr (hEqual t htA htB).2).symm

end TiltedIsing.Impl.RG.Packet3
