-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetItem5RouteB
import TiltedIsing.Impl.Height.HeightLatticeMultiplierRegularity
import Mathlib.Tactic

/-! # Route B: the plane readout of the reference expansion 

`p180MarkedBudget_of_f54Runs` (`MarkedBudgetItem5RouteB.lean`) asks for a plane shell multiplier
`U` and the calibration `hX` of the reference expansion `X` against it. Here `U` is DEFINED from
`X`: `p180Item5Plane v X` is the lattice multiplier
of the pinned pair row of `X`, read at the height momentum `packet8ReflInv k`. Then `hX` is a
consequence of absolute summability, the continuity clause of the multiplier is a consequence of absolute
summability, and absolute summability of `X` follows from that of `Y` (at zero momentum) and the
weighted difference. What remains is its tested identity with the plane shell
(`Packet8F54PlaneIdentity`), the UV-first test identity of the sampled reference.

Nothing here constructs `X`. The final reduction
`p180MarkedBudget_of_f54Runs_of_planeIdentity` is conditional on `Packet8F54PlaneIdentity`. -/

@[expose] public section

open MeasureTheory Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer
open scoped ENNReal NNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "Z" => ℤ × ℤ
local notation "E" => ReferenceSamplingPlane

/-- The lattice kernel `2 v · pair` of the pinned pair row of `X` at shell `j`, colours `![i,t]`. -/
def p180Item5Kernel (v : ℂ) {D : KernelChart} (X : Item5PrescribedExpansion D)
    (j : ℕ) (i t : Fin 3) : Z → ℂ :=
  fun z => 2 * (v * p180Item5Pair (X.connectedOutput j) ![i, t] z)

/-- The plane multiplier of the reference expansion `X`, in native momentum `k`: the lattice
multiplier of its pinned pair kernel at the height momentum `packet8ReflInv k`. -/
def p180Item5Plane (v : ℂ) {D : KernelChart} (X : Item5PrescribedExpansion D)
    (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ) : ℂ :=
  latticeMultiplier (p180Item5Kernel v X j i t) (packet8ReflInv k)

/-- The calibration `p180Item5Read` is the definition of the lattice series of the kernel. -/
theorem p180Item5Read_iff {D : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion D)
    (j : ℕ) (i t : Fin 3) (p : E) (b : ℂ) :
    p180Item5Read v X j i t p b ↔
      HasSum (fun z : Z => heightTestPhase p (-z) * p180Item5Kernel v X j i t z) b :=
  Iff.rfl

/-- Absolute summability of the kernel gives the calibration `hX` at every momentum. -/
theorem p180Item5Read_of_summable {D : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion D)
    (j : ℕ) (i t : Fin 3) (hs : Summable fun z => ‖p180Item5Kernel v X j i t z‖) (p : E) :
    p180Item5Read v X j i t p (latticeMultiplier (p180Item5Kernel v X j i t) p) := by
  have h : Summable fun z : Z => heightTestPhase p (-z) * p180Item5Kernel v X j i t z := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_heightTestPhase, one_mul] using hs
  exact h.hasSum

/-- `hX` for `U = p180Item5Plane v X`. -/
theorem p180Item5Read_plane {D : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion D)
    (hs : ∀ j i t, Summable fun z => ‖p180Item5Kernel v X j i t z‖) (j : ℕ) (i t : Fin 3)
    (p : E) :
    p180Item5Read v X j i t p (p180Item5Plane v X j i t (packet8Refl p)) := by
  unfold p180Item5Plane
  rw [packet8ReflInv_packet8Refl]
  exact p180Item5Read_of_summable v X j i t (hs j i t) p

/-- The continuity clause for `p180Item5Plane v X`. -/
theorem continuous_p180Item5Plane {D : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion D)
    (hs : ∀ j i t, Summable fun z => ‖p180Item5Kernel v X j i t z‖) (j : ℕ) (i t : Fin 3) :
    Continuous (p180Item5Plane v X j i t) :=
  (continuous_latticeMultiplier (hs j i t)).comp continuous_packet8ReflInv

/-- Absolute summability of the kernel of the reference `X` from that of the native `Y` and the
finite weighted cost of the difference.  Both kernels are the colour-`![i,t]` pair kernels. -/
theorem summable_item5Kernel_of_difference {D : KernelChart} (v : ℂ)
    (X Y : Item5PrescribedExpansion D) (j : ℕ) (i t : Fin 3)
    (hY : Summable fun z => ‖p180Item5Kernel v Y j i t z‖)
    (hD : Summable fun z : Z => ‖p180Item5Pair
      (item5Difference (Y.connectedOutput j) (X.connectedOutput j)) ![i, t] z‖) :
    Summable fun z => ‖p180Item5Kernel v X j i t z‖ := by
  have h : Summable fun z : Z => ‖p180Item5Kernel v Y j i t z -
      2 * (v * p180Item5Pair
        (item5Difference (Y.connectedOutput j) (X.connectedOutput j)) ![i, t] z)‖ := by
    refine Summable.of_nonneg_of_le (fun z => norm_nonneg _) (fun z => ?_)
      (hY.add ((hD.mul_left ‖v‖).mul_left 2))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
  refine h.congr fun z => ?_
  congr 1
  simp only [p180Item5Kernel, p180Item5Pair, item5Difference]
  ring

/-- **The UV-first test identity of the reference expansion `X`.** This is exactly the tested
identity of the plane shell multiplier (`Packet8PlaneShellMultiplier`) for the multiplier `p180Item5Plane v X`: the plane
shell `packet9PlaneShell` of the coupled test profiles (the `L → ∞`, UV-first `limUnder` of the
torus shells) is the pairing with the lattice multiplier of the pinned pair row of `X`. -/
def Packet8F54PlaneIdentity (D : AdaptedInfraredCutoffData) (g r : ℝ)
    (c : Fin 3 → Bool → ℂ) {K : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion K) : Prop :=
  ∀ (j : ℕ) (i t : Fin 3) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
      packet9PlaneShell D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j =
        packet8PlanePairing ψ (p180Item5Plane v X j i t)

/-- The plane shell multiplier condition for the plane multiplier of `X`: continuity is automatic, the identity is the input. -/
theorem packet8PlaneShellMultiplier_p180Item5Plane {D : AdaptedInfraredCutoffData} {g r : ℝ}
    {c : Fin 3 → Bool → ℂ} {K : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion K)
    (hs : ∀ j i t, Summable fun z => ‖p180Item5Kernel v X j i t z‖)
    (hid : Packet8F54PlaneIdentity D g r c v X) :
    Packet8PlaneShellMultiplier D g (packet8NativeBall r) c (p180Item5Plane v X) :=
  ⟨continuous_p180Item5Plane v X hs, hid⟩

/-- The identity follows from the `L → ∞` limit of the finite-period torus shells (the
`Tendsto` form of the plane shell), with the pairing against the multiplier of `X` as limit. -/
theorem packet8F54PlaneIdentity_of_torusLimit {D : AdaptedInfraredCutoffData} {g r : ℝ}
    {c : Fin 3 → Bool → ℂ} {K : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion K)
    (h : ∀ (j : ℕ) (i t : Fin 3) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        Tendsto (packet9ShellScalarAt D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j) atTop
          (𝓝 (packet8PlanePairing ψ (p180Item5Plane v X j i t)))) :
    Packet8F54PlaneIdentity D g r c v X := by
  intro j i t ψ J₁ J₂ ht
  rw [packet9PlaneShell_eq_limUnder]
  exact (h j i t ψ J₁ J₂ ht).limUnder_eq

/-- Summability of `Y` at zero momentum from the calibration `hY` and (L2). -/
theorem summable_item5Kernel_native {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d) {r : ℝ} (hr : 0 < r)
    (hlat : T.ShellPointwise) {K : KernelChart} (v : ℂ) (Y : Item5PrescribedExpansion K)
    (hY : ∀ j i t p, p ∈ Metric.ball 0 r → ∀ u,
      HasSum (fun z : Z => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
        p180Item5Read v Y j i t p u) (j : ℕ) (i t : Fin 3) :
    Summable fun z => ‖p180Item5Kernel v Y j i t z‖ := by
  have hlat' : Summable fun z : Z => heightTestPhase 0 (-z) * T.shellPair j ![(z,i),(0,t)] := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_heightTestPhase, one_mul] using hlat.summable j i t
  have h := hY j i t 0 (Metric.mem_ball_self hr) _ hlat'.hasSum
  have h0 : ∀ z : Z, heightTestPhase (0 : E) (-z) = 1 := fun z => by
    simp [heightTestPhase, heightTestAngle]
  rw [p180Item5Read_iff] at h
  simp only [h0, one_mul] at h
  exact summable_norm_iff.mpr h.summable

/-- Summability of the difference kernel from the finite weighted cost of the difference. -/
theorem summable_item5Difference_of_cost {K : KernelChart} (X Y : Item5PrescribedExpansion K)
    (j : ℕ) {a s : ℝ} (ha : 0 < a)
    (hcost : p180CountCost a s (fun _ : Unit =>
      p180Item5Pair (item5Difference (Y.connectedOutput j) (X.connectedOutput j))) ≠ ⊤)
    (i t : Fin 3) :
    Summable fun z : Z => ‖p180Item5Pair
      (item5Difference (Y.connectedOutput j) (X.connectedOutput j)) ![i, t] z‖ :=
  (((p180Joint_of_countCost ha _ hcost).1 ![i, t]).comp_injective
    (i := fun z : Z => ((), z)) fun _ _ h => (Prod.ext_iff.mp h).2)

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **Route B with the plane multiplier defined from `X`.** As `p180MarkedBudget_of_f54Runs`, but
`U = p180Item5Plane v X`: the hypotheses `hU` and `hX` are replaced by the single tested
identity `Packet8F54PlaneIdentity` of the reference expansion. Conditional on it. -/
theorem p180MarkedBudget_of_f54Runs_of_planeIdentity
    (T : Packet8NativeTrajectoryAt hb hx w d) {g r : ℝ} (hr : 0 < r)
    {c : Fin 3 → Bool → ℂ} (hlat : T.ShellPointwise)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    ∃ k b ε : ℝ, 0 < k ∧ k ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε ∧
    ∀ (X Y : Item5PrescribedExpansion D) (δ K : ℝ) (v : ℂ), 0 ≤ δ → δ ≤ ε → 0 ≤ K →
      (∀ j, X.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
      (∀ j, Y.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
      (∀ j, X.DifferenceBudget Y k b ρ c₁ cΓ 1 0 K (fun t => K * decay (1/32)^t) j) →
      (∀ j i t p, p ∈ Metric.ball 0 r → ∀ u,
        HasSum (fun z : Z => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
        p180Item5Read v Y j i t p u) →
      Packet8F54PlaneIdentity T.native g r c v X →
      ∃ (a : ℝ) (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (P : ℕ → Packet9ScalarGroups 1 E)
        (Q : ℕ → Fin 3 → Fin 3 → E → ℂ), 0 < a ∧
        selectedLatticeMarkedExpansion T r L Q ∧
        selectedPlaneMarkedExpansion T g r c (p180Item5Plane v X) P Q ∧
        Packet8MarkedWeightedBudget T.native.shell a B L P := by
  intro D
  obtain ⟨a,k,b,ε,C,ha,hk,hk',hb',hε,hC,H⟩ :=
    p180Item5Cost_of_f54 D T.native rfl rfl h₁ hΓ hκ hρ hE hz hs
  refine ⟨k,b,ε,hk,hk',hb',hε,?_⟩
  intro X Y δ K v hδ hδε hK h₁X h₁Y hxy hY hid
  have hcost := fun j => H X Y δ K hδ hδε hK j (h₁X j) (h₁Y j) (hxy j)
  have hfin (j : ℕ) : p180CountCost a (infraredScale T.native.shell j) (fun _ : Unit =>
      p180Item5Pair (item5Difference (Y.connectedOutput j) (X.connectedOutput j))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcost j)
  have hsX : ∀ j i t, Summable fun z => ‖p180Item5Kernel v X j i t z‖ := fun j i t =>
    summable_item5Kernel_of_difference v X Y j i t
      (summable_item5Kernel_native T hr hlat v Y hY j i t)
      (summable_item5Difference_of_cost X Y j ha (hfin j) i t)
  obtain ⟨B,L,P,Q,_,h⟩ := p180MarkedBudget_of_item5 T hr
    (packet8PlaneShellMultiplier_p180Item5Plane v X hsX hid) X Y hlat v hY
    (fun j i t p _ => p180Item5Read_plane v X hsX j i t p) ha
    ⟨C*K, mul_nonneg hC.le hK⟩ hcost
  exact ⟨a,B,L,P,Q,ha,h⟩

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
