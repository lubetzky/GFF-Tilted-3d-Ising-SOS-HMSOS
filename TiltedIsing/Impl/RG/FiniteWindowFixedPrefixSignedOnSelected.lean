-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixSelectedBounds
public import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixSignedVacua
import Mathlib.Tactic

/-! # Selected signed vacua after the fixed-period UV limit -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The fixed-period limits of the signed prefix have the ratio and vacuum guards
on the same selected windows. The reserve precedes the chart and the UV limit
uses the ratio prefix at the given period. -/
theorem packet9FixedPrefix_signedGuards_on_selected_of_uvValue_and_ordinaryCap
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t₀ > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ)
      {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
      (N : ℕ) (Z : ℕ → ℝ → ℂ) (H κ t : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let A (L : ℝ) (k : ℕ) : Alg (irDim c L) :=
        gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (fun j => Z j L) F k L 0
      20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → t ≤ t₀ →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
        StagedStepGuards ⟨D,L,h,M⟩ g) →
      Packet9StagedOrdinaryCap D g J H κ t → Packet9JointStopVacua D g J →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
        (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
          (fun M => (basis (irDim c L)).coord S (logNormalized (W ⟨D,L,h,M⟩ g F 0 0)))
          atTop (𝓝 ((basis (irDim c L)).coord S (A L 0)))) ∧
        (∀ k < N, Tendsto (fun M => zAt ⟨D,L,h,M⟩ g k) atTop (𝓝 (Z k L)))) →
      ∀ᶠ L : ℝ in atTop, ∀ k < N, ‖Z k L‖ ≤ 1 / 2 ∧
        scalarPart (integrate (Q.shellCovariance c L k (Z k L))
          (gmt20NativeShellInput Q c L (Z k L) (A L k))) ≠ 0 := by
  obtain ⟨t₀, ht₀, hFinite⟩ := packet9FixedPrefix_finiteBounds_of_ordinaryCap P
  refine ⟨t₀, ht₀, ?_⟩
  intro i g m J N Z H κ t D c Q F A hH hκ ht hGuard hCap hVac hCutoff
  have hPos : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop 0
  filter_upwards [hFinite i g J N H κ t hH hκ ht hGuard hCap hVac, hPos, hCutoff]
    with L hFloor hL hLim
  obtain ⟨hUV, hZ⟩ := hLim hL
  have hBound := hFloor hL
  have hSigned := packet9FixedPrefix_signedVacua_of_uvValue_and_finiteBounds
    D g L hL N F (fun j => Z j L) hUV hZ hBound
  intro k hk
  exact ⟨le_of_tendsto (hZ k hk).norm (hBound.mono fun _ hM => (hM k hk).1), hSigned k hk⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
