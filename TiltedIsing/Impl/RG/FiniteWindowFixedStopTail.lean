-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedNativeCancellationDFIdentitySlim
public import TiltedIsing.Impl.RG.FiniteWindowViaUVAtProducer
import Mathlib.Tactic

/-! # The fixed-stop tail: the remaining hypotheses of the slim DF-identity consumer

`packet9MatchedNativeCancellationDFIdentity_of_ward_and_slimWindows`
(`MatchedNativeCancellationDFIdentitySlim.lean`) asks, besides `Packet9PlaneShellLimits`,
for (i) the shell `ViaUV` limits at every stop `H > j` and (ii) a summable `b` with, for every
fixed `H`, eventually in `L` and then in `M`, the slim regularity, the telescope identity and
`‖terminal‖ ≤ b H`. Here (i) and (ii) are derived at FIXED stop `H` from

* (a) `Packet9FixedStopRegularity`: `Packet9TelescopeRegularity` at every fixed `H`, eventually in
 `L` and then in `M` (no regularity up to `jointStop` is used);
* (b) `Packet9CoarseShellBound`: the coarse comparison-shell bound
 `‖comparisonShell w u F H j‖ ≤ C 2^{-j/2}` for `L ≥ L₀` (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`], where
 `C = C_m (1+k)^m`, `L₀ = C' k`), all `M`, all stops `H ≤ jointStop` and `j ≤ H`;
* the shell `ViaUV` limits at index `j+1` (`hShellViaUV`), which is not proved here.

The telescope identity is the slim `packet9_finiteCumulant_telescope_of_telescopeRegularity`
(`FiniteWindowTelescopeStep.lean`). -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- (a) The slim regularity of the finite telescope at every fixed stop `H`, eventually in `L` and
then in `M`: the form of the regularity clause of `hWin` in
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_slimWindows`. -/
@[expose] def Packet9FixedStopRegularity (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
      (packet9BareProfileFourier J (packet9InitialDensity D u)) H

/-- (b) The coarse comparison-shell bound, uniformly in `M`, for `L ≥ L₀`, for every stop `H`
not beyond the joint stop and every `j ≤ H` (the `H`-th entry is the terminal derivative). With
`J` the transported sources of scale `k`, the proof of Proposition 5.56 [`prop:smooth-source-cumulants`] gives `C = C_m (1+k)^m` and
`L₀ = C' k`; the ratio is `2^{-1/2}`. -/
@[expose] def Packet9CoarseShellBound (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (C L₀ : ℝ) : Prop :=
  ∀ L : ℝ, L₀ ≤ L → ∀ h : 0 < L, ∀ M : ℕ, ∀ H j : ℕ, H ≤ jointStop ⟨D,L,h,M⟩ → j ≤ H →
    ‖comparisonShell ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) H j‖ ≤
      C * (Real.sqrt 2)⁻¹ ^ j

/-- A fixed stop `H` is not beyond the joint stop once the torus is `8` times a dyadic scale
`2^H` (the guard `8 ≤ packet9TorusSize D L H`, cf. `q9_before_stop_iff` ). -/
theorem packet9_le_jointStop_of_torusSize (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (M H : ℕ) (h0 : 8 ≤ packet9TorusSize D L 0) (hH : 8 ≤ packet9TorusSize D L H) :
    H ≤ jointStop ⟨D,L,hL,M⟩ := by
  have e : packet9TorusSize D L H = packet9TorusSize D L 0 / 2 ^ H := by
    unfold packet9TorusSize infraredScale
    rw [pow_zero, div_one]
    ring
  have hn : 1 ≤ ⌊packet9TorusSize D L 0 / 8⌋₊ :=
    Nat.le_floor (by norm_num; linarith)
  change H ≤ Nat.log2 ⌊packet9TorusSize D L 0 / 8⌋₊
  rw [Nat.le_log2 (by omega), Nat.le_floor_iff' (by positivity)]
  rw [e, le_div_iff₀ (by positivity)] at hH
  push_cast
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  linarith

/-- `ViaUV` at index `j+1` gives `ViaUV` at every larger index `H > j` (the guard
`8 ≤ packet9TorusSize D L H` implies the guard at `j+1`). -/
theorem viaUV_of_viaUV_succ {D : AdaptedInfraredCutoffData} {j H : ℕ} (hj : j < H)
    {v : (L : ℝ) → 0 < L → ℕ → ℂ} {p : ℂ} (hv : ViaUV D (j+1) v p) : ViaUV D H v p := by
  obtain ⟨h1, h2⟩ := hv
  refine viaUV_of_fixedShell hj
    (a := fun L => limUnder atTop (if h : 0 < L then v L h else fun _ => 0))
    (fun L h hL => ?_) h2
  have := h1 L hL
  simpa only [dite_eq_left h] using this

/-- **The fixed-stop tail.** The hypotheses (a) `Packet9FixedStopRegularity`, (b)
`Packet9CoarseShellBound` and the shell `ViaUV` limits at index `j+1` give, at every fixed
stop `H`, exactly the two remaining hypotheses of `hWin` in
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_slimWindows`: the shell `ViaUV` limits
and a summable `b` (chosen before `H`) with the slim regularity, the telescope identity and
`‖terminal‖ ≤ b H`, for every `H`, eventually in `L` and then in `M`. -/
theorem packet9_fixedStopTail_of_regularity_and_coarseBound
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hShellViaUV : ∀ j : ℕ, ViaUV D (j+1)
      (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
      (packet9PlaneShell D u J j))
    (hReg : Packet9FixedStopRegularity D u J)
    {C L₀ : ℝ} (hCoarse : Packet9CoarseShellBound D u J C L₀) :
    (∀ H j : ℕ, j < H → ViaUV D H
      (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
      (packet9PlaneShell D u J j)) ∧
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
        (Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
            (packet9BareProfileFourier J (packet9InitialDensity D u)) H ∧
          gmt20FiniteCutoffCumulant (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
            (u : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D u)) L (M : ℤ) =
          gmt20MixedDerivative (logRatio (W ⟨D,L,h,M⟩ u
            (packet9BareProfileFourier J (packet9InitialDensity D u)) 0)) +
            ∑ j ∈ Finset.range (H + 1), comparisonShell ⟨D,L,h,M⟩ u
              (packet9BareProfileFourier J (packet9InitialDensity D u)) H j) ∧
        ‖gmt20MixedDerivative (terminal ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) H)‖ ≤ b H := by
  refine ⟨fun H j hj => viaUV_of_viaUV_succ hj (hShellViaUV j), ?_⟩
  have hq : (Real.sqrt 2)⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨fun j => C * (Real.sqrt 2)⁻¹ ^ j,
    (summable_geometric_of_lt_one (by positivity) hq).mul_left C, fun H => ?_⟩
  have hscale : 0 < infraredScale D.shell H :=
    div_pos D.shell.dStar.property (by positivity)
  have hsize : Tendsto (fun L => packet9TorusSize D L H) atTop atTop :=
    (tendsto_id.atTop_mul_const hscale).atTop_div_const
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  filter_upwards [hReg H, eventually_ge_atTop L₀, hsize.eventually_ge_atTop 8,
    packet9TorusSize_eventually D] with L hreg hL₀ hH h0 h
  filter_upwards [hreg h] with M hM
  refine ⟨⟨hM, packet9_finiteCumulant_telescope_of_telescopeRegularity ⟨D,L,h,M⟩ u _ H hM⟩, ?_⟩
  have := hCoarse L hL₀ h M H H (packet9_le_jointStop_of_torusSize D L h M H h0 hH) le_rfl
  simpa only [comparisonShell, lt_self_iff_false, ↓reduceIte] using this

/-- The slim DF-identity consumer with `hWin` replaced by its four ingredients: for each
transported source list, the plane shell limits, the shell `ViaUV` limits at index `j+1`,
(a) and (b). The quantifier order of `hWin` is kept: `k₁` first, then `k ≥ k₁`, then `b` (here
`C`, `L₀`), then `H`, `L`, `h`, `M`. -/
theorem packet9MatchedNativeCancellationDFIdentity_of_ward_and_regularity_coarse
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hw : packet7InitialRadius D / 2 ≤ 1)
    {σ : ℝ≥0} (hu : ‖(u : ℂ)‖₊ < σ)
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hWard : ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∀ a : Fin m → EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, ∀ L : ℝ, 1 ≤ L →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0))
    (hData : ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∃ k₁ : ℕ+, ∀ k : ℕ+, k₁ ≤ k →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      Packet9PlaneShellLimits D u J ∧
      (∀ j : ℕ, ViaUV D (j+1)
        (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
        (packet9PlaneShell D u J j)) ∧
      Packet9FixedStopRegularity D u J ∧
      ∃ C L₀ : ℝ, Packet9CoarseShellBound D u J C L₀) :
    Packet9MatchedNativeCancellationDFIdentity D u c := by
  refine packet9MatchedNativeCancellationDFIdentity_of_ward_and_slimWindows D u c hw hu hBall
    hWard fun m hm ε R S a ha => ?_
  obtain ⟨k₁, h⟩ := hData m hm ε R S a ha
  refine ⟨k₁, fun k hk => ?_⟩
  obtain ⟨hp, hs, hr, C, L₀, hc⟩ := h k hk
  obtain ⟨hs', b, hb, ht⟩ :=
    packet9_fixedStopTail_of_regularity_and_coarseBound D u _ hs hr hc
  exact ⟨hp, hs', b, hb, ht⟩

end TiltedIsing.Impl.RG.Weak51
