-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedNativeCancellationDFIdentitySlim
public import TiltedIsing.Impl.RG.FiniteWindowFixedStopTail
import Mathlib.Tactic

/-! # An eventual-in-`L` variant of `ViaUV` and its consumers 

`ViaUV D H v p` (`FiniteWindowHistory.lean`) asks for the `M`-limit of `v L` at EVERY
`L` with `8 ≤ packet9TorusSize D L H`. The slim DF-identity consumer
(`MatchedNativeCancellationDFIdentitySlim.lean`) reads that clause only inside a
`filter_upwards` over eventually large `L`. `ViaUVEventually` asks for the `M`-limit only for
eventually large `L`. The index `H` of `ViaUV` is only a guard on `L` and disappears. The
slim consumer and the fixed-stop tail (`FiniteWindowFixedStopTail.lean`) are
proved with it. -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- `ViaUV` with the `M`-limit required only for eventually large `L`: the two-stage limit
(first `M → ∞` at fixed `L`, then `L → ∞`) of a finite-window readout `v`, with outer limit `p`. -/
@[expose] def ViaUVEventually (v : (L : ℝ) → 0 < L → ℕ → ℂ) (p : ℂ) : Prop :=
  let a := fun L : ℝ => if h : 0 < L then v L h else fun _ => 0
  (∀ᶠ L : ℝ in atTop, Tendsto (a L) atTop (𝓝 (limUnder atTop (a L)))) ∧
  Tendsto (fun L => limUnder atTop (a L)) atTop (𝓝 p)

/-- `ViaUV` at any index implies `ViaUVEventually`: the guard `8 ≤ packet9TorusSize D L H` holds
for all large `L`. -/
theorem viaUVEventually_of_viaUV {D : AdaptedInfraredCutoffData} {H : ℕ}
    {v : (L : ℝ) → 0 < L → ℕ → ℂ} {p : ℂ} (hv : ViaUV D H v p) : ViaUVEventually v p := by
  obtain ⟨h1, h2⟩ := hv
  refine ⟨?_, h2⟩
  have hscale : 0 < infraredScale D.shell H :=
    div_pos D.shell.dStar.property (by positivity)
  have hsize : Tendsto (fun L => packet9TorusSize D L H) atTop atTop :=
    (tendsto_id.atTop_mul_const hscale).atTop_div_const
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  filter_upwards [hsize.eventually_ge_atTop 8] with L hL
  exact h1 L hL

/-- Producer form of `ViaUVEventually`, as `viaUV_of_fixedShell`
(`FiniteWindowViaUVAtProducer.lean`): an eventual `M`-limit `a L` at fixed `L`, and
`a L → p`. -/
theorem viaUVEventually_of_eventualShell {v : (L : ℝ) → 0 < L → ℕ → ℂ} {p : ℂ} {a : ℝ → ℂ}
    (hM : ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, Tendsto (v L h) atTop (𝓝 (a L)))
    (hL : Tendsto a atTop (𝓝 p)) : ViaUVEventually v p := by
  let f := fun L : ℝ => if h : 0 < L then v L h else fun _ => 0
  have key (L : ℝ) (h : 0 < L) (hv : Tendsto (v L h) atTop (𝓝 (a L))) :
      Tendsto (f L) atTop (𝓝 (a L)) := by
    rw [show f L = v L h from dif_pos h]
    exact hv
  refine ⟨?_, ?_⟩
  · filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with L hv h
    rw [(key L h (hv h)).limUnder_eq]
    exact key L h (hv h)
  · refine hL.congr' ?_
    filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with L hv h
    exact (key L h (hv h)).limUnder_eq.symm

/-- The slim `packet9InfraredSumDFAt_of_ward_and_slimWindows`
(`MatchedNativeCancellationDFIdentitySlim.lean`) with the shell clause `hs` replaced by
the eventual `ViaUVEventually` at every shell index `j`. The proof is that of the original with
`(hs H j …).1 L hH` replaced by the eventual limit over the finite range of `j < H`. -/
theorem packet9InfraredSumDFAt_of_ward_and_eventualWindows
    {D : AdaptedInfraredCutoffData} {u : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hfix : ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0) ∧
      Tendsto (packet9UVScalarDFAt D u J L) atTop (𝓝 (packet9UVScalarAt D u J L)))
    (hplane : Packet9PlaneShellLimits D u J)
    (hs : ∀ j : ℕ, ViaUVEventually
      (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
      (packet9PlaneShell D u J j))
    {b : ℕ → ℝ} (hb : Summable b)
    (hstop : ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
      (Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) H ∧
        gmt20FiniteCutoffCumulant (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
          (u : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D u)) L (M : ℤ) =
        gmt20MixedDerivative (logRatio (W ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) 0)) +
          ∑ j ∈ Finset.range (H + 1), comparisonShell ⟨D,L,h,M⟩ u
            (packet9BareProfileFourier J (packet9InitialDensity D u)) H j) ∧
      ‖gmt20MixedDerivative (terminal ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) H)‖ ≤ b H) :
    Packet9InfraredSumDFAt D u J := by
  let F := packet9BareProfileFourier J (packet9InitialDensity D u)
  let A (j : ℕ) (L : ℝ) : ℕ → ℂ := if h : 0 < L then
    fun M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u F j) else fun _ => 0
  let p (H : ℕ) (L : ℝ) := ∑ j ∈ Finset.range H, limUnder atTop (A j L)
  refine packet9InfraredSumDFAt_of_ward_and_prefix hfix hplane p hb ?_ ?_
  · intro H
    exact tendsto_finsetSum (Finset.range H) fun j _ => (hs j).2
  intro H
  have hall : ∀ᶠ L : ℝ in atTop, ∀ j ∈ Finset.range H,
      Tendsto (A j L) atTop (𝓝 (limUnder atTop (A j L))) :=
    (Filter.eventually_all_finset (Finset.range H)).2 fun j _ => (hs j).1
  filter_upwards [packet9TorusSize_eventually D, hall,
    eventually_gt_atTop (0 : ℝ), hstop H] with L h0 hA hL he
  have ha : Tendsto (fun M => ∑ j ∈ Finset.range H, A j L M) atTop (𝓝 (p H L)) :=
    tendsto_finsetSum (Finset.range H) fun j hj => hA j hj
  have hku := ((hfix L h0).1.sub (hfix L h0).2).comp (tendsto_natCast_atTop_atTop (R := ℤ))
  apply le_of_tendsto (hku.dist ha)
  filter_upwards [he hL] with M hM
  simp only [Function.comp_apply, A, dite_eq_left hL]
  exact (packet9_prefix_error_of_telescopeIdentity ⟨D,L,hL,M⟩ u J H hM.1.2).le.trans hM.2

/-- The slim DF-identity consumer
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_slimWindows`
(`MatchedNativeCancellationDFIdentitySlim.lean`) with its shell `ViaUV` clause replaced
by `ViaUVEventually` at every index `j`. All other hypotheses and the quantifier order of `hWin`
are unchanged. -/
theorem packet9MatchedNativeCancellationDFIdentity_of_ward_and_eventualWindows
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
    (hWin : ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∃ k₁ : ℕ+, ∀ k : ℕ+, k₁ ≤ k →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      let F := packet9BareProfileFourier J (packet9InitialDensity D u)
      Packet9PlaneShellLimits D u J ∧
      (∀ j : ℕ, ViaUVEventually
        (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u F j))
        (packet9PlaneShell D u J j)) ∧
      ∃ b : ℕ → ℝ, Summable b ∧
        ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
          (Packet9TelescopeRegularity ⟨D,L,h,M⟩ u F H ∧
            gmt20FiniteCutoffCumulant (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
              (u : ℂ) F L (M : ℤ) =
            gmt20MixedDerivative (logRatio (W ⟨D,L,h,M⟩ u F 0)) +
              ∑ j ∈ Finset.range (H + 1), comparisonShell ⟨D,L,h,M⟩ u F H j) ∧
          ‖gmt20MixedDerivative (terminal ⟨D,L,h,M⟩ u F H)‖ ≤ b H) :
    Packet9MatchedNativeCancellationDFIdentity D u c := by
  intro m hm ε R S
  refine packet9_uniform_annular_threshold (m := m) (ε := ε) (R := R) (S := S) c
    (fun _ J => Packet9InfraredSumDFAt D u J) ?_
  intro a ha
  obtain ⟨k₁, h⟩ := hWin m hm ε R S a ha
  refine ⟨k₁, ?_⟩
  intro k hk
  have hr : R < ((k : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ) + 1) := by
    have ht : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_one]
    exact lt_add_of_pos_right _ ht
  have hf := packet9_fixed_limits_of_ward_and_ball
    (packet9TransportedSourceR_supported_of_lt ha c k hr) hw hu hBall
    (hWard m hm ε R S a ha k)
  obtain ⟨hp, hs, b, hb, ht⟩ := h k hk
  exact packet9InfraredSumDFAt_of_ward_and_eventualWindows hf hp hs hb ht

/-- The fixed-stop tail with the eventual shell clause. Sibling of
`packet9_fixedStopTail_of_regularity_and_coarseBound` (`FiniteWindowFixedStopTail.lean`):
`hShellViaUV` is replaced by `hShellEv`, which is exactly the shell clause of
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_eventualWindows`; the summable `b`, the
regularity, the telescope identity and the terminal bound are as there. -/
theorem packet9_fixedStopTail_of_regularity_and_coarseBound_eventual
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hShellEv : ∀ j : ℕ, ViaUVEventually
      (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
      (packet9PlaneShell D u J j))
    (hReg : Packet9FixedStopRegularity D u J)
    {C L₀ : ℝ} (hCoarse : Packet9CoarseShellBound D u J C L₀) :
    (∀ j : ℕ, ViaUVEventually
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
  refine ⟨hShellEv, ?_⟩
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

/-- The consumer of the fixed-stop tail: the slim DF-identity consumer with `hWin` replaced by
its four ingredients, with `ViaUVEventually` in place of `ViaUV`. Sibling of
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_regularity_coarse`
(`FiniteWindowFixedStopTail.lean`); quantifier order of `hData` as there. -/
theorem packet9MatchedNativeCancellationDFIdentity_of_ward_and_regularity_coarse_eventual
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
      (∀ j : ℕ, ViaUVEventually
        (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
        (packet9PlaneShell D u J j)) ∧
      Packet9FixedStopRegularity D u J ∧
      ∃ C L₀ : ℝ, Packet9CoarseShellBound D u J C L₀) :
    Packet9MatchedNativeCancellationDFIdentity D u c := by
  refine packet9MatchedNativeCancellationDFIdentity_of_ward_and_eventualWindows D u c hw hu hBall
    hWard fun m hm ε R S a ha => ?_
  obtain ⟨k₁, h⟩ := hData m hm ε R S a ha
  refine ⟨k₁, fun k hk => ?_⟩
  obtain ⟨hp, hs, hr, C, L₀, hc⟩ := h k hk
  obtain ⟨hs', b, hb, ht⟩ :=
    packet9_fixedStopTail_of_regularity_and_coarseBound_eventual D u _ hs hr hc
  exact ⟨hp, hs', b, hb, ht⟩

end TiltedIsing.Impl.RG.Weak51
