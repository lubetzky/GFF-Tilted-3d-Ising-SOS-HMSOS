-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedNativeCancellationDFIdentity
public import TiltedIsing.Impl.RG.FiniteWindowTelescopeStep
import Mathlib.Tactic

/-! # The DF-identity consumer with the slim telescope hypothesis

`packet9MatchedNativeCancellationDFIdentity_of_ward_and_windows`
(`MatchedNativeCancellationDFIdentity.lean`) asks, in `hWin`, for the full
`ExactAtProfiles` bundle at each window, but its proof reads only the identity clause (`h.2`, at
`packet9_prefix_error_of_exactAt`, `:110–:120`). Here `hWin` asks instead for the slim regularity
`Packet9TelescopeRegularity` (`FiniteWindowTelescopeStep.lean`) together with the
telescope identity. Everything else is unchanged. -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- The prefix error of the finite telescope from the identity clause alone. -/
theorem packet9_prefix_error_of_telescopeIdentity
    (w : Window) (u : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (H : ℕ)
    (h : gmt20FiniteCutoffCumulant (packet7C3Parameters w.D) packet7C3UVProfile packet7Gaussian
        (u : ℂ) (packet9BareProfileFourier J (packet9InitialDensity w.D u)) w.L (w.M : ℤ) =
      gmt20MixedDerivative (logRatio (W w u
        (packet9BareProfileFourier J (packet9InitialDensity w.D u)) 0)) +
        ∑ j ∈ Finset.range (H + 1), comparisonShell w u
          (packet9BareProfileFourier J (packet9InitialDensity w.D u)) H j) :
    let F := packet9BareProfileFourier J (packet9InitialDensity w.D u)
    dist (packet9FiniteCumulant w.D u J w.L w.M - packet9UVScalarDFAt w.D u J w.L w.M)
      (∑ j ∈ Finset.range H, gmt20MixedDerivative (shell w u F j)) =
      ‖gmt20MixedDerivative (terminal w u F H)‖ := by
  intro F
  have e : packet9FiniteCumulant w.D u J w.L w.M =
      packet9UVScalarDFAt w.D u J w.L w.M +
        ∑ j ∈ Finset.range (H+1), comparisonShell w u F H j := h
  have es : (∑ j ∈ Finset.range H, comparisonShell w u F H j) =
      ∑ j ∈ Finset.range H, gmt20MixedDerivative (shell w u F j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact ite_eq_left (Finset.mem_range.mp hj)
  rw [e, add_sub_cancel_left, Finset.sum_range_succ, es, dist_eq_norm, add_sub_cancel_left]
  simp only [comparisonShell, lt_self_iff_false, ↓reduceIte]

theorem packet9InfraredSumDFAt_of_ward_and_slimWindows
    {D : AdaptedInfraredCutoffData} {u : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hfix : ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0) ∧
      Tendsto (packet9UVScalarDFAt D u J L) atTop (𝓝 (packet9UVScalarAt D u J L)))
    (hplane : Packet9PlaneShellLimits D u J)
    (hs : ∀ H j : ℕ, j < H →
      ViaUV D H (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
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
    exact tendsto_finsetSum (Finset.range H) fun j hj =>
      (hs H j (Finset.mem_range.mp hj)).2
  intro H
  have hscale : 0 < infraredScale D.shell H :=
    div_pos D.shell.dStar.property (by positivity)
  have hsize : Tendsto (fun L => packet9TorusSize D L H) atTop atTop :=
    (tendsto_id.atTop_mul_const hscale).atTop_div_const
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  filter_upwards [packet9TorusSize_eventually D, hsize.eventually_ge_atTop 8,
    eventually_gt_atTop (0 : ℝ), hstop H] with L h0 hH hL he
  have ha : Tendsto (fun M => ∑ j ∈ Finset.range H, A j L M) atTop (𝓝 (p H L)) :=
    tendsto_finsetSum (Finset.range H) fun j hj =>
      (hs H j (Finset.mem_range.mp hj)).1 L hH
  have hku := ((hfix L h0).1.sub (hfix L h0).2).comp (tendsto_natCast_atTop_atTop (R := ℤ))
  apply le_of_tendsto (hku.dist ha)
  filter_upwards [he hL] with M hM
  simp only [Function.comp_apply, A, dite_eq_left hL]
  exact (packet9_prefix_error_of_telescopeIdentity ⟨D,L,hL,M⟩ u J H hM.1.2).le.trans hM.2

theorem packet9MatchedNativeCancellationDFIdentity_of_ward_and_slimWindows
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
      (∀ H j : ℕ, j < H → ViaUV D H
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
  exact packet9InfraredSumDFAt_of_ward_and_slimWindows hf hp hs hb ht

end TiltedIsing.Impl.RG.Weak51
