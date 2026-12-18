-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedNativeCancellationTail
import all TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDF
import Mathlib.Tactic

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

theorem packet9_uniform_annular_threshold
    {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ} (c : Fin 3 → Bool → ℂ)
    (Q : ℕ+ → (Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) → Prop)
    (h : ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∃ k₁ : ℕ+, ∀ k : ℕ+, k₁ ≤ k → Q k (fun i ω => packet9TransportedSourceR c (a i) k ω)) :
    ∃ k₁ : ℕ+, ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₁ ≤ k → Q k (fun i ω => packet9TransportedSourceR c (a i) k ω) := by
  classical
  by_cases h₀ : ∃ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a
  · obtain ⟨a₀, ha₀⟩ := h₀
    let P (k : ℕ+) (a : Fin m → EdgeSourceProfiles) :=
      Q k (fun i ω => packet9TransportedSourceR c (a i) k ω)
    have sel : ∀ k : ℕ+, ∃ a : Fin m → EdgeSourceProfiles,
        Packet10UniformAnnularEdgeProfiles ε R S a ∧
        (P k a → ∀ d, Packet10UniformAnnularEdgeProfiles ε R S d → P k d) := by
      intro k
      by_cases ht : ∀ d, Packet10UniformAnnularEdgeProfiles ε R S d → P k d
      · exact ⟨a₀, ha₀, fun _ => ht⟩
      push Not at ht
      obtain ⟨d, hd, hn⟩ := ht
      exact ⟨d, hd, fun hp => (hn hp).elim⟩
    choose A hA using sel
    let a : Fin m → EdgeSourceProfiles := fun i k => A k i k
    have ha : Packet10UniformAnnularEdgeProfiles ε R S a :=
      ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun i k r => (hA k).1.2.2.2.1 i k r,
        fun p n i k r => (hA k).1.2.2.2.2 p n i k r⟩
    obtain ⟨k₁, hk₁⟩ := h a ha
    exact ⟨k₁, fun d hd k hk => (hA k).2 (hk₁ k hk) d hd⟩
  exact ⟨1, fun a ha => (h₀ ⟨a, ha⟩).elim⟩

theorem packet9ReferenceNativeCancellationCoreDFTail_of_identity_and_fixedPeriod
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hi : Packet9MatchedNativeCancellationDFIdentity D u c)
    (hz : Packet9NativeFixedPeriodCancellationOn D u c) :
    Packet9ReferenceNativeCancellationCoreDFTail D u c := by
  apply packet9ReferenceNativeCancellationCoreDFTail_of_identity_and_uniformFixedPeriod D u c hi
  intro m hm ε R S
  exact packet9_uniform_annular_threshold (m := m) (ε := ε) (R := R) (S := S) c
    (fun _ J => ∀ᶠ L : ℝ in atTop, Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0))
    (packet9NativeFixedPeriodCancellationOn_eventualFiniteCumulantZero D u c hz m hm ε R S)

theorem packet9_tendsto_of_summable_prefix_errors
    (f : ℝ → ℂ) (p : ℕ → ℝ → ℂ) (s : ℕ → ℂ) {b : ℕ → ℝ} (hb : Summable b)
    (hp : ∀ H, Tendsto (p H) atTop (𝓝 (∑ j ∈ Finset.range H, s j)))
    (he : ∀ H, ∀ᶠ L in atTop, dist (f L) (p H L) ≤ b H) :
    Summable s ∧ Tendsto f atTop (𝓝 (∑' j, s j)) := by
  have hs : Summable s := by
    apply Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr hb).add hb)
    intro j
    have hd := (hp (j+1)).dist (hp j)
    rw [Finset.sum_range_succ, dist_eq_norm, add_sub_cancel_left] at hd
    apply le_of_tendsto hd
    filter_upwards [he (j+1), he j] with L h₁ h₂
    rw [dist_comm] at h₁
    exact (dist_triangle _ (f L) _).trans (add_le_add h₁ h₂)
  refine ⟨hs, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨H, hH, hT⟩ := ((hb.tendsto_atTop_zero.eventually (gt_mem_nhds hδ)).and
    (Metric.tendsto_nhds.mp hs.hasSum.tendsto_sum_nat _ hδ)).exists
  filter_upwards [he H, Metric.tendsto_nhds.mp (hp H) _ hδ] with L hL hP
  have h := dist_triangle (f L) (p H L) (∑' j, s j)
  have h' := dist_triangle (p H L) (∑ j ∈ Finset.range H, s j) (∑' j, s j)
  change b H < ε / 3 at hH
  linarith

theorem packet9_fixed_limits_of_ward_and_ball
    {D : AdaptedInfraredCutoffData} {u : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)} {r : ℝ}
    (hsupp : Packet9FourierSupportedIn r J)
    (hw : packet7InitialRadius D / 2 ≤ 1)
    {σ : ℝ≥0} (hu : ‖(u : ℂ)‖₊ < σ)
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hz : ∀ L : ℝ, 1 ≤ L → Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0)) :
    ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0) ∧
      Tendsto (packet9UVScalarDFAt D u J L) atTop (𝓝 (packet9UVScalarAt D u J L)) := by
  intro L hL
  have hsize : 1 ≤ (packet7InitialRadius D / 2) * L := by
    have e : (packet7InitialRadius D / 2) * L = packet9TorusSize D L 0 := by
      rw [packet9TorusSize_zero_eq_uvTorusSize]
      unfold packet8UVTorusSize packet8UVLengthUnit packet7InitialRadius
      ring
    rw [e]
    exact le_trans (by norm_num) hL
  have hpos : 0 < packet7InitialRadius D / 2 := by
    unfold packet7InitialRadius
    have := D.shell.dStar.property
    have := referenceLatticeOriented_det_pos D
    positivity
  have hl : 0 < L := (mul_pos_iff_of_pos_left hpos).mp (zero_lt_one.trans_le hsize)
  exact ⟨hz L (hsize.trans (mul_le_of_le_one_left hl.le hw)),
    (packet9SupportedUV_of_ball D hsupp hl hu (hBall hl hsize)).2.1⟩

theorem packet9_prefix_error_of_exactAt
    (w : Window) (u : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (H : ℕ) (h : ExactAtProfiles w u J H) :
    let F := packet9BareProfileFourier J (packet9InitialDensity w.D u)
    dist (packet9FiniteCumulant w.D u J w.L w.M - packet9UVScalarDFAt w.D u J w.L w.M)
      (∑ j ∈ Finset.range H, gmt20MixedDerivative (shell w u F j)) =
      ‖gmt20MixedDerivative (terminal w u F H)‖ := by
  intro F
  have e : packet9FiniteCumulant w.D u J w.L w.M =
      packet9UVScalarDFAt w.D u J w.L w.M +
        ∑ j ∈ Finset.range (H+1), comparisonShell w u F H j := h.2
  have es : (∑ j ∈ Finset.range H, comparisonShell w u F H j) =
      ∑ j ∈ Finset.range H, gmt20MixedDerivative (shell w u F j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact ite_eq_left (Finset.mem_range.mp hj)
  rw [e, add_sub_cancel_left, Finset.sum_range_succ, es, dist_eq_norm, add_sub_cancel_left]
  simp only [comparisonShell, lt_self_iff_false, ↓reduceIte]

theorem packet9InfraredSumDFAt_of_ward_and_prefix
    {D : AdaptedInfraredCutoffData} {u : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hfix : ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0) ∧
      Tendsto (packet9UVScalarDFAt D u J L) atTop (𝓝 (packet9UVScalarAt D u J L)))
    (hplane : Packet9PlaneShellLimits D u J)
    (p : ℕ → ℝ → ℂ) {b : ℕ → ℝ} (hb : Summable b)
    (hp : ∀ H, Tendsto (p H) atTop (𝓝 (∑ j ∈ Finset.range H, packet9PlaneShell D u J j)))
    (he : ∀ H, ∀ᶠ L in atTop, dist (0 - packet9UVScalarAt D u J L) (p H L) ≤ b H) :
    Packet9InfraredSumDFAt D u J := by
  obtain ⟨hs, ht⟩ := packet9_tendsto_of_summable_prefix_errors
    (fun L => 0 - packet9UVScalarAt D u J L) p (packet9PlaneShell D u J) hb hp he
  have hv : Tendsto (packet9UVScalarDFLim D u J) atTop
      (𝓝 (-(∑' j, packet9PlaneShell D u J j))) := by
    refine ht.neg.congr' ?_
    filter_upwards [packet9TorusSize_eventually D] with L hL
    simpa only [zero_sub, neg_neg] using
      (show packet9UVScalarAt D u J L = packet9UVScalarDFLim D u J L from
        (hfix L hL).2.limUnder_eq.symm)
  have eq : packet9PlaneUVScalarDF D u J = -(∑' j, packet9PlaneShell D u J j) :=
    hv.limUnder_eq
  refine ⟨fun L hL => ⟨0, (hfix L hL).1⟩,
    ⟨fun L hL => ⟨_, (hfix L hL).2⟩, by rw [eq]; exact hv⟩, hplane, hs, ?_⟩
  rw [eq, neg_add_cancel]
  exact tendsto_const_nhds.congr' ((packet9TorusSize_eventually D).mono fun L hL =>
    (hfix L hL).1.limUnder_eq.symm)

theorem packet9InfraredSumDFAt_of_ward_and_testedRemainder
    {D : AdaptedInfraredCutoffData} {u : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hfix : ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0) ∧
      Tendsto (packet9UVScalarDFAt D u J L) atTop (𝓝 (packet9UVScalarAt D u J L)))
    (hplane : Packet9PlaneShellLimits D u J) {b : ℕ → ℝ} (hb : Summable b)
    (he : ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
      dist (packet9FiniteCumulant D u J L M - packet9UVScalarDFAt D u J L M)
        (∑ j ∈ Finset.range H, packet9ShellScalarAt D u J j L) ≤ b H) :
    Packet9InfraredSumDFAt D u J := by
  refine packet9InfraredSumDFAt_of_ward_and_prefix hfix hplane
    (fun H L => ∑ j ∈ Finset.range H, packet9ShellScalarAt D u J j L) hb
    (fun H => tendsto_finsetSum (Finset.range H) fun j _ => hplane j) ?_
  intro H
  filter_upwards [packet9TorusSize_eventually D, he H] with L hL h
  have ht := ((hfix L hL).1.sub (hfix L hL).2).comp (tendsto_natCast_atTop_atTop (R := ℤ))
  exact le_of_tendsto (ht.dist tendsto_const_nhds) h

theorem packet9InfraredSumDFAt_of_ward_and_windows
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
      ExactAtProfiles ⟨D,L,h,M⟩ u J H ∧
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
  exact (packet9_prefix_error_of_exactAt ⟨D,L,hL,M⟩ u J H hM.1).le.trans hM.2

theorem packet9MatchedNativeCancellationDFIdentity_of_ward_and_windows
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
          ExactAtProfiles ⟨D,L,h,M⟩ u J H ∧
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
  exact packet9InfraredSumDFAt_of_ward_and_windows hf hp hs hb ht

end TiltedIsing.Impl.RG.Weak51
