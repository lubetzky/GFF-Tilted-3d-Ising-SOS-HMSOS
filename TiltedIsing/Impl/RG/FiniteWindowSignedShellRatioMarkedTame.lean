-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTestedJetTame
import all TiltedIsing.Impl.RG.FiniteWindowTelescopeStep
import all TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import TiltedIsing.Impl.Reference.GMT20UVVacuumGuard
import Mathlib.Tactic

/-! # Tame jets of the prepared prefix shells at a prescribed ratio sequence -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The jets at zero of a function analytic at zero whose scalar and odd coordinates vanish near
zero lie in `PreparedTame`. -/
theorem iteratedFDeriv_mem_preparedTame_of_coord_eventually_zero (w : Window) {m : ℕ}
    (U : (Fin m → ℂ) → PreparedCoords w) (hU : AnalyticAt ℂ U 0)
    (hz : ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
      (S = ∅ ∨ ¬ Even S.card) → (fun t => U t S) =ᶠ[𝓝 (0 : Fin m → ℂ)] fun _ => 0) :
    ∀ n, 0 < n → ∀ y : Fin n → Fin m → ℂ, iteratedFDeriv ℂ n U 0 y ∈ PreparedTame w := by
  intro n hn y S hS
  have hUn : ContDiffAt ℂ n U 0 := hU.contDiffAt
  let Q : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj S
  have hproj := congrArg (fun D => D y) (Q.iteratedFDeriv_comp_left hUn le_rfl)
  have hzero := ((hz S hS).iteratedFDeriv ℂ n).eq_of_nhds
  change iteratedFDeriv ℂ n U 0 y S = 0
  rw [← show iteratedFDeriv ℂ n (fun t => U t S) 0 y = iteratedFDeriv ℂ n U 0 y S from hproj,
    hzero, iteratedFDeriv_const_of_ne hn.ne']
  rfl

/-- The scalar part of a normalized logarithm is zero or has modulus at least one. -/
theorem scalarPart_logNormalized_eq_zero_or_one_le {m : ℕ} (W : Alg m) :
    scalarPart (logNormalized W) = 0 ∨ 1 ≤ ‖scalarPart (logNormalized W)‖ := by
  rw [scalarPart_logNormalized_eq]
  split_ifs with h
  · right
    have hsum : ((∑ k ∈ Finset.range (4 * m + 2), ((k + 1 : ℕ) : ℂ)⁻¹ : ℂ)) =
        ((∑ k ∈ Finset.range (4 * m + 2), (((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_neg, hsum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun k _ => by positivity)]
    have := Finset.single_le_sum (f := fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹)
      (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : 0 < 4 * m + 2))
    simpa using this
  · left; rfl

/-- The shell input has the scalar part of its argument. -/
theorem scalarPart_gmt20NativeShellInput (P : GMT20Parameters) (c L : ℝ) (z : ℂ)
    (V : Alg (irDim c L)) : scalarPart (gmt20NativeShellInput P c L z V) = scalarPart V := by
  unfold gmt20NativeShellInput
  rw [scalarPart_rescaleEven, map_sub, GMT20Parameters.scalarPart_localQuadratic, sub_zero]

/-- A continuous function that is zero or of modulus at least one, and zero at the origin,
vanishes near the origin. -/
theorem eventually_zero_of_zero_or_one_le {E : Type*} [TopologicalSpace E] {x : E} (f : E → ℂ)
    (hf : ContinuousAt f x) (h0 : f x = 0) (hd : ∀ a, f a = 0 ∨ 1 ≤ ‖f a‖) :
    ∀ᶠ a in 𝓝 x, f a = 0 := by
  have h := hf.eventually (Metric.ball_mem_nhds (f x) one_pos)
  filter_upwards [h] with a ha
  rcases hd a with h | h
  · exact h
  · rw [h0, dist_zero_right] at ha
    exact absurd ha (not_lt.mpr h)

/-- An element all of whose odd exterior coordinates vanish is even. -/
theorem packet9ReferenceEven_of_odd_coord_zero {m : ℕ} (A : Alg m)
    (ha : ∀ S, ¬ Even S.card → (basis m).coord S A = 0) : Packet9ReferenceEven A := by
  classical
  let b := basis m
  have hSum : A = ∑ S, b.coord S A • b S := (b.sum_equivFun A).symm
  unfold Packet9ReferenceEven
  conv_lhs => rw [hSum, map_sum]
  conv_rhs => rw [hSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, parity_basis]
  by_cases hs : Even S.card
  · rw [hs.neg_one_pow, one_smul]
  · simp only [b, ha S hs, zero_smul]

private theorem ratioMarked_uvPotential_coord_eq_lim
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ)
    {m : ℕ} (F : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ)
    (S : Finset (Fin (4 * irDim c L))) :
    (basis _).coord S (gmt20SignedUVPotential P χUV c v g F L t) =
      limUnder atTop (fun N : ℤ =>
        (basis _).repr (logNormalized (gmt20SignedUVWeight P χUV c v g F L N t)) S) := by
  unfold gmt20SignedUVPotential
  rw [map_sum, Finset.sum_eq_single S]
  · simp [Module.Basis.coord_apply]
  · intro T hT hTS
    simp [Module.Basis.coord_apply, hTS]
  · simp

/-- The signed UV potential is even at every source amplitude. -/
theorem signedUVPotential_even (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (F : Fourier m) (t : Fin m → ℂ) :
    Packet9ReferenceEven (gmt20SignedUVPotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ) F L t) := by
  apply packet9ReferenceEven_of_odd_coord_zero
  intro S hS
  rw [ratioMarked_uvPotential_coord_eq_lim]
  have h : Tendsto (fun N : ℤ => (basis _).repr (logNormalized (gmt20SignedUVWeight
      (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian
      (g : ℂ) F L N t)) S) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with N hN
    have h := packet9_history_even ⟨D, L, hL, N.toNat⟩ g F 0 t
    change Packet9ReferenceEven (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ) F L ((N.toNat : ℕ) : ℤ) t) at h
    rw [Int.toNat_of_nonneg hN] at h
    exact (packet9TS_even_repr (normalizedLog_even h) S hS).symm
  exact h.limUnder_eq

/-- The signed UV potential has zero scalar part near the origin, given a neighborhood on which
the cutoff weights have nonzero scalar part for all large cutoffs. -/
theorem signedUVPotential_scalar_eventually_zero (D : AdaptedInfraredCutoffData) (g : ℝ) (L : ℝ)
    {m : ℕ} (F : Fourier m)
    (hNZ : ∃ V : Set (Fin m → ℂ), (0 : Fin m → ℂ) ∈ V ∧ IsOpen V ∧ ∀ᶠ N : ℤ in atTop,
      ∀ t ∈ V, scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ) F L N t) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), scalarPart (gmt20SignedUVPotential (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ) F L t) = 0 := by
  obtain ⟨V, h0, hV, hN⟩ := hNZ
  filter_upwards [hV.mem_nhds h0] with t ht
  change (basis _).coord ∅ _ = 0
  rw [ratioMarked_uvPotential_coord_eq_lim]
  have h : Tendsto (fun N : ℤ => (basis _).repr (logNormalized (gmt20SignedUVWeight
      (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian
      (g : ℂ) F L N t)) ∅) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN] with N hNt
    exact (scalarPart_logNormalized (hNt t ht)).symm
  exact h.limUnder_eq

/-- Every level of the signed recursion is even at every source amplitude and every ratio
sequence. -/
theorem signedPotential_even (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (F : Fourier m) (z : ℕ → ℂ) (j : ℕ) (t : Fin m → ℂ) :
    Packet9ReferenceEven (gmt20SignedPotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ) z F j L t) := by
  induction j with
  | zero => exact signedUVPotential_even D g hL F t
  | succ j ih =>
    exact normalizedLog_even (packet9ReferenceWick_even _ (packet9ReferenceExpTrunc_even
      (packet9ReferenceSubstitute_even (packet9ReferenceShellInput_even D L (z j) ih))))

/-- The jets at zero of the prepared shell coordinates of an even potential with vanishing scalar
part near zero lie in `PreparedTame`. -/
theorem preparedShell_jets_tame_of_even_scalar (w : Window) {m : ℕ}
    (U : (Fin m → ℂ) → PreparedCoords w)
    (A : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)) (ζ : ℂ)
    (hU : ∀ t S, U t S = (basis _).coord S (gmt20NativeShellInput (packet7C3Parameters w.D)
      (packet7InitialRadius w.D) w.L ζ (A t)))
    (hAn : AnalyticAt ℂ U 0) (hEven : ∀ t, Packet9ReferenceEven (A t))
    (hSc : ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), scalarPart (A t) = 0) :
    ∀ n, 0 < n → ∀ y : Fin n → Fin m → ℂ, iteratedFDeriv ℂ n U 0 y ∈ PreparedTame w := by
  apply iteratedFDeriv_mem_preparedTame_of_coord_eventually_zero w U hAn
  intro S hS
  rcases hS with rfl | hodd
  · filter_upwards [hSc] with t ht
    rw [hU]
    change scalarPart _ = 0
    rw [scalarPart_gmt20NativeShellInput, ht]
  · exact Eventually.of_forall fun t => by
      show U t S = 0
      rw [hU]
      exact (Module.Basis.coord_apply _ _ _).trans
        (packet9TS_even_repr (packet9ReferenceShellInput_even w.D w.L ζ (hEven t)) S hodd)

/-- The scalar part of a normalized logarithm that is continuous and vanishes at the origin
vanishes near the origin. -/
theorem logNormalized_scalar_eventually_zero (w : Window) {m : ℕ}
    (U : (Fin m → ℂ) → PreparedCoords w)
    (A : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)) (ζ : ℂ)
    (G : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L))
    (hU : ∀ t S, U t S = (basis _).coord S (gmt20NativeShellInput (packet7C3Parameters w.D)
      (packet7InitialRadius w.D) w.L ζ (A t)))
    (hAn : AnalyticAt ℂ U 0) (hlog : ∀ t, A t = logNormalized (G t))
    (h0 : scalarPart (A 0) = 0) :
    ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), scalarPart (A t) = 0 := by
  have hs (t : Fin m → ℂ) : scalarPart (A t) = U t ∅ := by
    rw [hU t ∅]
    exact (scalarPart_gmt20NativeShellInput _ _ _ _ _).symm
  have hf : ContinuousAt (fun t => scalarPart (A t)) 0 := by
    have h := continuousAt_pi.mp hAn.continuousAt ∅
    exact h.congr (Eventually.of_forall fun t => (hs t).symm)
  exact eventually_zero_of_zero_or_one_le _ hf h0 fun t => by
    rw [hlog t]
    exact scalarPart_logNormalized_eq_zero_or_one_le _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
