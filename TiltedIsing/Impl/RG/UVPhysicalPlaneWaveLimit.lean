-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPinnedProjectionLimit
public import TiltedIsing.Impl.RG.UVSignedPinnedTaylor
import Mathlib.Tactic

/-! # Cutoff limits of the actual positive-field UV Taylor coordinates -/

public section

open Filter Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The signed finite Taylor coordinate of a positive even retained
word at labelled plane waves converges on the fixed physical period. -/
theorem packet9UV_signedTaylor_tendsto_of_selectedTopCarrier
    {m d : ℕ} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (htop : ∀ M : ℕ, ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ) (r : ℕ) [Nonempty (Fin (r+m))]
    (u : Finset (Fin (2*d))) (hu : Even u.card) (hf : 2 ≤ u.card)
    (v : Fin u.card → IRPair (packet7InitialRadius D) L × Bool) (hv : Function.Injective v) :
    let c := packet7InitialRadius D
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let ix i := (irEquiv c L) (v i).1
    let S := Finset.univ.image fun i => phiIdx (ix i) (v i).2
    let sign := (basis _).repr ((List.ofFn fun i => phi (v i).2 (ix i)).prod) S
    let raw (M : ℕ) g t := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian
        g J L ((M : ℤ)+k+1) t))
    ∃ z : ℂ, Tendsto (fun M : ℕ => sign * taylorV2 r (raw M)) atTop (𝓝 z) := by
  intro c J ix S sign raw
  let s := c/2
  let T := s*L
  let hT := mul_pos hs hL
  let P := packet7C3Parameters D
  let F : ℂ := Real.sqrt (s^3 * P.sqrtDisc)
  let factor := (∏ i : Fin (m+r), if i.val < r then (P.discriminant : ℂ)⁻¹
    else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)) *
    (∏ i : Fin u.card, (if (v i).2 then F else -F) / (T : ℂ)^2) *
    ((L : ℂ)^(2*u.card)*(T : ℂ)^2/(L : ℂ)^2)
  have hCount : ∀ᶠ M : ℕ in atTop, c ≤ gmt20NativeUVRadius ((M : ℤ)+k+1) := by
    have hb : (0 : ℝ) < 2^(k+2) := by positivity
    have h := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      hb).eventually_ge_atTop c
    refine h.mono fun M hM => ?_
    unfold gmt20NativeUVRadius
    rw [show (M : ℤ)+k+1+1 = (M : ℤ)+(k+2) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    exact hM
  obtain ⟨z, hz⟩ := packet9UV_projectionV2_nativePinned_tendsto (r := r) hf hu hL hT
    hT₁ hs ε hε hsmall (fun i => decide (w i = 1))
    (fun i => (decide ((v i).1.2 = 1), !(v i).2)) (fun i => (v i).1.1.val) n
  refine ⟨factor*z, ((hz top).const_mul factor).congr' ?_⟩
  filter_upwards [hCount, eventually_ge_atTop (1 : ℕ)] with M hN hM
  simpa only [Bool.not_not] using
    (packet9UV_signedTaylor_eq_pinnedProjection D hL k hs hk hT₁ top M hM hN (htop M)
      w n r u hu (by omega) v hv).symm

end TiltedIsing.Impl.RG.Weak51
