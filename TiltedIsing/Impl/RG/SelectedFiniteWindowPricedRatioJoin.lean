-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticSeries
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionStepRatioRun

/-! # Small cut prices for the joint kinetic successor -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem groupedKinetic_sum_norm_le_of_smallPrice
    {I : Type*} {Δ : ℝ} (hΔ : 0 ≤ Δ) (v : I → ℂ) (E : I → ℝ≥0∞)
    (hSmall : (∑' p, E p) ≤ ENNReal.ofReal (Δ / 201))
    (hBound : ∀ p, ‖v p‖ₑ ≤ E p) :
    ‖∑' p, v p‖ ≤ Δ / 201 := by
  have h := (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hBound)).trans hSmall
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- The fixed-window successor takes the auxiliary period limit under the
small price and supplies its own outgoing guard. The same bound works
at every depth, including the last ordinary shell of a stopped window. -/
theorem finiteWindow_auxiliaryKinetic_succ_of_smallGroupedCutPrice
    (w : Window) (g : ℝ) (j : ℕ)
    (read : ℝ → (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
    (hSmall : (∑' p, E p) ≤ ENNReal.ofReal ((packet7C3Parameters w.D).sqrtDisc / 201))
    (hRead : ∀ᶠ B : ℝ in atTop, HasSum (read B) (nativeKineticTestTwo (packet7InitialRadius w.D)
      B (ordinary w g (j+1) B)))
    (hPrice : ∀ᶠ B : ℝ in atTop, ∀ p, ‖read B p‖ₑ ≤ E p)
    (hLim : ∀ p, Tendsto (fun B => read B p) atTop (𝓝 (v p))) :
    Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop (𝓝 (∑' p, v p)) ∧
      ‖zAt w g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt w g (j+1))⁻¹‖ ≤ 201/200 := by
  have hE : (∑' p, E p) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSmall
  have hValue := (tendsto_tsum_of_enorm_le_envelope read v E hE hPrice hLim).congr'
    (hRead.mono fun _ h => h.tsum_eq)
  have hBound (p) : ‖v p‖ₑ ≤ E p :=
    le_of_tendsto (hLim p).enorm (hPrice.mono fun _ h => h p)
  have hNorm := groupedKinetic_sum_norm_le_of_smallPrice
    (packet7C3Parameters w.D).sqrtDisc_pos.le v E hSmall hBound
  exact ⟨hValue, finiteWindow_zAt_succ_guard_of_kinetic_limit w g j hValue hNorm⟩

/-- One small cut price gives the outgoing guard at each physical window
and along both subsequent limits. The price cap is independent of depth
and applies to the undivided kinetic stencil. -/
theorem finiteWindow_zAt_succ_iterated_of_smallGroupedKineticPrice
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (A : {L : ℝ // 0 < L} → ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (B : {L : ℝ // 0 < L} → (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
    (hSmall : (∑' p, E p) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201))
    (hNative : nativeStepRatio D (g : ℂ) (j+1) =
      -(∑' p, v p) / ((packet7C3Parameters D).sqrtDisc : ℂ)) :
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := comap Subtype.val atTop
    let w (L : Side) (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
    let c := packet7InitialRadius D
    (∀ᶠ L in l, ∀ᶠ N in atTop,
        Tendsto (fun T : ℝ => nativeKineticTestTwo c T (ordinary (w L N) g (j+1) T))
          atTop (𝓝 (∑' p, A L N p))) →
    (∀ᶠ L in l, ∀ᶠ N in atTop, ∀ p, ‖A L N p‖ₑ ≤ E p) →
    (∀ᶠ L in l, ∀ p, Tendsto (fun N => A L N p) atTop (𝓝 (B L p))) →
    (∀ p, Tendsto (fun L => B L p) l (𝓝 (v p))) →
    let Z (L : Side) : ℂ := -(∑' p, B L p) / ((packet7C3Parameters D).sqrtDisc : ℂ)
    (∀ᶠ L in l, Tendsto (fun N => zAt (w L N) g (j+1)) atTop (𝓝 (Z L))) ∧
      Tendsto Z l (𝓝 (nativeStepRatio D (g : ℂ) (j+1))) ∧
      (∀ᶠ L in l, ∀ᶠ N in atTop,
        ‖zAt (w L N) g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt (w L N) g (j+1))⁻¹‖ ≤ 201/200) ∧
      ‖nativeStepRatio D (g : ℂ) (j+1)‖ ≤ 1/201 ∧
        ‖(1 + nativeStepRatio D (g : ℂ) (j+1))⁻¹‖ ≤ 201/200 := by
  intro Side l w c hAux hBound hCut hPeriod Z
  have hE : (∑' p, E p) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSmall
  have : l.NeBot := comap_val_atTop_neBot
  let Δ : ℂ := ((packet7C3Parameters D).sqrtDisc : ℂ)
  have hRatio : ∀ᶠ L in l, ∀ᶠ N in atTop,
      zAt (w L N) g (j+1) = -(∑' p, A L N p) / Δ :=
    hAux.mono fun _ hL => hL.mono fun _ hN => finiteWindow_zAt_succ_eq_of_tendsto_kinetic _ _ _ hN
  have hB : ∀ᶠ L in l, ∀ p, ‖B L p‖ₑ ≤ E p := by
    filter_upwards [hCut,hBound] with L hC hL p
    exact le_of_tendsto (hC p).enorm (hL.mono fun _ h => h p)
  have hInner : ∀ᶠ L in l, Tendsto (fun N => zAt (w L N) g (j+1)) atTop (𝓝 (Z L)) := by
    filter_upwards [hRatio,hCut,hBound] with L hL hC hBnd
    exact ((tendsto_tsum_of_enorm_le_envelope (A L) (B L) E hE hBnd hC).neg.div_const Δ).congr'
      (hL.mono fun _ h => h.symm)
  have hOuter : Tendsto Z l (𝓝 (nativeStepRatio D (g : ℂ) (j+1))) := by
    rw [hNative]
    exact (tendsto_tsum_of_enorm_le_envelope B v E hE hB hPeriod).neg.div_const Δ
  have hGuard : ∀ᶠ L in l, ∀ᶠ N in atTop,
      ‖zAt (w L N) g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt (w L N) g (j+1))⁻¹‖ ≤ 201/200 := by
    filter_upwards [hAux, hBound] with L hL hPrice
    filter_upwards [hL, hPrice] with N hLimit hN
    exact finiteWindow_zAt_succ_guard_of_kinetic_limit (w L N) g j hLimit
      (groupedKinetic_sum_norm_le_of_smallPrice
        (packet7C3Parameters D).sqrtDisc_pos.le _ E hSmall hN)
  have hZ : ∀ᶠ L in l, ‖Z L‖ ≤ 1/201 := by
    filter_upwards [hInner, hGuard] with L hL hg
    exact le_of_tendsto hL.norm (hg.mono fun _ h => h.1)
  have hz : ‖nativeStepRatio D (g : ℂ) (j+1)‖ ≤ 1/201 :=
    le_of_tendsto hOuter.norm hZ
  exact ⟨hInner, hOuter, hGuard, hz,
    norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
