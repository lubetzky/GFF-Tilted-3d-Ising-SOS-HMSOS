-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedChecklist
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialLocalEstimate
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialWindow
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialProfileLimit

/-! # Eventual stage-zero bounds on the native windows -/

public section

open Filter MeasureTheory Metric
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun Packet7R1

/-- A uniform seed price and full-period profile bounds feed the exact
stage-zero checklist at a fixed chart and coupling. The cutoff is exhausted
after fixing the period on the native Fourier mask. -/
theorem packet9StagedInitialJetEstimates_of_seedPrice_and_fullProfileBounds
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (H κ ρ d : ℝ) (hH : 0 ≤ H) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hHρ : H ≤ ρ) (hd : 1 ≤ d)
    (γ σ A P₁ : ℝ≥0∞) (hσ : σ ≠ 0) (hσt : σ ≠ ⊤) (hA : A < ⊤) (hP₁ : P₁ < ⊤)
    (Psup : ℝ)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R) :
    let P := packet7C3Parameters D
    let s := packet7InitialRadius D / 2
    let hs := packet7InitialRadius_half_pos D
    ‖(g : ℂ) / P.discriminant‖ₑ ≤ γ →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      ‖(1 + zAt ⟨D,L,hL,M⟩ g 0)⁻¹‖ ≤ d ∧
      ∀ u ∈ closedBall (0 : ℂ) R,
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian u L M) ≠ 0) →
    (∀ {T : ℝ} [Fact (0 < T)] (hT : 0 < T), 1 ≤ T → ∀ top N,
      referenceUV_uvJointMass γ σ (nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ ((8*ρ)*d)) ≤ A) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let T := s*L
      letI : Fact (0 < T) := ⟨mul_pos hs hL⟩
      ∀ i b, let f := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i b))
             let Z (x : ReferenceUVSquareTorus T) := ∑' q, f q * referenceUV_densityPhase T (-q) x
             (∫⁻ x, ‖Z x‖ₑ) ≤ P₁ ∧ ∀ x, ‖Z x‖ ≤ Psup) →
    ∃ B : ℕ → ℝ, Packet9StagedInitialJetEstimates D g J H B := by
  classical
  intro P s hs hSmall hVac hPrice hProfiles
  let unit (ω : ℤˣ) := ((s : ℂ) * P.sqrtDisc * packet9InitialDensity D g ω)⁻¹
  let cal (n : ℕ) (ω : Fin n → ℤˣ) := ‖(n.factorial : ℂ) * ∏ i, unit (ω i)‖ₑ
  let K (n : ℕ) := ∑ ω, cal n ω
  let e (n f : ℕ) : ℝ≥0∞ := ((8 : ℝ≥0∞)⁻¹)^f * (K n * ((σ^n)⁻¹ * A))
  let G (n : ℕ) := (P₁+1) * (ENNReal.ofReal (Psup+1))^(n-1)
  refine ⟨fun n => (G n * ∑' p : StagedInitialWordIndex n, e n p.1.val).toReal, ?_⟩
  obtain ⟨k,hk,top,hWindows⟩ := packet9StageZero_eventually_nativeTop D
  filter_upwards [hWindows, hVac, hProfiles] with L hLwin hLvac hLprof hL
  let T := s*L
  let hT := mul_pos hs hL
  letI : Fact (0 < T) := ⟨hT⟩
  obtain ⟨hSide,hWin⟩ := hLwin hL
  let F (i : Fin m) (b : Bool) (M : ℕ) := packet7C3WardSpatialProfile T
    (packet7C3WardTransferSet L M)
    (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i b)))
  have hP (ib : Fin m × Bool) : ∀ᶠ M : ℕ in atTop,
      (∫⁻ x, ‖F ib.1 ib.2 M x‖ₑ) ≤ P₁+1 ∧ ∀ x, ‖F ib.1 ib.2 M x‖ ≤ Psup+1 := by
    obtain ⟨h₁,h₂⟩ := hLprof hL ib.1 ib.2
    exact packet9StageZero_spatialProfile_eventually_bounded_of_fullProfile D hL
      (J ib.1 ib.2) P₁ Psup h₁ h₂
  filter_upwards [hWin, hLvac hL, Filter.eventually_all.2 hP] with M hMwin hMvac hMP
  intro w n hn a
  obtain ⟨hStop,hN,N,hN₁,hCut,hTop⟩ := hMwin
  cases n with
  | zero => omega
  | succ n =>
    have hCal (ω : Fin (n+1) → ℤˣ) : cal (n+1) ω ≤ K (n+1) :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
    have hK : K (n+1) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
    have hB : G (n+1) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hP₁, ENNReal.one_lt_top⟩)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    refine packet9PreparedStageZeroJetMass_le_of_seedPrice_and_profileBounds w g a J hStop
      hR hg hN hMvac.2 k hk top N hCut hTop hN₁ hSide H κ ρ d hH hκ hρ hHρ hd
      hMvac.1 γ σ (K (n+1)) A (G (n+1)) hσ hσt hK hA hB (fun _ => Psup+1)
      hSmall hCal (hPrice hT hSide top N) ?_ ?_
    · intro ω i x
      exact (hMP (a i, decide (ω i = 1))).2 x
    · intro ω
      simp only [G, Nat.add_sub_cancel, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul' (hMP (a 0, decide (ω 0 = 1))).1 le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
