-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualShell
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerLimit
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedPrefix
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPrefixBudget
import Mathlib.Tactic

/-! # Fixed-scale reduction to the anchored readout

The centered readout of the actual potential has the same limiting
jet as the anchored branch of the signed shell logarithm. This is the
finite-volume readout transfer, using GMT20 Appendix B.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- Existence of the limits of the actual anchored shell readouts gives
the next local limit. The radius for the transfer is uniform in the
step; the proof uses only local data through the incoming scale. -/
theorem taylorActualLocalValuesConverge_succ_of_anchoredLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ r : LocalValues,
        let F L := P.taylorActualAnchoredShellReadout c0 t L (limitGridSize c0 L) k
        (∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w))) →
        (∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w))) →
        Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic) →
        (LocalValuesConverge c0 (P.pureLocalPotential c0 t (k+1)) ∧
          limitLocalValues c0 (P.pureLocalPotential c0 t (k+1)) = r) ∧
        ‖P.scalarRatio r‖ ≤ 1/96 := by
  obtain ⟨_,_,aShell,_,_,haShell,hshell⟩ := P.taylorActualPrefix_shell_le_of_earlierLocalLimits c0 hc
  obtain ⟨κmax,hκmax,hpref⟩ := P.taylorActualRawPrefix_represents_of_earlierLocalLimits c0 hc
  let κ := κmax/2
  have hκ : κ ∈ Set.Ioc 0 κmax := ⟨half_pos hκmax,by dsimp [κ]; linarith⟩
  obtain ⟨ρ,hρ,hpref⟩ := hpref κ hκ
  obtain ⟨ε,D,hε,hD,hpref⟩ := hpref ρ le_rfl
  let a := min aShell (ε/2)
  have ha : 0 < a := lt_min haShell (half_pos hε)
  have haε : a < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨a,ha,?_⟩
  intro t ht k hlim r F hν hg h4
  have hsplit := hshell t (ht.trans (min_le_left _ _)) k hlim
  have hfinite : ∀ᶠ L : ℝ in atTop, ‖((F L).grad 1).2‖ ≤ P.sqrtDisc / 96 :=
    hsplit.mono fun _ hs => hs.2.1
  have htend := (continuous_snd.tendsto (r.grad 1)).comp (hg 1)
  have hnorm := le_of_tendsto htend.norm hfinite
  have hr : ‖P.scalarRatio r‖ ≤ 1/96 := by
    rw [scalarRatio,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg P.sqrtDisc_pos.le]
    apply (div_le_iff₀ P.sqrtDisc_pos).mpr
    linarith
  refine ⟨?_,hr⟩
  have hp := hpref a ⟨ha,haε⟩ t ht (k+1) (fun j hj => hlim j (Nat.le_of_lt_succ hj))
  refine localValuesConverge_of_anchored_taylorActivity c0 hc (k+1) _ F r hκ.1.le hρ
    (δ := D*a^2) (by positivity) ?_ hν hg h4
  filter_upwards [hsplit, hp] with L hs hp
  let N := limitGridSize c0 L
  let I := P.taylorActualRawPrefix c0 t L N (k+1)
  obtain ⟨_,_,hI,_,_,hbound⟩ := hp.2 (k+1) le_rfl
  refine ⟨N,limitGridSize_pos c0 L,I,hs.1,?_,?_⟩
  · exact orderedTaylorPrefixAtVolume_activity (κ := κ) (ρ := ρ)
      (δ := D*a^2) (k := k+1) I hbound
  · exact fun S h => (hI S h).2.2

/-- Anchored limits close the finite-volume construction by scale induction.
The slope estimate supplies the next small ratio, and the earlier limits
and ratios in the anchored step come from the induction hypothesis. -/
theorem pureLocalConstruction_of_anchoredLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hanchored : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∃ r : LocalValues,
        let F L := P.taylorActualAnchoredShellReadout c0 t L (limitGridSize c0 L) k
        (∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w))) ∧
        (∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w))) ∧
        Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic)) :
    P.PureLocalConstruction c0 := by
  obtain ⟨a,ha,hstep⟩ := P.taylorActualLocalValuesConverge_succ_of_anchoredLimits c0 hc
  refine P.pureLocalConstruction_of_localLimits_and_smallRatios c0 hc
    (ε₀ := min a₀ a) (lt_min ha₀ ha) ?_
  intro t ht j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      obtain ⟨hconv,hzero⟩ := P.pureLocalConstruction_clauses_zero c0 t
      exact ⟨hconv, by rw [hzero, norm_zero]; norm_num⟩
    | succ k =>
      have hprior j hj := ih j (Nat.lt_succ_of_le hj)
      obtain ⟨r,hν,hg,h4⟩ :=
        hanchored t (ht.trans_le (min_le_left _ _)) k hprior
      obtain ⟨⟨hconv,he⟩,hsmall⟩ :=
        hstep t (ht.le.trans (min_le_right _ _)) k hprior r hν hg h4
      exact ⟨hconv, by simpa only [pureLocalScalarRatio, he] using hsmall⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
