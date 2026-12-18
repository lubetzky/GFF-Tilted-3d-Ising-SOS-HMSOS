-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedPreparation
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedInduction
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedTame
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioVacuum
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioFieldMass
import all TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTestedBound
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import Mathlib.Tactic

/-! # Marked jets of the prepared shells through a prefix at a prescribed ratio sequence -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The marked jets of the prepared shells at every level of a prefix are tame and obey the
partition-sum price recursion, at a prescribed ratio sequence, from the ordinary cap at each
level and the marked jets at level zero along the ordered blocks. -/
theorem packet9SignedShell_markedJets_atPrefix
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ Ac Fc t₀ Γ : ℝ, 1 ≤ Ac ∧ 1 ≤ Fc ∧ 0 < t₀ ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ} (F : Fourier m)
        (z : ℕ → ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L) (H κ t : ℝ) (M₀ : ℕ → ℝ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let w : Window := ⟨D, L, hL, 0⟩
      let U (l : ℕ) (a : Fin m → ℂ) : PreparedCoords w := fun S => (basis _).coord S
        (gmt20NativeShellInput Q c L (z l)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F l L a))
      0 < t → t ≤ t₀ → 16 * Real.sqrt Γ ≤ H → 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ →
      (∀ l ≤ j, ‖z l‖ ≤ 1 / 2) → (∀ l ≤ j, 0 < l → ‖z l‖ ≤ 1 / 201) →
      1 ≤ stagedScale j * L →
      (∀ l ≤ j, stagedOrdinaryNuExt w H κ l (U l 0) ≤ ENNReal.ofReal t) →
      AnalyticAt ℂ (fun (a : Fin m → ℂ) S => (basis _).coord S
        (gmt20SignedUVPotential Q packet7C3UVProfile c packet7Gaussian g F L a)) 0 →
      (∃ V : Set (Fin m → ℂ), (0 : Fin m → ℂ) ∈ V ∧ IsOpen V ∧ ∀ᶠ N : ℤ in atTop, ∀ a ∈ V,
        scalarPart (gmt20SignedUVWeight Q packet7C3UVProfile c packet7Gaussian (g : ℂ) F L N a)
          ≠ 0) →
      (∀ (p : OrderedFinpartition m) (a : Fin p.length),
        stagedSeminormOf w H 0 (iteratedFDeriv ℂ (p.partSize a) (U 0) 0
          (fun q => Pi.single (p.emb a q) (1 : ℂ))) ≤ M₀ (p.partSize a)) →
      ∀ (p : OrderedFinpartition m) (a : Fin p.length),
        iteratedFDeriv ℂ (p.partSize a) (U j) 0 (fun q => Pi.single (p.emb a q) (1 : ℂ))
            ∈ PreparedTame w ∧
          stagedSeminormOf w H j (iteratedFDeriv ℂ (p.partSize a) (U j) 0
            (fun q => Pi.single (p.emb a q) (1 : ℂ))) ≤
          stagedMarkedBound (stagedMarkedPrice Ac Fc) M₀ j (p.partSize a) := by
  classical
  obtain ⟨Ac, Fc, hAc, hFc, hStep⟩ := packet9SignedPreparedStep_jet_le_of_ordinaryCap P
  obtain ⟨Γ₁, t₁, hΓ₁, -, ht₁, hSum⟩ := packet9SignedShell_vacuumLog_summable_atRatio_of_ordinaryCap P
  obtain ⟨Γ₂, t₂, hΓ₂, -, ht₂, hVacNe⟩ := packet9SignedShell_vacuum_ne_zero_atRatio_of_ordinaryCap P
  refine ⟨Ac, Fc, min (min t₁ t₂) (1 / (4 * Ac)), max Γ₁ Γ₂, hAc, hFc,
    lt_min (lt_min ht₁ ht₂) (by positivity), hΓ₁.trans (le_max_left _ _), ?_⟩
  intro i g m F z j L hL H κ t M₀ D Q c w U ht htt hH16 hH20 hκ hz hz' hStage hCap hUV hNZ hBase
  have ht₁' : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂' : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htA : t ≤ 1 / (4 * Ac) := htt.trans (min_le_right _ _)
  have hSmall : 2 * (Ac * t) ≤ 1 / 2 := by
    have hA0 : 0 < Ac := by linarith
    rw [le_div_iff₀ (by positivity)] at htA
    nlinarith
  have hH₁ : 16 * Real.sqrt Γ₁ ≤ H :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) (by norm_num)).trans hH16
  have hH₂ : 16 * Real.sqrt Γ₂ ≤ H :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) (by norm_num)).trans hH16
  have hStageAt (l : ℕ) (hl : l ≤ j) : 1 ≤ stagedScale l * L :=
    hStage.trans (mul_le_mul_of_nonneg_right (by
      unfold stagedScale
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hl)) hL.le)
  have hX (l : ℕ) (hl : l ≤ j) : U l 0 ∈ PreparedTame w :=
    preparedTame_of_stagedOrdinaryNuExt_lt_top w H κ l (U l 0)
      ((hCap l hl).trans_lt ENNReal.ofReal_lt_top)
  have hVacX (l : ℕ) (hl : l ≤ j) : scalarPart (integrate
      ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) L l (z l))
      (packet9ShellOfCoordinates (U l 0))) ≠ 0 :=
    hVacNe i L hL 0 l (z l) (hz l hl) (hStageAt l hl) H κ hH₂ hκ (U l 0) (hX l hl)
      ((hCap l hl).trans (ENNReal.ofReal_le_ofReal ht₂'))
  have hVacAt (l : ℕ) (hl : l ≤ j) : scalarPart (integrate (Q.shellCovariance c L l (z l))
      (gmt20NativeShellInput Q c L (z l)
        (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F l L 0))) ≠ 0 := by
    have h := hVacX l hl
    rwa [show packet9ShellOfCoordinates (U l 0) = _ from ofCoordinates_coord _] at h
  have hAn (l : ℕ) (hl : l ≤ j) : AnalyticAt ℂ (U l) 0 :=
    preparedSignedPrefix_analyticAt w g F z l hUV (fun k hk => hz k (hk.trans hl))
      (fun k hk => hVacAt k (by omega))
  have hTame (l : ℕ) (hl : l ≤ j) :
      ∀ n, 0 < n → ∀ y : Fin n → Fin m → ℂ, iteratedFDeriv ℂ n (U l) 0 y ∈ PreparedTame w := by
    cases l with
    | zero =>
      exact preparedShell_jets_tame_of_even_scalar w (U 0)
        (fun a => gmt20SignedUVPotential Q packet7C3UVProfile c packet7Gaussian g F L a) (z 0)
        (fun a S => rfl) (hAn 0 hl) (fun a => signedUVPotential_even D g hL F a)
        (signedUVPotential_scalar_eventually_zero D g L F hNZ)
    | succ l' =>
      refine preparedShell_jets_tame_of_even_scalar w (U (l' + 1))
        (fun a => gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F (l' + 1) L a)
        (z (l' + 1)) (fun a S => rfl) (hAn _ hl)
        (fun a => signedPotential_even D g hL F z (l' + 1) a) ?_
      refine logNormalized_scalar_eventually_zero w (U (l' + 1))
        (fun a => gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F (l' + 1) L a)
        (z (l' + 1))
        (fun a => partialWick (Q.shellCovariance c L l' (z l'))
          (expTrunc (substitute (gmt20NativeShellInput Q c L (z l')
            (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F l' L a)))))
        (fun a S => rfl) (hAn _ hl) (fun a => rfl) ?_
      have h0 := hX (l' + 1) hl ∅ (Or.inl rfl)
      change (basis _).coord ∅ (gmt20NativeShellInput Q c L (z (l' + 1)) _) = 0 at h0
      change scalarPart _ = 0
      rw [← scalarPart_gmt20NativeShellInput Q c L (z (l' + 1))]
      exact h0
  have hStepAt (k : ℕ) (hk : k < j) (n : ℕ) (hn : 0 < n) (e : Fin n → Fin m) :
      stagedSeminormOf w H (k + 1) (iteratedFDeriv ℂ n (U (k + 1)) 0
          (fun q => Pi.single (e q) (1 : ℂ))) ≤
        ∑ p : OrderedFinpartition n, stagedMarkedPrice Ac Fc p.length *
          ∏ a, stagedSeminormOf w H k (iteratedFDeriv ℂ (p.partSize a) (U k) 0
            (fun q => Pi.single ((e ∘ p.emb a) q) (1 : ℂ))) := by
    have hSumk := hSum i L hL 0 k (z k) (hz k hk.le) (hStageAt k hk.le) H κ hH₁ hκ (U k 0)
      (hX k hk.le) ((hCap k hk.le).trans (ENNReal.ofReal_le_ofReal ht₁'))
    have h := hStep i (z k) (z (k + 1)) k L hL 0 (hz k hk.le) (hStageAt k hk.le)
      (hz' (k + 1) hk (Nat.succ_pos k)) H κ t hH20 hκ ht.le hSmall m (U k) (hAn k hk.le)
      (hX k hk.le) (hTame k hk.le) (hCap k hk.le) (hVacX k hk.le) hSumk n hn
      (fun q => Pi.single (e q) (1 : ℂ))
    have hnext : (fun a : Fin m → ℂ => (fun S => (basis _).coord S
        (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L (z (k + 1))
          (logNormalized (integrate (stagedShellCov w k (z k))
            (packet9ShellOfCoordinates (U k a))))) : PreparedCoords w)) = U (k + 1) := by
      funext a S
      change _ = (basis _).coord S (gmt20NativeShellInput Q c L (z (k + 1)) (logNormalized
        (partialWick (Q.shellCovariance c L k (z k)) (expTrunc (substitute
          (gmt20NativeShellInput Q c L (z k)
            (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F k L a)))))))
      rw [show packet9ShellOfCoordinates (U k a) = _ from ofCoordinates_coord _]
      rfl
    rw [hnext] at h
    exact h
  have hFinal := stagedMarkedBound_induction (stagedMarkedPrice Ac Fc)
    (stagedMarkedPrice_nonneg (by linarith) (by linarith)) M₀
    (fun k n e => stagedSeminormOf w H k (iteratedFDeriv ℂ n (U k) 0
      (fun q => Pi.single (e q) (1 : ℂ)))) (fun _ _ _ => apply_nonneg _ _) j
    (stagedMarkedBase_of_blocks _ M₀ hBase) (fun k hk n hn e _ => hStepAt k hk n hn e)
  intro p a
  exact ⟨hTame j le_rfl _ (p.partSize_pos a) _,
    hFinal j le_rfl _ (p.partSize_pos a) (p.emb a) (p.emb_strictMono a)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
