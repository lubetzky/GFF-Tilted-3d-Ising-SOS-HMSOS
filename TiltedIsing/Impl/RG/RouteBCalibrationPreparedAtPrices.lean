-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationHigherPrepared
public import TiltedIsing.Impl.RG.DensityShortLagUniformUnitPrices
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory

/-! # Higher prepared sectors at the uniform physical Item 5 prices -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference.Packet7R1

/-- The uniform Item 5 prices used for the pair estimate also control
each longer prepared sector. Only the mass bound depends on the order. -/
theorem packet9RouteB_higherPrepared_at_uniformItem5Prices
    {c₁ cΓ κ₀ ρ Cend Cz Cs Ujet : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ₀ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (hUjet : 0 ≤ Ujet) :
    let H := packet8RouteBItem5CostAndFiniteUnitAt_withDegree_of_uniformUnitJet
      h₁ hΓ hκ₀ hρ hE hz hs hUjet
    let k := H.choose
    let b := H.choose_spec.choose_spec.choose_spec.choose
    let ε := H.choose_spec.choose_spec.choose_spec.choose_spec.choose
    0 < k ∧ 0 < ε ∧ 1 ≤ b ∧
      ∃ κVac bVac : ℝ, 0 < κVac ∧ 8 * Real.sqrt cΓ ≤ bVac ∧
      ∀ AD : AdaptedInfraredCutoffData,
      let D := physicalKernelChart AD false
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Ujet →
      ∀ (P : Item5PrescribedExpansion D) {δ : ℝ} {j : ℕ},
        0 ≤ δ → δ ≤ ε → P.Admissible k (2 * b) ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        ‖(1 + (P.history j).2)⁻¹‖ ≤ 2 →
        ∀ m : ℕ, 0 < m → ∃ C : ENNReal, C < ⊤ ∧
          let s := infraredScale D.shell j
          Env (fun u (a : Item5RelativeSourceSlot m) =>
            let p := a.atAnchor u
            a.weight κVac bVac s s u *
              ‖P.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C := by
  intro H k b ε
  let rate := H.choose_spec.choose
  let τ := H.choose_spec.choose_spec.choose
  obtain ⟨B₀, CU, hε, _, hb, hB₀, _, hRate, hRateCap, hτ, hWide, hLine, hDegree, hVac, hProduce⟩ :=
    H.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hk : 0 < k := by linarith only [hRate, hτ, hWide]
  refine ⟨hk, hε, hb, rate, b / 2, hRate, hVac, ?_⟩
  intro AD D hJet P δ j hδ hδε hP hInv m hm
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  have hPred := (hProduce AD hJet).2.2.1
  have hDiff := self_differenceBudget P k (2 * b) ρ c₁ cΓ 1 0 j
  have hLimits := physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose_spec.2
    AD P P hRate hRateCap hτ hWide hLine hb hB₀ h₁ hΓ zero_le_one
    hρ hs.le hδ hδε (le_refl 0) hDegree hP hP hDiff
    (fun m => by
      obtain ⟨E, ET, S, ST, hS, hST, h⟩ := hPred m
      exact ⟨E, ET, S, ST, hS, hST, h⟩)
  obtain ⟨E, ET, S, ST, _, _, h⟩ := hPred m
  exact ⟨ENNReal.ofReal S, ENNReal.ofReal_lt_top,
    P.higherSourcePrepared_env_of_commonPredecessor hm hValid hτ (zero_le_one.trans hb)
      hδ hδε hP hDiff h le_rfl hInv (hLimits.1 j (Nat.le_succ j)).2⟩

end TiltedIsing.Impl.RG.Weak51
