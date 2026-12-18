-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagUniformUnitReserve
public import TiltedIsing.Impl.RG.RouteBUniformItem5Cost
public import TiltedIsing.Impl.RG.RouteBItem5DegreeScaleCap

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationProjection
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

public section

open Classical Filter
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference.Packet7R1

/-- The Item 5 cost, finite unit bound, and its exhaustion reserve share the same degree. -/
theorem packet8RouteBItem5CostAndFiniteUnitAt_withDegree_of_uniformUnitJet
    {c₁ cΓ κ₀ ρ Cend Cz Cs Ujet : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ₀ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (hUjet : 0 ≤ Ujet) :
    ∃ k κ τ b ε B₀ C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ b ∧ 1 ≤ B₀ ∧ 0 ≤ C ∧
      0 < κ ∧ κ ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose ∧
      0 ≤ τ ∧ κ + 12 * τ ≤ k ∧ (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ k ∧
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 ∧ 8 * Real.sqrt cΓ ≤ b / 2 ∧
      ∀ AD : AdaptedInfraredCutoffData,
      let D := physicalKernelChart AD false
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Ujet →
      Packet8RouteBItem5CostAt D c₁ cΓ κ₀ ρ Cend Cz Cs k (2 * b) ε ∧
      Item5FiniteUnitBound D k ρ Cend Cz Cs c₁ cΓ 1 κ τ b (2 * b) ε C ∧
      (∀ m : ℕ, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds D k ρ Cend Cz Cs c₁ cΓ 1 κ τ b ε B₀ m E ET S ST) ∧
      ∀ (P : Item5PrescribedExpansion D) {δ : ℝ} {j : ℕ},
        0 ≤ δ → δ ≤ ε → P.Admissible k (2 * b) ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        ‖(1 + (P.history j).2)⁻¹‖ ≤ 2 →
        ∃ C : ENNReal, C < ⊤ ∧
          let s := infraredScale D.shell j
          Env (fun u (a : Item5RelativeSourceSlot 1) =>
            let p := a.atAnchor u
            a.weight κ (b / 2) s s u *
              ‖P.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C := by
  let H := physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors
  let cap := H.choose
  obtain ⟨hcap, exhaust⟩ := H.choose_spec
  let k := min κ₀ (12 * cap)
  have hk : 0 < k := lt_min hκ₀ (by positivity)
  have hℓ₀ : (0 : ℝ) < 1 / 192 := by norm_num
  obtain ⟨rate, τ, degree, ε, B₀, Cunit, hrate, hτ, hspace, hb₈, hε, hB₀, hdegree, hCunit, reserve⟩ :=
    physical_sourceRemainder_commonPredecessors_with_uniform_unit_of_admissible
      h₁ hΓ hz zero_le_one hρ hE.le hs.le hk hℓ₀ le_rfl hUjet
  have hRateCap : rate ≤ cap := by linarith only [hspace, hτ.le, min_le_right κ₀ (12 * cap)]
  have hWide : rate + 12 * τ ≤ k := by linarith only [hspace, hrate.le]
  have hLine : (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ k := by
    have hroot : Real.sqrt (Real.sqrt 2) ≤ (2 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
    exact (mul_le_mul_of_nonneg_left hroot (add_nonneg hrate.le hτ.le)).trans
      (by linarith only [hspace, hrate.le, hτ.le])
  have hb₀ : 1 ≤ degree := (by norm_num : (1 : ℝ) ≤ 8).trans hb₈
  let κ := rate / 12
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let lam := c₁ / cΓ
  have hlam : 0 < lam := div_pos h₁ hΓ
  let ε₀ := min ε (min 1 (1 / lam))
  have hε₀ : 0 < ε₀ := lt_min hε (lt_min one_pos (by positivity))
  have hVac : 8 * Real.sqrt cΓ ≤ degree / 2 := by
    have hd := (div_le_iff₀ (zero_lt_one.trans_le hb₀)).mp ((mul_div_assoc 4 _ _).trans_le hdegree)
    linarith only [hd, hb₀]
  refine ⟨k, rate, τ, degree, ε₀, B₀, Cunit, hε₀,
    (min_le_right ..).trans (min_le_left ..), hb₀, hB₀, hCunit, hrate,
    hRateCap, hτ.le, hWide, hLine, hdegree, hVac, ?_⟩
  intro AD D hJet
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  obtain ⟨hUnit, hPred⟩ := reserve AD hJet
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, read⟩ := weightedFiniteReadouts_le_of_commonPredecessors D h₁ hΓ
      zero_le_one hρ hE.le hs.le hℓ₀ le_rfl hrate hτ hspace hb₈ hB₀ hdegree hUnit hPred 1
    let κOut := κ / Real.sqrt 2
    let bOut := degree / (2 : ℝ) ^ (5 / 2 : ℝ)
    have hκOut : 0 < κOut := div_pos hκ (by positivity)
    have hκeq : Real.sqrt 2 * κOut = κ := by dsimp [κOut]; field_simp
    have hbeq : (2 : ℝ) ^ (5 / 2 : ℝ) * bOut = degree := by dsimp [bOut]; field_simp
    refine ⟨hk, min_le_left .., by linarith only [hb₀], κOut / 2, C, half_pos hκOut, hC, ?_⟩
    intro X Y δ K hδ hδε₀ _ j hX hY hXY
    have hδε : δ ≤ ε := hδε₀.trans (min_le_left ..)
    have hδ₁ : δ ≤ 1 := hδε₀.trans ((min_le_right ..).trans (min_le_left ..))
    have hδLam : lam * δ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hlam).mp (hδε₀.trans ((min_le_right ..).trans (min_le_right ..)))
    have hDegreeWide : 4 * (Real.sqrt cΓ / (2 * degree)) ≤ 1 / 2 := by
      refine le_trans ?_ (hdegree.trans (by norm_num))
      have hh : degree ≤ 2 * degree := by linarith only [hb₀]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hb₀) hh) (by norm_num)
    let a : ℕ → ℝ := fun t => K * decay (1 / 32) ^ t
    have hweighted : X.WeightedMarkedBounds Y κ k degree (2 * degree) τ C 0 2 j K a := by
      intro F path
      have noTags (Z : Item5PrescribedExpansion D) :
          Z.OrdinaryEndpointBudget k (2 * degree) j ∅ 1 := by simp [OrdinaryEndpointBudget]
      refine ⟨?_, ?_⟩
      · exact read X Y j F ∅ false hδ hδε zero_le_one le_rfl zero_le_one hX hY hXY
          (noTags X) (noTags Y) (fun _ _ => True) path (fun _ _ _ h => (Bool.false_ne_true h).elim)
      · intro tags q hq hXT hYT
        exact read X Y j F tags true hδ hδε hq le_rfl zero_le_one hX hY hXY hXT hYT
          (fun o i => ∃ l ∈ (Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o).ordinaryEndpoints i,
            l ∈ tags) path (fun _ _ hi _ => hi)
    have hF := X.finiteMarkedBounds_of_weighted Y hValid κ k degree (2 * degree) τ C 0 2 j K a hweighted
    have hSide (Z : Item5PrescribedExpansion D)
        (hZ : Z.Admissible k (2 * degree) ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) (e : PosWord) :
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite Z.toPrimitive F.1 F.2 j (.scalar e))
          Item5Cutoff.exhaustion (𝓝 (Item5Observation.production Z.toPrimitive j (.scalar e))) := by
      have h := exhaust AD Z Z hrate hRateCap hτ.le hWide hLine hb₀ hB₀ h₁ hΓ zero_le_one
        hρ hs.le hδ hδε (le_refl 0) hdegree hZ hZ
        (self_differenceBudget Z k (2 * degree) ρ c₁ cΓ 1 0 j)
        (fun m => by
          obtain ⟨E, ET, _, _, S, ST, hS, hST, pred⟩ := hPred m
          exact ⟨E, ET, S, ST, hS, hST, pred⟩)
      suffices ∃ L : ENNReal, L < ⊤ ∧ ∀ F : Item5Cutoff,
          (Z.toPrimitive.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ L by
        obtain ⟨L, hL, hMass⟩ := this
        exact h.2.2.1 j le_rfl e L hL hMass
      by_cases hj : j = 0
      · subst j
        exact Z.exists_vacuumCutoffMass_zero_le_of_admissible hValid e hZ
          (by linarith only [hb₀]) hρ hδ hδ₁ hδLam hDegreeWide
      · exact h.2.2.2 j le_rfl hj e
    have ho := scalarObservationBound_of_finiteMarkedBounds_and_limits X Y hValid κ degree C j K a
      (zero_le_one.trans hb₀) hF (fun e => (hSide Y hY e).sub (hSide X hX e))
    let U := item5Difference (Y.connectedOutput j) (X.connectedOutput j)
    have hscale (l) : 0 < infraredScale D.shell l :=
      div_pos D.shell.dStar.property (by positivity)
    refine (p180CountCost_le_of_item5 U (b := bOut) hκOut.le (hscale j)).trans ?_
    have hc := item5JointSectorMass_double_le U κOut bOut _ (by dsimp [bOut]; positivity) (hscale (j + 1)) 0 1
    rw [show 2 * infraredScale D.shell (j + 1) = infraredScale D.shell j by
      rw [infraredScale_succ]; ring] at hc
    norm_num only [Nat.cast_add, Nat.cast_one, one_add_one_eq_two, sub_self,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hc
    rw [hκeq, hbeq] at hc
    refine hc.trans (ho.trans_eq ?_)
    congr 1
    simp only [a, activities, Packet3.memory, decay_pow, tsub_zero, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intros
      ring
  · intro P Q k e v w J F tags δ q η aIn a hτ' hWide' hLine' hb' hδ hδε hq
      hP hQ hDiff hPT hQT
    exact hUnit P Q k e v w J F tags hτ' hWide' hLine' hb' hδ
      (hδε.trans (min_le_left ..)) hq hP hQ hDiff hPT hQT
  · intro m
    obtain ⟨E, ET, hE, hET, S, ST, hS, hST, h⟩ := hPred m
    refine ⟨E, ET, S, ST, hS, hST, ?_⟩
    intro P Q J F tags δ q η aIn a hδ hδε hq hη hP hQ hDiff hPT hQT
    exact h P Q J F tags hδ (hδε.trans (min_le_left ..)) hq hη hP hQ hDiff hPT hQT
  · intro P δ j hδ hδε hP hInv
    have hδε' : δ ≤ ε := hδε.trans (min_le_left ..)
    have hDiff := self_differenceBudget P k (2 * degree) ρ c₁ cΓ 1 0 j
    have hLimits := exhaust AD P P hrate hRateCap hτ.le hWide hLine hb₀ hB₀ h₁ hΓ zero_le_one
      hρ hs.le hδ hδε' (le_refl 0) hdegree hP hP hDiff
      (fun m => by
        obtain ⟨E, ET, _, _, S, ST, hS, hST, h⟩ := hPred m
        exact ⟨E, ET, S, ST, hS, hST, h⟩)
    obtain ⟨E, ET, _, _, S, ST, _, _, h⟩ := hPred 1
    exact ⟨ENNReal.ofReal S, ENNReal.ofReal_lt_top,
      P.twoSourcePrepared_env_of_commonPredecessor hValid hτ.le (zero_le_one.trans hb₀)
        hδ hδε' hP hDiff h le_rfl hInv (hLimits.1 j (Nat.le_succ j)).2⟩

end TiltedIsing.Impl.RG.Weak51
