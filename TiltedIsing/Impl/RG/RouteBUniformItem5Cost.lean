-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget
public import TiltedIsing.Impl.RG.RouteBUniformItem5FiniteReserve
public import TiltedIsing.Impl.RG.RouteBUniformItem5FiniteReadouts
public import TiltedIsing.Impl.RG.RouteBUniformItem5ScalarExhaustion
public import TiltedIsing.Impl.RG.RouteBReferenceTwoSourcePredecessors

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationProjection
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # A common Item 5 threshold for the order-two Route B cost -/

public section

open Classical Filter
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- A comparison of the scalar production sector needs the scalar cutoff
limits and the finite scalar bound. -/
theorem scalarObservationBound_of_finiteMarkedBounds_and_limits {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (κ b C : ℝ) (j : ℕ) (aIn : ℝ) (a : ℕ → ℝ) (hb : 0 ≤ b)
    (hfinite : X.FiniteMarkedBounds Y hValid κ b C 0 2 j aIn a)
    (hlimit : ∀ e, Tendsto
      (fun F : Item5Cutoff => Item5Observation.finite Y.toPrimitive F.1 F.2 j (.scalar e) -
        Item5Observation.finite X.toPrimitive F.1 F.2 j (.scalar e))
      Item5Cutoff.exhaustion
      (𝓝 (Item5Observation.production Y.toPrimitive j (.scalar e) -
        Item5Observation.production X.toPrimitive j (.scalar e)))) :
    jointSectorMass (item5Difference (Y.connectedOutput j) (X.connectedOutput j))
      κ b (infraredScale D.shell (j + 1)) 0 1 ≤
      ENNReal.ofReal (C * activities j (1 / 4) aIn a) := by
  let S (F : Item5Cutoff) (o : Item5Observation) :=
    Item5Observation.finite Y.toPrimitive F.1 F.2 j o -
      Item5Observation.finite X.toPrimitive F.1 F.2 j o
  let P (o : Item5Observation) :=
    Item5Observation.production Y.toPrimitive j o - Item5Observation.production X.toPrimitive j o
  let M (F : Item5Cutoff) (o : Item5Observation) :=
    (Item5Observation.expandChronological X.toPrimitive Y.toPrimitive F.1 F.2 hValid j o).mass
  have hnorm (F : Item5Cutoff) (o : Item5Observation) : ‖S F o‖ ≤ M F o := by
    unfold S M
    rw [← Item5Observation.value_expandChronological X.toPrimitive Y.toPrimitive F.1 F.2 hValid j o]
    exact norm_sum_le _ _
  have hMF (F : Item5Cutoff) :
      jointSectorMass (Item5Observation.kernel (S F) 0) κ b
          (infraredScale D.shell (j + 1)) 0 1 ≤
        jointSectorMass (Item5Observation.finiteMassKernel X.toPrimitive Y.toPrimitive F.1 F.2 hValid j 0)
          κ b (infraredScale D.shell (j + 1)) 0 1 := by
    apply Item5Observation.jointSectorMass_le_of_entry_norm_le _ _ _ _ _ hb
      (div_pos D.shell.dStar.property (by positivity)).le
    apply Item5Observation.kernel_norm_mono
    intro o
    rw [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (hnorm F o))]
    exact hnorm F o
  have hP (e : SourceWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun F => Item5Observation.kernel (S F) 0 e n l x)
        Item5Cutoff.exhaustion (𝓝 (Item5Observation.kernel P 0 e n l x)) := by
    cases e with
    | nil => exact tendsto_const_nhds
    | cons e es =>
      by_cases hn : n = 0
      · subst n
        exact hlimit (e, es)
      · simpa [Item5Observation.kernel, sourceRGRawSector, hn] using
          (tendsto_const_nhds : Tendsto (fun _ : Item5Cutoff => (0 : ℂ))
            Item5Cutoff.exhaustion (𝓝 0))
  have hScalar :
      jointSectorMass (Item5Observation.kernel P 0) κ b (infraredScale D.shell (j + 1)) 0 1 =
        jointSectorMass (item5Difference (Y.connectedOutput j) (X.connectedOutput j))
          κ b (infraredScale D.shell (j + 1)) 0 1 := by
    unfold jointSectorMass
    congr 1
  rw [← hScalar]
  apply item5_jointSectorMass_le_of_pointwise_limit _ _ _ _ _ _ _ _ hP
  intro F
  refine (hMF F).trans ?_
  simpa only [Nat.reduceSub, zero_mul, mul_zero, Real.rpow_zero, mul_one, one_mul]
    using (hfinite F.1 F.2).1

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference.Packet7R1

/-- Retain the two-source predecessor mass from the same uniform prices
and smallness threshold that produce the Item 5 difference cost. -/
theorem packet8RouteBItem5CostAndTwoSourceMassAt_of_uniformUnitJet
    {c₁ cΓ κ₀ ρ Cend Cz Cs Ujet : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ₀ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (hUjet : 0 ≤ Ujet) :
    ∃ k b ε κVac bVac : ℝ, 0 < ε ∧ 0 < κVac ∧ 8 * Real.sqrt cΓ ≤ bVac ∧ ∀ AD : AdaptedInfraredCutoffData,
      let D := physicalKernelChart AD false
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Ujet →
      Packet8RouteBItem5CostAt D c₁ cΓ κ₀ ρ Cend Cz Cs k b ε ∧
      ∀ (P : Item5PrescribedExpansion D) {δ : ℝ} {j : ℕ},
        0 ≤ δ → δ ≤ ε → P.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        ‖(1 + (P.history j).2)⁻¹‖ ≤ 2 →
        ∃ C : ENNReal, C < ⊤ ∧
          let s := infraredScale D.shell j
          Env (fun u (a : Item5RelativeSourceSlot 1) =>
            let p := a.atAnchor u
            a.weight κVac bVac s s u *
              ‖P.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C := by
  obtain ⟨cap, hcap, exhaust⟩ := physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors
  let k := min κ₀ (12 * cap)
  have hk : 0 < k := lt_min hκ₀ (by positivity)
  have hℓ₀ : (0 : ℝ) < 1 / 192 := by norm_num
  obtain ⟨rate, τ, degree, ε, B₀, hrate, hτ, hspace, hb₈, hε, hB₀, hdegree, reserve⟩ :=
    physical_sourceRemainder_commonPredecessors_with_unit_of_admissible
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
  refine ⟨k, 2 * degree, ε₀, rate, degree / 2, hε₀, hrate, hVac, ?_⟩
  intro AD D hJet
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  obtain ⟨CU, _, hUnit, hPred⟩ := reserve AD hJet
  constructor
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

/-- Uniform Item 5 order-two cost on physical Taylor charts with bounded
unit-jet mass. The smallness threshold and input weights precede the
chart. Both cutoffs used in the scalar comparison are the Item 5 cutoffs. -/
theorem packet8RouteBItem5CostAt_of_uniformUnitJet
    {c₁ cΓ κ₀ ρ Cend Cz Cs Ujet : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ₀ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (hUjet : 0 ≤ Ujet) :
    ∃ k b ε : ℝ, 0 < ε ∧ ∀ AD : AdaptedInfraredCutoffData,
      let D := physicalKernelChart AD false
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Ujet →
      Packet8RouteBItem5CostAt D c₁ cΓ κ₀ ρ Cend Cz Cs k b ε := by
  obtain ⟨k, b, ε, _, _, hε, _, _, h⟩ :=
    packet8RouteBItem5CostAndTwoSourceMassAt_of_uniformUnitJet h₁ hΓ hκ₀ hρ hE hz hs hUjet
  exact ⟨k, b, ε, hε, fun AD hJet => (h AD hJet).1⟩

end TiltedIsing.Impl.RG.Weak51
