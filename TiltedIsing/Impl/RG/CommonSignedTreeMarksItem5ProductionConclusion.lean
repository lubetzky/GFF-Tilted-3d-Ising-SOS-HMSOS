-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteConclusion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InputReserveMonotonicity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProductionReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationProjection
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # Assembly of the finite comparison and the production limits -/

public section

open Filter Topology

namespace TiltedIsing.Impl.RG.Packet3

/-- Assemble the unchanged item 5 contract once scalar and fixed-unit
exhaustion are supplied. The input weights pay for each proof by
monotonicity, so the qualitative production limits can use different
internal weights from the quantitative marked bounds. -/
theorem KernelChart.item5_of_scalar_and_unit_limits (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (hLimits : ∃ κWide bWide ε : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 0 ≤ bWide ∧ 0 < ε ∧
      ∀ (P : Item5PrescribedExpansion D) {δ η : ℝ} {J : ℕ},
        0 ≤ δ → δ ≤ ε → 0 ≤ η →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        let X := P.toPrimitive
        ∀ j ≤ J,
          (∀ e, Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.scalar e))
            Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.scalar e)))) ∧
          (∀ k ≤ j, ∀ e v w v' w',
            Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.unit k e v w v' w'))
              Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.unit k e v w v' w'))))) :
    D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs := by
  classical
  intro h₁ hΓ hM hκ₀ hℓ₀ hℓ hρ hEnd hCz hCs
  obtain ⟨κ, κF, b, bF, δF, η₀, τ, hκ, hκF, hκF₀, hτ, hspace, hb, hbF, hbScale, hδF, hδSize,
    hη₀, hFinite⟩ := D.item5WeightedFinite_of_valid hValid c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs
      h₁ hΓ hM hκ₀ hℓ₀ hℓ hρ hEnd hCz hCs
  obtain ⟨κP, bP, εP, hκP, hκP₀, hbP, hεP, hProduction⟩ := D.item5CenteredProduction_of_valid
    hValid h₁ hΓ hCz (zero_le_one.trans hM) hρ hEnd.le hCs.le hκ₀ hℓ₀ hℓ
  obtain ⟨κL, bL, εL, hκL, hκL₀, hbL, hεL, hLast⟩ := hLimits
  let κWide := max κF (max κP κL)
  let bWide := max bF (max bP bL)
  let δ₀ := min δF (min εP εL)
  have hδ₀ : 0 < δ₀ := lt_min hδF (lt_min hεP hεL)
  have hδ₀F : δ₀ ≤ δF := min_le_left ..
  have hδ₀P : δ₀ ≤ εP := (min_le_right ..).trans (min_le_left ..)
  have hδ₀L : δ₀ ≤ εL := (min_le_right ..).trans (min_le_right ..)
  have hκFW : κF ≤ κWide := le_max_left ..
  have hκPW : κP ≤ κWide := (le_max_left ..).trans (le_max_right ..)
  have hκLW : κL ≤ κWide := (le_max_right ..).trans (le_max_right ..)
  have hbFW : bF ≤ bWide := le_max_left ..
  have hbPW : bP ≤ bWide := (le_max_left ..).trans (le_max_right ..)
  have hbLW : bL ≤ bWide := (le_max_right ..).trans (le_max_right ..)
  have hκFnonneg : 0 ≤ κF := (mul_nonneg (Real.sqrt_nonneg _) hκ.le).trans hκF
  have hbFnonneg : 0 ≤ bF := (by linarith only [hb] : 0 ≤ 2 * b).trans hbF
  have hδMono : max δ₀ (Cz * δ₀ ^ 2) ≤ max δF (Cz * δF ^ 2) :=
    max_le_max hδ₀F (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀.le hδ₀F _) hCz
    )
  refine ⟨κ, κWide, b, bWide, δ₀, η₀, τ, hκ, hκF.trans hκFW,
    max_le hκF₀ (max_le hκP₀ hκL₀), hτ, hspace.trans hκFW, hb, hbF.trans hbFW,
    hbScale.trans hbFW, hδ₀, hδMono.trans hδSize, hη₀, ?_⟩
  intro m hm
  obtain ⟨C, hC, h⟩ := hFinite m hm
  refine ⟨C, hC, ?_⟩
  intro X Y δ η j aIn a hδ hδε hη hη' hX hY hDiff κOut bOut
  have hSideF (P : Item5PrescribedExpansion D)
      (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j) :=
    P.admissible_of_le_weights hκFnonneg hκFW hbFnonneg hbFW hP
  obtain ⟨hWeighted, hRecon⟩ := h X Y δ η j aIn a hδ (hδε.trans hδ₀F) hη hη'
    (hSideF X hX) (hSideF Y hY)
    (X.differenceBudget_of_le_weights hκFW hbFnonneg hbFW hDiff)
  have hW : X.WeightedMarkedBounds Y κOut κWide bOut bWide τ C η m j aIn a := by
    intro F path
    refine ⟨(hWeighted F path).1, ?_⟩
    intro tags q hq hTagsX hTagsY
    exact (hWeighted F path).2 tags q hq
      (X.ordinaryEndpointBudget_of_le_weights hκFW hbFnonneg hbFW hTagsX)
      (Y.ordinaryEndpointBudget_of_le_weights hκFW hbFnonneg hbFW hTagsY)
  have hBOut : 0 < bOut := by
    change 0 < (2 : ℝ) ^ (5 / 2 : ℝ) * b
    exact mul_pos (by positivity) (zero_lt_one.trans_le hb)
  have hF := X.finiteMarkedBounds_of_weighted Y hValid κOut κWide bOut bWide τ C η m j aIn a hW
  have limits (P : Item5PrescribedExpansion D)
      (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j) (o : Item5Observation)
      (ho : (∀ k e v w v' w', o ≠ Item5Observation.unit k e v w v' w') ∨ o.atOrder m j) :
      Tendsto (fun F : Item5Cutoff => Item5Observation.finite P.toPrimitive F.1 F.2 j o)
        Item5Cutoff.exhaustion (𝓝 (Item5Observation.production P.toPrimitive j o)) := by
    have hP' := hProduction P hδ (hδε.trans hδ₀P) hη
      (P.admissible_of_le_weights hκP.le hκPW (zero_le_one.trans hbP) hbPW hP)
    have hL' := hLast P hδ (hδε.trans hδ₀L) hη
      (P.admissible_of_le_weights hκL.le hκLW hbL hbLW hP) j le_rfl
    cases o with
    | scalar e => exact hL'.1 e
    | remainder e n l x => exact (hP'.1 (j + 1) le_rfl).2 e n l x
    | bilinear e v w => exact hP'.2.1 j le_rfl e v w
    | unit k e v w v' w' =>
      rcases ho with h | h
      · exact (h k e v w v' w' rfl).elim
      · exact hL'.2 k h.2 e v w v' w'
  refine ⟨hW, hRecon, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    refine X.markedHasSum_of_finiteMarkedBounds_and_limits Y hValid κOut bOut C η n j aIn a
      hBOut hF (fun o ho B hB => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl
    · exact limits X hX o (.inr ho)
    · exact limits Y hY o (.inr ho)
  · exact X.observationBounds_of_finiteMarkedBounds_and_limits Y hValid κOut bOut C η m j aIn a
      hBOut.le hF (fun o ho => (limits Y hY o ho).sub (limits X hX o ho))

/-- The original positive-shell vacuum cutoff cap is the remaining
production input to the item 5 assembly. Ordinary, sourced, unit and
scalar limits use reserves chosen before the expansion. -/
theorem KernelChart.item5_of_positive_scalar_cutoffMass (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (hScalar : ∃ κWide bWide ε : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 0 ≤ bWide ∧ 0 < ε ∧
      ∀ (P : Item5PrescribedExpansion D) {δ η : ℝ} {J : ℕ},
        0 ≤ δ → δ ≤ ε → 0 ≤ η →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        let X := P.toPrimitive
        ∀ j ≤ J, j ≠ 0 → ∀ e : PosWord, ∃ K : ENNReal, K < ⊤ ∧
          ∀ F : Item5Cutoff, (X.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) :
    D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs := by
  intro h₁ hΓ hM hκ₀ hℓ₀ hℓ hρ hEnd hCz hCs
  obtain ⟨κS, bS, εS, hκS, hκS₀, hbS, hεS, hSide⟩ := hScalar
  obtain ⟨κU, bU, εU, hκU, hκU₀, hbU, hεU, hUnit⟩ := D.item5UnitProduction_of_valid
    hValid h₁ hΓ hCz (zero_le_one.trans hM) hρ hEnd.le hCs.le hκ₀ hℓ₀ hℓ
  obtain ⟨κP, bP, εP, hκP, hκP₀, hbP, hεP, hProduction⟩ := D.item5CenteredProduction_of_valid
    hValid h₁ hΓ hCz (zero_le_one.trans hM) hρ hEnd.le hCs.le hκ₀ hℓ₀ hℓ
  let κWide := max κP (max κS κU)
  let bWide := max bP (max 1 (max (8 * Real.sqrt cΓ) (max bS bU)))
  let lam := c₁ / cΓ
  let ε := min εP (min εS (min εU (min 1 (1 / (lam + 1)))))
  have hlam : 0 ≤ lam := div_nonneg h₁.le hΓ.le
  have hε : 0 < ε := by unfold ε; positivity
  have hbWide : 0 < bWide := zero_lt_one.trans_le (hbP.trans (le_max_left ..))
  have hdeg : 4 * (Real.sqrt cΓ / bWide) ≤ 1 / 2 := by
    have hb : 8 * Real.sqrt cΓ ≤ bWide :=
      (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
    rw [← mul_div_assoc, div_le_iff₀ hbWide]
    linarith only [hb]
  refine (D.item5_of_scalar_and_unit_limits c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs hValid
    ⟨κWide, bWide, ε, hκP.trans_le (le_max_left ..), max_le hκP₀ (max_le hκS₀ hκU₀),
      hbWide.le, hε, ?_⟩) h₁ hΓ hM hκ₀ hℓ₀ hℓ hρ hEnd hCz hCs
  intro P δ η J hδ hδε hη hP X j hj
  have hδεP : δ ≤ εP := hδε.trans (min_le_left ..)
  have hδε' : δ ≤ min εS (min εU (min 1 (1 / (lam + 1)))) := hδε.trans (min_le_right ..)
  have hδεS : δ ≤ εS := hδε'.trans (min_le_left ..)
  have hδεU : δ ≤ εU := hδε'.trans ((min_le_right ..).trans (min_le_left ..))
  have hδ₁ : δ ≤ 1 := hδε'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hδsmall : lam * δ ≤ 1 := by
    have h' : δ ≤ 1 / (lam + 1) := hδε'.trans
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    have h := (le_div_iff₀ (by positivity : 0 < lam + 1)).mp h'
    linarith only [h, hδ]
  have hPₚ := P.admissible_of_le_weights hκP.le (le_max_left ..)
    (zero_le_one.trans hbP) (le_max_left ..) hP
  have hPₛ := P.admissible_of_le_weights hκS.le ((le_max_left κS κU).trans (le_max_right ..)) hbS
    ((le_max_left bS bU).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))) hP
  have hPᵤ := P.admissible_of_le_weights hκU.le ((le_max_right κS κU).trans (le_max_right ..)) hbU
    ((le_max_right bS bU).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))) hP
  refine ⟨?_, hUnit P hδ hδεU hη hPᵤ j hj⟩
  intro e
  by_cases hj₀ : j = 0
  · subst j
    obtain ⟨K, hK, hMass⟩ := P.exists_vacuumCutoffMass_zero_le_of_admissible hValid e hP
      hbWide hρ hδ hδ₁ hδsmall hdeg
    exact (X.tendsto_scalar_zero_and_hasSum_of_cutoffMass hValid e hK hMass).1
  · obtain ⟨K, hK, hMass⟩ := hSide P hδ hδεS hη hPₛ j hj hj₀ e
    exact (hProduction P hδ hδεP hη hPₚ).2.2.1 j hj e K hK hMass

/-- Item 5 for the common sampler-general chart. The finite
chronological identity, weighted bounds and production projections use
the same original occurrence cutoffs. -/
theorem KernelChart.item5_of_valid (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : D.Item5 c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs := by
  intro hValid h₁ hΓ hM hκ₀ hℓ₀ hℓ hρ hEnd hCz hCs
  obtain ⟨κ, b, ε, hκ, hκ₀', hb, hε, production⟩ := D.item5CenteredProduction_of_valid
    hValid h₁ hΓ hCz (zero_le_one.trans hM) hρ hEnd.le hCs.le hκ₀ hℓ₀ hℓ
  refine (D.item5_of_positive_scalar_cutoffMass c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs hValid
    ⟨κ, b, ε, hκ, hκ₀', zero_le_one.trans hb, hε, ?_⟩) h₁ hΓ hM hκ₀ hℓ₀ hℓ hρ hEnd hCz hCs
  intro P δ η J hδ hδε hη hP
  exact (production P hδ hδε hη hP).2.2.2

/-- Item 5 at the sampler, using the same production estimate
and the validity certificate of the chart. -/
theorem KernelChart.item5_f54 (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs :=
  D.item5_f54_of_item5 A hS hD c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs
    (D.item5_of_valid c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs)

end TiltedIsing.Impl.RG.Packet3
