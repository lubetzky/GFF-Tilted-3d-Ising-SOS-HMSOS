-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialEndpointSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialCovarianceSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChronological

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthAdmissible
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass
import Mathlib.Tactic

/-! # The weighted scalar comparison at the initial shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5VacuumRootedLabel

/-- Both chronological switches at shell zero satisfy the weighted
scalar estimate. The constant depends on the source order and endpoint
radius and is chosen before the expansions, activities and cutoff. -/
theorem weightedScalar_zero_le_of_admissible {D : KernelChart} (m : ℕ)
    {b ρ Cend c₁ cΓ M : ℝ} (hb : 1 ≤ b) (hρ : 0 < ρ)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ) (F : Item5Cutoff)
      (tags : Set (Option ℕ)) (tag : Bool)
      {κ κWide τ bWide Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
    0 ≤ κ → 0 ≤ τ → 12 * κ + 12 * τ ≤ κWide →
    (12 * κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
    0 ≤ δ → δ ≤ 1 → (c₁ / cΓ) * δ ≤ 1 → 0 ≤ q →
    P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
    P.OrdinaryEndpointBudget κWide bWide J tags q →
    Q.OrdinaryEndpointBudget κWide bWide J tags q →
    ∀ (keep : ∀ o : Item5Observation,
      (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive 0 o).Ix → Prop)
      (path : ∀ o : Item5Observation,
        (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive 0 o).ConnectingSegments),
      (∀ o i, keep o i → tag = true →
        ∃ t ∈ (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive 0 o).ordinaryEndpoints i,
          t ∈ tags) →
      jointSectorMass (Item5Observation.kernel (fun o =>
        ((Item5Observation.addressChronological P.toPrimitive Q.toPrimitive 0 o).markedMass
          D F τ (keep o) (path o) : ℂ)) 0) κ b (infraredScale D.shell 1) 0 m ≤
        ENNReal.ofReal ((if tag then q else 1) * C * activities 0 (1 / 4) aIn a) := by
  obtain ⟨L, hL, primitive⟩ := pinnedVacuumCutoff_zero_primitive_le_of_endpointBounds
  let lam := c₁ / cΓ
  let G := max 1 Cend * ρ⁻¹
  let price := (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)
  let S := (max 1 lam) ^ (m + 2) * ∑' r : ℕ, (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
  obtain ⟨hS, hSreal⟩ := vacuumBirthSeries_real m lam
  have hG : 0 ≤ G := by unfold G; positivity
  have hprice : 0 ≤ price := by unfold price; positivity
  let W := max 1 L
  let C := W * price * G ^ (m + 1) * S + 1
  have hW : 0 ≤ W := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro P Q J F tags tag κ κWide τ bWide Cz Cs δ q η aIn a hκ hτ hpay hrate hbb hδ hδ₁ hsmall hq
    hP hQ hPQ hTagP hTagQ keep path hkeep
  let s := infraredScale D.shell 0
  let X := P.toPrimitive
  let Y := Q.toPrimitive
  let Z := X.replaceBefore Y 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hb₀ := zero_le_one.trans hb
  have hOrd (U : Item5PrimitivePrefix D) (hU : U = X ∨ U = Z) :
      wickJoinedNormAt U.ordinary κWide b s ≤ ENNReal.ofReal δ := by
    rcases hU with rfl | rfl
    · exact (joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hP.2.1
    · exact (joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hQ.2.1
  have hTag (U : Item5PrimitivePrefix D) (hU : U = X ∨ U = Z) (ht : none ∈ tags) :
      wickJoinedNormAt U.ordinary κWide b s ≤ ENNReal.ofReal q := by
    rcases hU with rfl | rfl
    · exact (joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans (hTagP.1 ht)
    · exact (joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans (hTagQ.1 ht)
  have hEnd (U : Item5PrimitivePrefix D) (hU : U = X ∨ U = Z) :
      item5EndpointMass (Item5Expansion.positiveWords U.initial) κWide b s ρ ≤ ENNReal.ofReal Cend := by
    rcases hU with rfl | rfl
    · exact (sourceEndpoint_le_of_degree _ hb₀ hbb hs).trans hP.2.2.2.2.2.1
    · exact (sourceEndpoint_le_of_degree _ hb₀ hbb hs).trans hQ.2.2.2.2.2.1
  have hDiff : wickJoinedNormAt (Z.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn := by
    have he : Z.ordinary.add (X.ordinary.smul (-1)) =
        (X.ordinary.add (Z.ordinary.smul (-1))).smul (-1) := by
      apply JetKernel.ext_value
      funext n l x
      simp only [JetKernel.add, JetKernel.smul, neg_one_mul, neg_add_rev, neg_neg]
    rw [he, wickJoinedNormAt_neg]
    exact (joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hPQ.2.1
  have hDiffS : item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Z.initial))
      κWide b s ρ ≤ ENNReal.ofReal aIn :=
    (sourceEndpoint_le_of_degree _ hb₀ hbb hs).trans hPQ.2.2.1
  obtain ⟨ha, _, _, hrel⟩ := hPQ.2.2.2 0 (Nat.zero_le J)
  have hrate₀ : 0 ≤ (12 * κ + τ) * Real.sqrt (Real.sqrt 2) := by positivity
  have hShellP := KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
    (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hShellQ := KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
    (hQ.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hp : X.paired 0 = P.oldPair 0 := by
    change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
    rw [hP.1, add_zero, item5_rescalePairing_one]
  have hChild (u : Pt) := pinnedVacuumCutoff_zero_endpoint_le_of_endpointBounds
    X Z hP.1 rfl rfl rfl hP.2.2.2.2.1 hQ.2.2.2.2.1 m F tags tag u
    (by positivity : 0 ≤ 12 * κ) hτ (zero_lt_one.trans_le hb) hρ hpay hc₁ hcΓ hM hδ hδ₁ hsmall
    (hdegree.trans (by norm_num)) (by rw [hp]; exact hShellP) hOrd hTag hEnd hDiff hDiffS
  have hCov (u : Pt) := primitive P Q hP.1 hQ.1 hQ.2.2.2.2.1 m F tags tag u
    (by positivity : 0 ≤ 12 * κ) hτ (zero_lt_one.trans_le hb) hρ hpay hc₁ hcΓ hM ha hδ hδ₁ hsmall
    (hdegree.trans (by norm_num)) hShellP hShellQ (hrel.lowerRate hrate)
    (hEnd Z (.inr rfl)) (hOrd Z (.inr rfl)) (hTag Z (.inr rfl))
  let act : ℝ := if tag then q else 1
  have hact : 0 ≤ act := by cases tag <;> simp [act, hq]
  have hAct : (if tag then ENNReal.ofReal q else 1) = ENNReal.ofReal act := by cases tag <;> simp [act]
  have hsize (v d : ℝ) (hv : 0 ≤ v) (hvd : v ≤ W) (hd : 0 ≤ d) :
      ENNReal.ofReal (v * price * G ^ (m + 1) * S * act * d) ≤ ENNReal.ofReal (C * (act * d)) := by
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ W * price * G ^ (m + 1) * S * act * d := by gcongr
      _ ≤ C * (act * d) := by
        rw [mul_assoc _ act d]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hact hd)
  have hEndpoint (u : Pt) := hChild u
  have hPrimitive (u : Pt) := hCov u
  have hGpow : ENNReal.ofReal (max 1 Cend * ρ⁻¹) ^ (m + 1) = ENNReal.ofReal (G ^ (m + 1)) :=
    (ENNReal.ofReal_pow hG (m + 1)).symm
  have hSeries : ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (m + 2)) *
      (∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)) =
        ENNReal.ofReal S := hSreal
  simp only [hAct, hSeries, hGpow] at hEndpoint hPrimitive
  refine (Item5Observation.weightedScalar_le_of_pinnedSwitchMemory X Y 0 m F (b := b) (η := η) a
    hκ hτ hC.le hq hPQ.1 (fun k hk => (hPQ.2.2.2 k (hk.trans (Nat.zero_le J))).1)
    tag tags keep path hkeep ?_).trans_eq ?_
  · intro i u
    rcases i with _ | k
    · refine (hEndpoint u).trans ?_
      change ENNReal.ofReal price *
        (ENNReal.ofReal (G ^ (m + 1)) * (ENNReal.ofReal act * ENNReal.ofReal aIn * ENNReal.ofReal S)) ≤ _
      rw [← ENNReal.ofReal_mul hact, ← ENNReal.ofReal_mul (mul_nonneg hact hPQ.1),
        ← ENNReal.ofReal_mul (pow_nonneg hG _), ← ENNReal.ofReal_mul hprice]
      have h := hsize 1 aIn zero_le_one (le_max_left _ _) hPQ.1
      simpa [memory, act, mul_assoc, mul_comm, mul_left_comm] using h
    · have hk : k = 0 := by
        apply Fin.ext
        have h := k.isLt
        change k.val = 0
        omega
      subst k
      refine (hPrimitive u).trans ?_
      change (ENNReal.ofReal price * ENNReal.ofReal (L * a 0)) *
        (ENNReal.ofReal (G ^ (m + 1)) * (ENNReal.ofReal act * ENNReal.ofReal S)) ≤ _
      rw [← ENNReal.ofReal_mul hprice, ← ENNReal.ofReal_mul hact,
        ← ENNReal.ofReal_mul (pow_nonneg hG _),
        ← ENNReal.ofReal_mul (mul_nonneg hprice (mul_nonneg hL.le ha))]
      have h := hsize L (a 0) hL.le (le_max_right _ _) ha
      simpa [memory, act, mul_assoc, mul_comm, mul_left_comm] using h
  · simp

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
