-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReference
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import Mathlib.Tactic

/-! # The reference scalar of the native kinetic history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

noncomputable section

/-- The native history computes the causal pure-reference ratios on
its own quartic sequence, with the stored earlier quartics unchanged
at every later depth. -/
theorem PhysicalT3ReferenceHistory.ratio_eq_causal
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) :
    let l j := ((u j).1 (Fin.last j)).1.2.2
    ∀ j, KernelChart.z (u j).1 = criticalComplexScalarHistory (physicalNativeShellChart A) l j := by
  intro l
  let D := physicalNativeShellChart A
  let z j := KernelChart.z (u j).1
  have hQuartic (j : ℕ) (k : Fin (j + 1)) : ((u j).1 k).1.2.2 = l k.val := by
    induction j with
    | zero =>
      have hk : k = Fin.last 0 := Fin.ext (by
        have hk := k.isLt
        change k.val = 0
        omega)
      subst k
      rfl
    | succ j ih =>
      by_cases hk : k = Fin.last (j+1)
      · subst k
        rfl
      · let a : Fin (j+1) := ⟨k.val, by
          have he : k.val ≠ j + 1 := fun he => hk (Fin.ext he)
          omega⟩
        have ha : Fin.castSucc a = k := Fin.ext rfl
        rw [← ha]
        have hNext := congrArg Prod.fst (h.2 j)
        dsimp only at hNext
        rw [hNext, Fin.snoc_castSucc]
        exact ih a
  change ∀ j, z j = criticalComplexScalarHistory D l j
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [criticalComplexScalarHistory] using h.scalar_prefix.1
    | succ j =>
      let q (k : ℕ) := if hk : k ≤ j then ((u j).1 ⟨k, Nat.lt_succ_of_le hk⟩).1.2.2 else 0
      let r := physicalShellRatio (u j).1
      let Y := JetKernel.zero D.shell.p
      let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q) Y r true j
      have hz : z (j+1) =
          (U.localReadout (infraredScale D.shell (j+1))).slope 0 0 /
            linearDispersion D.shell 0 (jetMomentumBasis 0) := by
        change KernelChart.z (u (j+1)).1 = _
        rw [h.2 j, KernelChart.z]
        dsimp only
        rw [Fin.snoc_last] <;> rfl
      have hq (k : ℕ) (hk : k ≤ j) : q k = l k := by
        rw [show q k = ((u j).1 ⟨k, Nat.lt_succ_of_le hk⟩).1.2.2 from dite_eq_left hk]
        exact hQuartic j _
      have hr (k : ℕ) (hk : k ≤ j) : r k = criticalComplexScalarHistory D l k :=
        (h.scalar_prefix.2 j k hk).trans (ih k (Nat.lt_succ_of_le hk))
      have hU : U = criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) Y
          (criticalComplexScalarHistory D l) true j :=
        (criticalComplexCanonicalUnrescaled_pure_congr_quartics D r j hq).trans
          (criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory l) Y true j hr)
      rw [hz, hU]
      exact (criticalComplexScalarHistory_step D l j).symm

/-- The cold native normalization ratio has the quadratic activity bound
on the supplied member, uniformly in depth. The activity bounds the
quartics in the actual native states. -/
theorem physicalT3_nativeReferenceRatio_le_of_quarticBound
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          ∀ (V : JetKernel A.shell.p)
            (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
            PhysicalT3ReferenceHistory A V u →
            ∀ e : ℝ, 0 ≤ e → e ≤ e₀ →
            (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
            ∀ j, ‖KernelChart.z (u j).1‖ ≤ C * e ^ 2 ∧ ‖KernelChart.z (u j).1‖ < 1 / 96 := by
  obtain ⟨S, m, C, hS, hm, hC, hbudget⟩ :=
    physicalItem4_referenceShellBudget_before_member support hsupport
  obtain ⟨e₀, K, he₀, hK, hscalar⟩ :=
    coefficientRgReferenceScalarHistory_le_of_shellControl C hC hm
      (b := 1 / 96) (by norm_num) le_rfl
  refine ⟨S, e₀, K, hS, he₀, hK, ?_⟩
  intro W s b P hs i y A V u h e he he₀' hquartic j
  obtain ⟨hLinear, hShell⟩ := hbudget W s b P hs i y
  rw [h.ratio_eq_causal j]
  exact hscalar (physicalNativeShellChart A) _ e he he₀' hLinear hquartic hShell j

/-- For the native reference history on the supplied member, the kinetic
grid error is of quadratic order in the actual quartic activity. The
chart scale restrictions provide the curvature guards simultaneously
for all shells. The kept product still carries the inverse square of
the cumulative native normalization. -/
theorem physicalT3_nativeKineticRemainder_of_quarticBound
    (support H lo hi I M c L U d : ℝ)
    (hsupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hI : 0 < I) (hM : 0 < M) (hc : 0 < c) (hL : 0 < L) (hU : 0 < U) (hd : 0 < d) :
    let margin := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
    margin * I * d ≤ 1 → I * d / 2 < Real.pi →
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          ‖A.A.toContinuousLinearMap‖ ≤ U → 2 * ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
          (∀ x, ‖iteratedFDeriv ℝ 2 A.shell.D x‖ ≤ M) →
          (∀ w q, c * ‖q‖ ≤ ‖linearDispersion A.shell w q‖) →
          (∀ w, ‖A.shell.differential w‖ ≤ L) → A.shell.dStar.val ≤ d →
          (∀ w, I * d / 2 < shellLocalRadius A.shell.toShellDispersionData w) →
          ∀ (V : JetKernel A.shell.p)
            (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
            PhysicalT3ReferenceHistory A V u →
            ∀ e : ℝ, 0 ≤ e → e ≤ e₀ →
            (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
            let z j := KernelChart.z (u j).1
            let Z := criticalComplexCumulativeNormalization z
            let Δkin := ((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j
            ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
              ∀ (G : CoefficientRgSampledPhysicalGrid T) (selected : Fin 2 → Fin G.modes) (J : ℕ),
              PhysicalT3TerminalGeometry G A u selected J lo hi →
              let f := physicalT3NativeGridKineticLog G A z Z
              let kinetic := (∑ j ∈ Finset.range J, ∑ i, f j i) -
                physicalT3NativeSelectedKineticResidual G A z Z J selected
              let kept := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.univ \ Finset.univ.image selected, f j i
              ‖kinetic - (rgTorusVolume T : ℂ) * Δkin‖ ≤ C * e ^ 2 ∧
                Complex.exp kept = ((Z J)^2)⁻¹ * Complex.exp kinetic := by
  intro margin hsmall hπ
  obtain ⟨S, e₁, K, hS, he₁, hK, hratio⟩ :=
    physicalT3_nativeReferenceRatio_le_of_quarticBound support hsupport
  obtain ⟨C, hC, hkin⟩ := physicalT3_nativeKineticRemainder_of_chartBounds
    H lo hi I M c L U (d/2) d 1 (4/3) hH hlo hI hM hc hL hU (by positivity) hd
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, min e₁ (Real.sqrt (1 / (4 * K))), C * K,
    hS, lt_min he₁ (Real.sqrt_pos.2 (by positivity)), mul_pos hC hK, ?_⟩
  intro W s b P hs i y A hMap hInv hHess hLin hDiff hScale hLocal V u h e he he₀ hQuartic
    z Z Δkin T hShape hN G selected J hGeo f kinetic kept
  have hz (j : ℕ) : ‖z j‖ ≤ K * e ^ 2 ∧ ‖z j‖ < 1 / 96 :=
    hratio W s b P hs i y V u h e he (he₀.trans (min_le_left _ _)) hQuartic j
  have hε : K * e ^ 2 ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ he (he₀.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    calc
      _ ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left hsq hK.le
      _ = _ := by field_simp [hK.ne']
  have hGuard := physicalT3_nativeKineticHistory_guards_of_ratios A z hScale hI.le
    (show 0 ≤ margin by dsimp only [margin]; positivity) hsmall hπ hLocal
    (fun j => (hz (j+1)).1.trans hε)
  obtain ⟨hErr, hExp⟩ := hkin A hMap hInv hHess hLin hDiff hScale z Z (K * e ^ 2)
    (by positivity) hε
    (fun j => by
      obtain ⟨hZ, hInvZ, hRadius, hCurv, hSeam, hLocal'⟩ := hGuard j
      exact ⟨(hz (j+1)).1, hZ, by simpa only [one_mul] using hInvZ,
        hRadius, hCurv, hSeam, hLocal'⟩)
    hShape hN G u selected J hGeo
  exact ⟨hErr.trans_eq (by ring), hExp⟩

end

end TiltedIsing.Impl.RG.Packet3
