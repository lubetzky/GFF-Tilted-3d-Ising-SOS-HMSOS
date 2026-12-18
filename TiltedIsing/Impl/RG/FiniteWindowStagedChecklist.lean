-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedClusterBound
public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedGuards
public import TiltedIsing.Impl.RG.FiniteWindowJointStopRate
import TiltedIsing.Impl.RG.FiniteWindowStagedMixedValue
import Mathlib.Tactic

/-! # Assembly of the staged jet estimates on a selected chart -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The ordinary prepared cap below the joint stop, at the fixed field and spatial weights. -/
def Packet9StagedOrdinaryCap (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H κ t : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    let w : Window := ⟨D, L, h, M⟩
    ∀ j < jointStop w, stagedOrdinaryNuExt w H κ j
      (packet9PreparedShellCoordinates w u (packet9BareProfileFourier J (packet9InitialDensity D u))
        j 0) ≤ ENNReal.ofReal t

/-- The higher step estimates on tame tuples in the staged seminorm, uniformly over the windows. -/
def Packet9StagedHigherStepEstimates (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    let w : Window := ⟨D, L, h, M⟩
    ∀ j < jointStop w, ∀ n, 2 ≤ n → ∀ y : Fin n → PreparedCoords w,
      (∀ i, y i ∈ PreparedTame w) →
      stagedSeminormOf w H (j + 1) (iteratedFDeriv ℂ n (packet9PreparedStep w u j)
        (packet9PreparedShellCoordinates w u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) j 0) y) ≤
        c n * ∏ i, stagedSeminormOf w H j (y i)

/-- Bounds on both ordinary and terminal scalar roots, in the seminorm of their own stage. -/
def Packet9StagedRootEstimates (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    let w : Window := ⟨D, L, h, M⟩
    ∀ j ≤ jointStop w, Packet9PreparedRootBounds w u
      (packet9BareProfileFourier J (packet9InitialDensity D u))
      (fun _ => PreparedTame w) (stagedSeminormOf w H) r j

/-- The tested stage-zero jets, including repeated source labels, in the same staged seminorm. -/
def Packet9StagedInitialJetEstimates (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    let w : Window := ⟨D, L, h, M⟩
    ∀ k, 0 < k → ∀ a : Fin k → Fin m, packet9PreparedJetMass w u
      (packet9BareProfileFourier J (packet9InitialDensity D u))
      (stagedSeminormOf w H) 0 a ≤ B k

/-- The selected stop keeps every pre-stop side above one, once the initial radius is at most two. -/
theorem staged_side_ge_one_before_stop (w : Window) (hD : packet7InitialRadius w.D / 2 ≤ 1)
    (j : ℕ) (hj : j < jointStop w) : 1 ≤ ((2 : ℝ) ^ j)⁻¹ * w.L := by
  have hpow : 2 ^ j ≤ ⌊packet9TorusSize w.D w.L 0 / 8⌋₊ := by
    have hz : 0 < ⌊packet9TorusSize w.D w.L 0 / 8⌋₊ := by
      by_contra! hz
      rw [jointStop, Nat.eq_zero_of_le_zero hz] at hj
      exact (Nat.not_lt_zero j) hj
    exact (Nat.le_log2 hz.ne').mp hj.le
  have hL : 0 ≤ w.L := w.pos.le
  have hsize : packet9TorusSize w.D w.L 0 = (packet7InitialRadius w.D / 2) * w.L := by
    rw [packet9TorusSize_zero_eq_uvTorusSize]
    unfold packet8UVTorusSize packet8UVLengthUnit packet7InitialRadius
    ring
  have h8 : 0 ≤ packet9TorusSize w.D w.L 0 / 8 := by
    rw [hsize]
    have hRadius := w.D.shell.dStar.property
    have hDet := referenceLatticeOriented_det_pos w.D
    unfold packet7InitialRadius
    positivity
  have hp : (2 : ℝ) ^ j ≤ packet9TorusSize w.D w.L 0 / 8 :=
    (by exact_mod_cast hpow :
      (2 : ℝ) ^ j ≤ (⌊packet9TorusSize w.D w.L 0 / 8⌋₊ : ℝ)).trans (Nat.floor_le h8)
  rw [hsize] at hp
  have hprod := mul_le_mul_of_nonneg_right hD hL
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j), one_mul]
  linarith

/-- Assemble the staged estimates at the selected chart. The cluster bound and ordinary cap
supply the unary term. The higher steps, roots and initial jets use the same field weight. -/
theorem packet9StagedJetEstimates_of_checklist
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember Ws support s b) (hCluster : Packet9StagedClusterBound P) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ) {m : ℕ}
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H κ t : ℝ) (c r B : ℕ → ℝ),
      let D := packet7C3SelectedChart P i
      packet7InitialRadius D / 2 ≤ 1 → 20 * Real.sqrt stagedWordConst ≤ H →
      0 ≤ κ → 0 ≤ t → t ≤ t₀ →
      (∀ n, 0 ≤ c n) → (∀ n, 0 ≤ r n) →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop, StagedStepGuards ⟨D,L,h,M⟩ u) →
      Packet9JointStopGuards D u J → Packet9JointStopVacua D u J →
      Packet9JointStopTerminalVacuum D u J →
      Packet9StagedOrdinaryCap D u J H κ t →
      Packet9StagedHigherStepEstimates D u J H c →
      Packet9StagedRootEstimates D u J H r →
      Packet9StagedInitialJetEstimates D u J H B →
      ∀ q : ℝ, 2 / 3 < q → Packet9StagedJetEstimates q D u J := by
  obtain ⟨t₀, ht₀, hBase⟩ := packet9StagedBaseContraction_of_value_cluster P
    (packet9StagedMixedValueRead_holds P) hCluster
  refine ⟨t₀, ht₀, ?_⟩
  intro i u m J H κ t c r B D hD hH hκ ht ht₀' hc hr hGuard hReg hVac hTerm
    hCap hHigher hRoot hInit q hq
  let c' : ℕ → ℝ := fun n => if n = 1 then 2 / 3 else c n
  refine ⟨2 / 3, c', r, B, (fun w => stagedSeminormOf w H), by norm_num, hq,
    by simp [c'], fun n => ?_, hr, ?_⟩
  · by_cases hn : n = 1
    · norm_num [c', hn]
    · simpa [c', hn] using hc n
  filter_upwards [hGuard, hReg, hVac, hTerm, hCap, hHigher, hRoot, hInit] with
    L hGuardL hRegL hVacL hTermL hCapL hHigherL hRootL hInitL hL
  filter_upwards [hGuardL hL, hRegL hL, hVacL hL, hTermL hL, hCapL hL, hHigherL hL,
    hRootL hL, hInitL hL] with M hg hreg hv hterm hcap hh hroot hinit
  let w : Window := ⟨D,L,hL,M⟩
  let F := packet9BareProfileFourier J (packet9InitialDensity D u)
  refine ⟨?_, hroot, hinit⟩
  intro j hj n hn y hy
  by_cases hOne : n = 1
  · subst n
    have hRegular : Packet9TelescopeRegularity w u F (jointStop w) :=
      ⟨hv, hreg.1, hreg.2, hterm⟩
    have hScalar : (fun a => packet9PreparedShellCoordinates w u F j a ∅) =ᶠ[𝓝 0]
        (fun _ => 0) :=
      packet9PreparedShellCoordinates_scalar_eventually_zero w u J j hj.le hRegular
    have ha := hScalar.eq_of_nhds
    have hb := hBase i u j L hL M F H κ t hj (hg j hj).1 (hg j hj).2
      (staged_side_ge_one_before_stop w hD j hj) hH hκ ht ht₀' (hv (j + 1) hj)
      (hcap j hj) ha (PreparedTame w) (fun _ hx => hx)
    have hStep := packet9PreparedStepBounds_one_of_base w u F j hH (hg j hj).1 (hg j hj).2
      (PreparedTame w) (173 / 1200) hb y hy
    have hRate :=
      (stagedUnary_budget stagedWordConst_pos (stagedUnary_H0 stagedWordConst_pos hH)
        (le_refl (8 * (stagedWordConst / H ^ 2))) (le_refl (173 / 1200 : ℝ))).2
    exact hStep.trans (mul_le_mul_of_nonneg_right hRate
      (Finset.prod_nonneg fun _ _ => apply_nonneg _ _))
  · simpa only [c', ite_eq_right hOne] using hh j hj n (by omega) y hy

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
