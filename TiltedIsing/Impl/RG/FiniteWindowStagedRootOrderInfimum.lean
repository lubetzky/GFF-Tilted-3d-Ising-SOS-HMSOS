-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootOrderLists
public import TiltedIsing.Impl.RG.FiniteWindowStagedMaskWords
import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Presentation infima for the regular scalar root -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private theorem stagedRoot_iInf_pow {ι : Type*} [Nonempty ι] (a : ι → ℝ≥0∞) (n : ℕ) :
    (⨅ i, a i)^n = ⨅ i, (a i)^n := by
  cases n with
  | zero => simp
  | succ n =>
    exact Monotone.map_iInf_of_continuousAt ((ENNReal.continuous_pow (n+1)).continuousAt)
      (fun _ _ h => pow_le_pow_left' h (n+1)) (by simp)

/-- With at least one localized direction and two vertices, the connected
scalar order has a geometric ordinary factor and the actual staged
seminorm on each occurrence of the diagonal direction. -/
theorem stagedRootOrder_scalar_le_of_ordinaryCap_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        ‖ζ‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
        ∀ H κ t : ℝ, 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ → 0 ≤ t →
        ∀ X Y : PreparedCoords w, Y ∈ PreparedTame w →
          stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
        ∀ k p : ℕ, 0 < k → 2 ≤ k+p →
          let z := Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X)
          ‖(((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹) *
            stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (k+p) z‖ ≤
            ((k.factorial : ℝ) * (stagedSeminormOf w H j Y)^k) *
              ((p+k).choose k * (A*t)^p) := by
  classical
  obtain ⟨A, hA, hPrice⟩ := stagedRootOrder_scalar_le_of_presentations_atPrescribedRatio P
  refine ⟨A, hA, ?_⟩
  intro i ζ j L hL N w hz hs H κ t hH hκ ht X Y hY hCap k p hk hkp z
  let PX := { l : List (StagedTerm w) // stagedOrdinaryListValue l = X }
  let PY := { l : List (StagedTerm w) // stagedListValue l = stagedLowModeProjection w Y }
  let cX (l : PX) := (l.val.map fun u => ‖u.coeff‖ₑ * stagedOrdinaryMass w H κ j u.dirs u.kernel).sum
  let cY (l : PY) := stagedListMass H j l.val
  let Xmass := stagedOrdinaryNuExt w H κ j X
  let Ymass := stagedNuExt w H j (stagedLowModeProjection w Y)
  have hXi : Xmass = ⨅ l : PX, cX l := by
    dsimp only [Xmass, stagedOrdinaryNuExt, PX, cX]
    rw [iInf_subtype']
  have hYi : Ymass = ⨅ l : PY, cY l := by
    dsimp only [Ymass, stagedNuExt, PY, cY]
    rw [iInf_subtype']
  have hXfin : Xmass ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCap
  have hYfin : Ymass ≠ ⊤ := packet9StagedPresentationSpans H w j Y
  letI : Nonempty PX := by
    by_contra hn
    letI : IsEmpty PX := not_nonempty_iff.mp hn
    exact hXfin (hXi.trans (iInf_of_empty cX))
  letI : Nonempty PY := by
    by_contra hn
    letI : IsEmpty PY := not_nonempty_iff.mp hn
    exact hYfin (hYi.trans (iInf_of_empty cY))
  let C : ℝ := (k.factorial : ℝ) * ((p+k).choose k : ℝ) * A^p
  let a := (((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹) *
    stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (k+p) z
  let price := ‖a‖ₑ
  have hEach (lY : PY) (lX : PX) :
      price ≤ ENNReal.ofReal C * ((cY lY)^k * (cX lX)^p) := by
    let z' := Fin.append (fun _ : Fin k => stagedListValue lY.val)
      (fun _ : Fin p => stagedOrdinaryListValue lX.val)
    have hSub (a : Fin (k+p)) : substitute (packet9ShellOfCoordinates (z' a)) =
        substitute (packet9ShellOfCoordinates (z a)) := by
      refine Fin.addCases (fun d => ?_) (fun d => ?_) a
      · simp only [z, z', Fin.append_left, lY.property]
        exact (staged_substitute_shell_proj w Y hY).symm
      · simp only [z, z', Fin.append_right, lX.property]
    have hV : (((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹) *
        stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (k+p) z' = a := by
      simp only [a, stagedCumulantTestWithCovariance_apply, hSub]
    have h := hPrice i ζ j L hL N hz hs H κ hH hκ k p hk hkp lY.val lX.val
    dsimp only at h
    change ‖(((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹) *
      stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (k+p) z'‖ₑ ≤ _ at h
    rw [hV] at h
    exact h
  have hInfX (lY : PY) : price ≤ (ENNReal.ofReal C * (cY lY)^k) * Xmass^p := by
    have hFin : ENNReal.ofReal C * (cY lY)^k ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (stagedListMass_ne_top H j lY.val))
    rw [hXi, stagedRoot_iInf_pow, ENNReal.mul_iInf (by simp [hFin])]
    exact le_iInf fun lX => by rw [mul_assoc]; exact hEach lY lX
  have hInfY : price ≤ (ENNReal.ofReal C * Xmass^p) * Ymass^k := by
    have hFin : ENNReal.ofReal C * Xmass^p ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hXfin)
    rw [hYi, stagedRoot_iInf_pow, ENNReal.mul_iInf (by simp [hFin])]
    exact le_iInf fun lY => (hInfX lY).trans_eq (by ac_rfl)
  have hBound := hInfY.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hCap p)) le_rfl)
  have hSem : Ymass = ENNReal.ofReal (stagedSeminormOf w H j Y) := by
    rw [stagedSeminormOf_apply, ← ENNReal.ofReal_toReal hYfin]
  rw [hSem, ← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_pow (apply_nonneg _ _)] at hBound
  have hC : 0 ≤ C := by
    have hA' := zero_le_one.trans hA
    unfold C
    positivity
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg ht _))] at hBound
  have hEq : C * t^p * (stagedSeminormOf w H j Y)^k =
      ((k.factorial : ℝ) * (stagedSeminormOf w H j Y)^k) * ((p+k).choose k * (A*t)^p) := by
    unfold C
    rw [mul_pow]
    ring
  have hFinal := hBound.trans_eq (congrArg ENNReal.ofReal hEq)
  rw [show price = ENNReal.ofReal ‖a‖ from (ofReal_norm a).symm] at hFinal
  have hRhs : 0 ≤ ((k.factorial : ℝ) * (stagedSeminormOf w H j Y)^k) *
      ((p+k).choose k * (A*t)^p) := by positivity
  simpa only [ENNReal.toReal_ofReal (norm_nonneg a), ENNReal.toReal_ofReal hRhs] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hFinal

/-- With at least one localized direction and two vertices, the connected
scalar order has a geometric ordinary factor and the actual staged
seminorm on each occurrence of the diagonal direction. -/
theorem stagedRootOrder_scalar_le_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
        ∀ H κ t : ℝ, 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ → 0 ≤ t →
        ∀ X Y : PreparedCoords w, Y ∈ PreparedTame w →
          stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
        ∀ k p : ℕ, 0 < k → 2 ≤ k+p →
          let z := Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X)
          ‖(((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹) *
            stagedCumulantTest w g j ∅ (k+p) z‖ ≤
            ((k.factorial : ℝ) * (stagedSeminormOf w H j Y)^k) *
              ((p+k).choose k * (A*t)^p) := by
  obtain ⟨A, hA, hPrice⟩ := stagedRootOrder_scalar_le_of_ordinaryCap_atPrescribedRatio P
  refine ⟨A, hA, ?_⟩
  intro i g j L hL N w
  exact hPrice i (zAt w g j) j L hL N

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
