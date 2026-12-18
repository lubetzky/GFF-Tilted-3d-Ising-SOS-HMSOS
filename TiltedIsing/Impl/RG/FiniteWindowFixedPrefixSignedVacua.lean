-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import TiltedIsing.Impl.Reference.C3FixedStopGaussian
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Nonzero signed shell vacua after removing the UV cutoff at fixed period -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable local instance fixedPrefixFinite (n : ℕ) : FiniteDimensional ℂ (Alg n) :=
  Module.Finite.of_basis (basis n)

noncomputable local instance fixedPrefixNormedRing (n : ℕ) : NormedRing (Alg n) :=
  firstSourceFiniteAlgebraNormedRing (Alg n)

noncomputable local instance fixedPrefixNormedAlgebra (n : ℕ) : NormedAlgebra ℂ (Alg n) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg n)

local instance fixedPrefixAddGroup (n : ℕ) : IsTopologicalAddGroup (Alg n) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance fixedPrefixSMul (n : ℕ) : ContinuousSMul ℂ (Alg n) :=
  (IsBoundedSMul.of_norm_smul_le (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Alg n))).continuousSMul

local instance fixedPrefixContinuousMul (n : ℕ) : ContinuousMul (Alg n) :=
  NonUnitalSeminormedRing.toContinuousMul

private theorem fixedPrefix_varyingLinear_tendsto {n : ℕ}
    {A : ℕ → Alg n →ₗ[ℂ] Alg n} {B : Alg n →ₗ[ℂ] Alg n}
    {X : ℕ → Alg n} {Y : Alg n} (hX : Tendsto X atTop (𝓝 Y))
    (hA : ∀ S, Tendsto (fun M => A M (basis n S)) atTop (𝓝 (B (basis n S)))) :
    Tendsto (fun M => A M (X M)) atTop (𝓝 (B Y)) := by
  have hExpand (T : Alg n →ₗ[ℂ] Alg n) (V : Alg n) :
      T V = ∑ S, (basis n).coord S V • T (basis n S) := by
    conv_lhs => rw [← (basis n).sum_repr V]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  simp only [show (fun M => A M (X M)) = _ from funext (fun M => hExpand (A M) (X M)),
    hExpand B Y]
  exact tendsto_finsetSum _ fun S _ =>
    (((basis n).coord S).continuous_of_finiteDimensional.tendsto _ |>.comp hX).smul (hA S)

private theorem fixedPrefix_step_tendsto (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    {Z : ℕ → ℂ} {z : ℂ} {X : ℕ → Alg (irDim c L)} {Y : Alg (irDim c L)}
    (hZ : Tendsto Z atTop (𝓝 z)) (hz : ‖z‖ ≤ 1 / 2) (hX : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun M => integrate (P.shellCovariance c L j (Z M))
      (gmt20NativeShellInput P c L (Z M) (X M))) atTop
      (𝓝 (integrate (P.shellCovariance c L j z) (gmt20NativeShellInput P c L z Y))) := by
  have hz' := hz.trans_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  have hField : 1 + z ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    simpa only [add_sub_cancel_left] using hz'
  have hInv := (tendsto_const_nhds.add hZ).inv₀ hField
  let K (r : ℂ) := localQuadratic c L (fun _ => 0) (fun w =>
    (r * Complex.I * P.sqrtDisc, -r * ((w : ℤ) : ℂ) * P.sqrtDisc))
  have hK : Tendsto (fun M => K (Z M)) atTop (𝓝 (K z)) := by
    unfold K localQuadratic
    refine tendsto_const_nhds.smul (tendsto_finsetSum _ fun n _ => ?_)
    refine tendsto_finsetSum _ fun w _ => Tendsto.smul ?_ tendsto_const_nhds
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul ((hZ.mul
      tendsto_const_nhds).mul tendsto_const_nhds))).add
        (tendsto_const_nhds.mul ((hZ.neg.mul tendsto_const_nhds).mul tendsto_const_nhds))
  have hPrepared : Tendsto (fun M => gmt20NativeShellInput P c L (Z M) (X M))
      atTop (𝓝 (gmt20NativeShellInput P c L z Y)) := by
    change Tendsto (fun M => rescaleEven (1 + Z M)⁻¹ (X M - K (Z M))) atTop
      (𝓝 (rescaleEven (1 + z)⁻¹ (Y - K z)))
    apply fixedPrefix_varyingLinear_tendsto (hX.sub hK)
    intro S
    simp only [rescaleEven, Module.Basis.constr_basis]
    exact (hInv.pow _).smul tendsto_const_nhds
  have hSub := ((substitute (m := irDim c L)).toLinearMap.continuous_of_finiteDimensional.tendsto
    _).comp hPrepared
  have hExp := tendsto_finsetSum (Finset.range (4 * irDim c L + 2)) fun k _ =>
    (tendsto_const_nhds (x := ((k.factorial : ℂ)⁻¹))).smul (hSub.pow k)
  unfold integrate
  apply fixedPrefix_varyingLinear_tendsto hExp
  intro S
  simp only [partialWick, Module.Basis.constr_basis]
  split_ifs
  · refine Tendsto.smul (tendsto_finsetProd _ fun i _ => ?_) tendsto_const_nhds
    unfold GMT20Parameters.shellCovariance absorbedShell
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (tendsto_const_nhds.add hZ)).div
      (tendsto_const_nhds.add (hZ.mul tendsto_const_nhds))
      (packet7C3_ratioGuard P c j z hz' _))).div_const _
  · exact tendsto_const_nhds

private theorem fixedPrefix_tendsto_of_coordinates {n : ℕ} {X : ℕ → Alg n} {Y : Alg n}
    (h : ∀ S, Tendsto (fun M => (basis n).coord S (X M)) atTop (𝓝 ((basis n).coord S Y))) :
    Tendsto X atTop (𝓝 Y) := by
  have hExpand (V : Alg n) : (∑ S, (basis n).coord S V • basis n S) = V := by
    simpa only [Module.Basis.coord_apply] using (basis n).sum_repr V
  have hSum : Tendsto (fun M => ∑ S, (basis n).coord S (X M) • basis n S)
      atTop (𝓝 (∑ S, (basis n).coord S Y • basis n S)) :=
    tendsto_finsetSum _ fun S _ => (h S).smul (tendsto_const_nhds (x := basis n S))
  rw [hExpand Y] at hSum
  exact hSum.congr' (Eventually.of_forall fun M => hExpand (X M))

private theorem fixedPrefix_logNormalized_tendsto {n : ℕ} {X : ℕ → Alg n} {Y : Alg n}
    (hX : Tendsto X atTop (𝓝 Y)) (hY : scalarPart Y ≠ 0) :
    Tendsto (fun M => logNormalized (X M)) atTop (𝓝 (logNormalized Y)) := by
  have hScalar := ((scalarPart (m := n)).continuous_of_finiteDimensional.tendsto Y).comp hX
  have hBase := ((hScalar.inv₀ hY).smul hX).sub (tendsto_const_nhds (x := (1 : Alg n)))
  unfold logNormalized
  exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.smul (hBase.pow _)

private theorem fixedPrefix_tendsto_and_vacua {n H : ℕ}
    (weight : ℕ → ℕ → Alg n) (potential limitWeight : ℕ → Alg n)
    (hBase : Tendsto (fun M => logNormalized (weight M 0)) atTop (𝓝 (potential 0)))
    (hSucc : ∀ k, potential (k + 1) = logNormalized (limitWeight k))
    (hStep : ∀ k < H,
      Tendsto (fun M => logNormalized (weight M k)) atTop (𝓝 (potential k)) →
      Tendsto (fun M => weight M (k + 1)) atTop (𝓝 (limitWeight k)) ∧
        scalarPart (limitWeight k) ≠ 0) :
    (∀ k ≤ H, Tendsto (fun M => logNormalized (weight M k)) atTop (𝓝 (potential k))) ∧
      (∀ k < H, scalarPart (limitWeight k) ≠ 0) := by
  have hRun (k : ℕ) (hk : k ≤ H) :
      Tendsto (fun M => logNormalized (weight M k)) atTop (𝓝 (potential k)) := by
    induction k with
    | zero => exact hBase
    | succ k ih =>
      obtain ⟨hWeight, hVac⟩ := hStep k (by omega) (ih (by omega))
      rw [hSucc k]
      exact fixedPrefix_logNormalized_tendsto (n := n) hWeight hVac
  exact ⟨hRun, fun k hk => (hStep k hk (hRun k hk.le)).2⟩

/-- Coordinatewise cutoff convergence of the signed potential through a fixed
prefix, together with the nonvanishing of its receiving vacua. The signed
history uses the limiting ratios at the given period. -/
theorem packet9FixedPrefix_signedPotential_tendsto_and_vacua_of_finiteBounds
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (H : ℕ)
    {m : ℕ} (F : Fourier m) (z : ℕ → ℂ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
    let A (k : ℕ) : Alg (irDim c L) :=
      gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L 0
    (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
      (fun M => (basis (irDim c L)).coord S (logNormalized (W (w M) g F 0 0)))
      atTop (𝓝 ((basis (irDim c L)).coord S (A 0)))) →
    (∀ k < H, Tendsto (fun M => zAt (w M) g k) atTop (𝓝 (z k))) →
    (∀ᶠ M in atTop, ∀ k < H, ‖zAt (w M) g k‖ ≤ 1 / 2 ∧
      (1 / 2 : ℝ)^(4 * irDim c L + 1) ≤ ‖scalarPart (W (w M) g F (k + 1) 0)‖) →
    (∀ k ≤ H, ∀ S : Finset (Fin (4 * irDim c L)), Tendsto
      (fun M => (basis (irDim c L)).coord S (logNormalized (W (w M) g F k 0)))
      atTop (𝓝 ((basis (irDim c L)).coord S (A k)))) ∧
    (∀ k < H, scalarPart (integrate (P.shellCovariance c L k (z k))
      (gmt20NativeShellInput P c L (z k) (A k))) ≠ 0) := by
  intro c P w A hUV hZ hBound
  let X M k := logNormalized (W (w M) g F k 0)
  let Y k := integrate (P.shellCovariance c L k (z k))
    (gmt20NativeShellInput P c L (z k) (A k))
  have hStep (k : ℕ) (hk : k < H) (hX : Tendsto (fun M => X M k) atTop (𝓝 (A k))) :
      Tendsto (fun M => W (w M) g F (k + 1) 0) atTop (𝓝 (Y k)) ∧ scalarPart (Y k) ≠ 0 := by
    have hz : ‖z k‖ ≤ 1 / 2 := le_of_tendsto (hZ k hk).norm (hBound.mono fun _ h => (h k hk).1)
    have h := fixedPrefix_step_tendsto P c L k (hZ k hk) hz hX
    change Tendsto (fun M => W (w M) g F (k + 1) 0) atTop (𝓝 (Y k)) at h
    refine ⟨h, ?_⟩
    have hScalar := ((scalarPart (m := irDim c L)).continuous_of_finiteDimensional.tendsto
      (Y k)).comp h
    have hFloor := ge_of_tendsto hScalar.norm (hBound.mono fun _ hM => (hM k hk).2)
    exact norm_pos_iff.mp ((by positivity : 0 < (1 / 2 : ℝ)^(4 * irDim c L + 1)).trans_le hFloor)
  have hBase : Tendsto (fun M => X M 0) atTop (𝓝 (A 0)) :=
    fixedPrefix_tendsto_of_coordinates (n := irDim c L)
      (X := fun M => X M 0) (Y := A 0) (fun S => hUV S)
  obtain ⟨hRun, hVac⟩ := fixedPrefix_tendsto_and_vacua (n := irDim c L) (H := H)
    (fun M k => W (w M) g F k 0) A Y hBase (fun _ => rfl) hStep
  exact ⟨fun k hk S => (((basis _).coord S).continuous_of_finiteDimensional.tendsto _).comp
    (hRun k hk), hVac⟩

/-- The finite stopped vacua retain their positive lower bound at each fixed-period
cutoff limit. The signed history uses the limiting ratios at this period. -/
theorem packet9FixedPrefix_signedVacua_of_uvValue_and_finiteBounds
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (H : ℕ)
    {m : ℕ} (F : Fourier m) (z : ℕ → ℂ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
    let A (k : ℕ) : Alg (irDim c L) :=
      gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L 0
    (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
      (fun M => (basis (irDim c L)).coord S (logNormalized (W (w M) g F 0 0)))
      atTop (𝓝 ((basis (irDim c L)).coord S (A 0)))) →
    (∀ k < H, Tendsto (fun M => zAt (w M) g k) atTop (𝓝 (z k))) →
    (∀ᶠ M in atTop, ∀ k < H, ‖zAt (w M) g k‖ ≤ 1 / 2 ∧
      (1 / 2 : ℝ)^(4 * irDim c L + 1) ≤ ‖scalarPart (W (w M) g F (k + 1) 0)‖) →
    ∀ k < H, scalarPart (integrate (P.shellCovariance c L k (z k))
      (gmt20NativeShellInput P c L (z k) (A k))) ≠ 0 := by
  intro c P w A hUV hZ hBound
  exact (packet9FixedPrefix_signedPotential_tendsto_and_vacua_of_finiteBounds
    D g L hL H F z hUV hZ hBound).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
