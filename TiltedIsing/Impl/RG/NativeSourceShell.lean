-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeLatticeInputs
public import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
public import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import Mathlib.Tactic

/-!
# L1--L3 from ONE native statement of `lem:source-shell-summability`

`T.SourceShellSummability` is the exact analogue, at the native member `T`, of the
statement `SourceShellSummabilityStatementAt` (`CoefficientRgSourceFunctionalSeries.lean`,
Lemma 5.33 [`lem:source-shell-summability`]) with the first-step data replaced by the native
data: the chart `T.native`, the shells `T.shells`, the prescribed history `T.prescription`, the
compensated interaction `T.compensated`, the source-only scale terms `T.shellSource j` (built from
`T.sourceField`, i.e. from the corrected endpoint `T.correctedSource`) and the ultraviolet source
`T.uvSource` (the first-integration term plus the connected correction of the outer-to-native
covariance).

PROVEN here (from this one statement, by the argument used at the honeycomb member): L2 `T.ShellPointwise`, L3 `T.UVPointwise`, L1 `T.ShellSeries`
of `NativeLatticeInputs.lean`.

This statement is not proved here. A proof needs: (a) the marked norm of `T.bulk` at a
POSITIVE source radius (the member `T.marked` carries it at source radius `0` only), which gives
the first-integration part of `T.uvSource` through
`coefficientRgUltraviolet_tuple_le_of_markedNorm` (`CoefficientRgSourceUltravioletMarkedTaylor.lean`);
(b) a tuple bound and a Taylor series for the connected-correction summand of `T.uvSource`
(`connectedScalar g outer`); for the selected trajectories the bound is
`s8Stopped_uvCorrection_of_receiverGuards_and_markedBudget`, and `uvSource_hasPowerSeries_of_correctionBound`
(`CriticalFlowNativeUVSourceAnalytic.lean`) turns such a bound into the Taylor series; (c) the source-only shell kernels of the
corrected source `T.sourceField`. A natural route is the proof of
`lem:source-shell-summability` run at the corrected source.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51 Transfer

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **`lem:source-shell-summability` at the native member** (Lemma 5.33 [`lem:source-shell-summability`]; the text of
`SourceShellSummabilityStatementAt` with the native data). There are `C, c, r₀ > 0` and symmetric
ordered Taylor kernels `W j m` of the source-only scale terms `T.shellSource j` and `Wuv m` of
`T.uvSource` (no `m = 0` term) with the pointwise, two-source and ultraviolet bounds and the Taylor
expansions on the source polydisc of radius `r₀` of every finite edge set. -/
def SourceShellSummability (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  ∃ (C c r₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
  ∃ (W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    (Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ),
    (∀ j m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)), W j m (e ∘ σ) = W j m e) ∧
    (∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)), Wuv m (e ∘ σ) = Wuv m e) ∧
    (∀ j e, W j 0 e = 0) ∧ (∀ e, Wuv 0 e = 0) ∧
    (∀ j m e, ‖W j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      Real.exp (-c * Real.sqrt
        (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e))) ∧
    (∀ j e, ‖W j 2 e‖ ≤ C * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
      Real.exp (-c * Real.sqrt
        (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e))) ∧
    (∀ m e, ‖Wuv m e‖ ≤ C ^ m *
      Real.exp (-c * Real.sqrt
        (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e))) ∧
    (∀ e, ‖Wuv 2 e‖ ≤ C *
      (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
      Real.exp (-c * Real.sqrt
        (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e))) ∧
    ∀ (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E), ‖A‖ < r₀ →
      (∀ j, HasSum
        (fun m => coefficientRgSourceTaylorSum m (fun e => W j m (fun i => (e i).1)) A)
        (T.shellSource (E := E) j A)) ∧
      HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => Wuv m (fun i => (e i).1)) A)
        (T.uvSource (E := E) A)

end Packet8NativeTrajectoryAt

private theorem tupleReadout_eq_of_symmetric_expansion
    (G : (F : Finset CoefficientRgEdge) → CoefficientRgFiniteSource F → ℂ)
    (W : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hW : ∀ m e, ‖W m e‖ ≤ C ^ m) (hW0 : ∀ e, W 0 e = 0)
    (hsym : ∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
      W m (e ∘ σ) = W m e)
    (hexp : ∀ F (A : CoefficientRgFiniteSource F), ‖A‖ < r →
      HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => W m (fun i => (e i).1)) A)
        (G F A))
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    coefficientRgSourceTupleReadout G e = W m e := by
  let F := coefficientRgSourceTupleSupport e
  let u (i : Fin m) : F := ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  let T : CoefficientRgSourceTaylorControl F (G F) (fun _ _ => 0) :=
    { kernel := fun _ _ _ => 0
      uvKernel := fun k v => W k (fun i => (v i).1)
      C := C
      C_pos := hC
      r₀ := r
      r₀_pos := hr
      kernel_bound := fun _ k _ => by
        rw [norm_zero]
        exact mul_nonneg (pow_nonneg hC.le k) (Real.rpow_nonneg two_pos.le _)
      uvKernel_bound := fun k v => hW k (fun i => (v i).1)
      kernel_zero := fun _ _ => rfl
      uvKernel_zero := fun v => hW0 (fun i => (v i).1)
      expansion := by simp [coefficientRgSourceTaylorSum]
      uvExpansion := hexp F }
  have h := T.iteratedFDeriv_limit_single m u
  have hsum (σ : Equiv.Perm (Fin m)) :
      T.coefficient m (fun i => u (σ i)) = W m e := by
    change W m (e ∘ σ) + ∑' _ : ℕ, (0 : ℂ) = W m e
    simp [hsym]
  have hlimit : coefficientRgSourceSeriesLimit (G F) (fun _ _ => 0) = G F := by
    funext A
    simp [coefficientRgSourceSeriesLimit]
  rw [hlimit] at h
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at h
  change coefficientRgSourceTaylorReadout (G F) u = _
  have hf : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  rw [coefficientRgSourceTaylorReadout, h, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]

private theorem two_rpow_neg_three_mul_div_four_le_one (j : ℕ) :
    (2 : ℝ) ^ (-(3 : ℝ) * j / 4) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)

/-- The shell kernels are bounded by `C ^ m`: `2^{-3j/4} ≤ 1` and the exponential is `≤ 1`. -/
private theorem pow_bound_of_decay {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {m j : ℕ} {S : ℝ} {z : ℂ}
    (h : ‖z‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * Real.exp (-c * Real.sqrt S)) :
    ‖z‖ ≤ C ^ m :=
  h.trans ((mul_exp_neg_sqrt_le (by positivity) hc.le).trans
    (mul_le_of_le_one_right (by positivity) (two_rpow_neg_three_mul_div_four_le_one j)))

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
variable {T : Packet8NativeTrajectoryAt hb hx w d}

/-- **(L2) from the native statement.** -/
theorem SourceShellSummability.shellPointwise (h : T.SourceShellSummability) :
    T.ShellPointwise := by
  obtain ⟨C, c, r, hC, hc, hr, W, Wuv, hWsym, hUsym, hW0, hU0, hWb, hWtwo, hUb, hUtwo, hexp⟩ := h
  have hG (j : ℕ) (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e = W j 2 e :=
    tupleReadout_eq_of_symmetric_expansion _ (W j) hC hr
      (fun m e => pow_bound_of_decay hC hc (hWb j m e)) (hW0 j) (hWsym j)
      (fun E A hA => (hexp E A hA).1 j) e
  refine ⟨2 * C, c, by positivity, hc, fun j e => ?_⟩
  change ‖2 * coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e‖ ≤ _
  rw [hG, norm_mul, Complex.norm_two]
  calc 2 * ‖W j 2 e‖ ≤ 2 * (C * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
        Real.exp (-c * Real.sqrt
          (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e))) :=
        mul_le_mul_of_nonneg_left (hWtwo j e) (by norm_num)
    _ = _ := by ring

/-- **(L3) from the native statement.** -/
theorem SourceShellSummability.uvPointwise (h : T.SourceShellSummability) :
    T.UVPointwise := by
  obtain ⟨C, c, r, hC, hc, hr, W, Wuv, hWsym, hUsym, hW0, hU0, hWb, hWtwo, hUb, hUtwo, hexp⟩ := h
  have hU (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e = Wuv 2 e :=
    tupleReadout_eq_of_symmetric_expansion (fun E => T.uvSource (E := E)) Wuv hC hr
      (fun m e => (hUb m e).trans (mul_exp_neg_sqrt_le (by positivity) hc.le)) hU0 hUsym
      (fun E A hA => (hexp E A hA).2) e
  refine ⟨2 * C, c, by positivity, hc, fun e => ?_⟩
  change ‖2 * coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e‖ ≤ _
  rw [hU, norm_mul, Complex.norm_two]
  calc 2 * ‖Wuv 2 e‖ ≤ 2 * (C *
        (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
        Real.exp (-c * Real.sqrt
          (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e))) :=
        mul_le_mul_of_nonneg_left (hUtwo e) (by norm_num)
    _ = _ := by ring

/-- **(L1) from the native statement**: the response is the ultraviolet pair plus the series of
shell pairs (the second derivative of the source series at zero, from the Taylor control of the
finite edge set of the tuple). -/
theorem SourceShellSummability.shellSeries (h : T.SourceShellSummability) : T.ShellSeries := by
  obtain ⟨C, c, r, hC, hc, hr, W, Wuv, hWsym, hUsym, hW0, hU0, hWb, hWtwo, hUb, hUtwo, hexp⟩ := h
  intro t
  have hbound : ∀ j m e, ‖W j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) := fun j m e =>
    (hWb j m e).trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  have hUV : ∀ m e, ‖Wuv m e‖ ≤ C ^ m := fun m e => (hUb m e).trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  have hU (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e = Wuv 2 e :=
    tupleReadout_eq_of_symmetric_expansion (fun E => T.uvSource (E := E)) Wuv hC hr hUV hU0 hUsym
      (fun E A hA => (hexp E A hA).2) e
  have hG (j : ℕ) (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e = W j 2 e :=
    tupleReadout_eq_of_symmetric_expansion _ (W j) hC hr
      (fun m e => pow_bound_of_decay hC hc (hWb j m e)) (hW0 j) (hWsym j)
      (fun E A hA => (hexp E A hA).1 j) e
  let E := coefficientRgSourceTupleSupport t
  let u (i : Fin 2) : E := ⟨t i, mem_coefficientRgEdgeTupleSupport t i⟩
  let Tc : CoefficientRgSourceTaylorControl E (T.uvSource (E := E))
      (fun j => T.shellSource (E := E) j) :=
    coefficientRgSourceTaylorControlOfKernels W Wuv C r hC hr (fun j m e => hbound j m e) hUV hW0
      hU0 (hexp E)
  have h2 := Tc.iteratedFDeriv_limit_single 2 u
  have hσ (σ : Equiv.Perm (Fin 2)) :
      Tc.coefficient 2 (fun i => u (σ i)) = Wuv 2 t + ∑' j, W j 2 t := by
    change Wuv 2 (t ∘ σ) + ∑' j, W j 2 (t ∘ σ) = _
    rw [hUsym]
    simp_rw [hWsym]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat] at h2
  have hresp : T.responsePair t = 2 * ((Nat.factorial 2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2
      (coefficientRgSourceSeriesLimit (T.uvSource (E := E)) (fun j => T.shellSource (E := E) j))
      0 (fun i => Pi.single (u i) (1 : ℂ))) := rfl
  have hpair : ∀ j, T.shellPair j t = 2 * W j 2 t := fun j => by
    change 2 * coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) t = _
    rw [hG]
  have huv : T.uvPair t = 2 * Wuv 2 t := by
    change 2 * coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) t = _
    rw [hU]
  rw [hresp, h2, huv]
  simp_rw [hpair]
  rw [tsum_mul_left, Nat.factorial_two]
  push_cast
  ring

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

end
