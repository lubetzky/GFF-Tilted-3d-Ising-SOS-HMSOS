-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeSourceShell
import Mathlib.Tactic

/-!
# Corrected source-shell statement with an edge-set radius

This sibling keeps the uniform kernel constants and tuple bounds of
`Packet8NativeTrajectoryAt.SourceShellSummability`, while allowing the Taylor
radius to depend on the finite marked edge set. For a fixed `E`, its one radius
works for every source `A` on that set and for every shell and the UV term.

The shell-induction construction can use
`r_E = min (r / 2) (1 / (4 * C * (|E| + 1)))` after the uniform coefficient
bounds are established; this file states the corrected target and derives
L1--L3 from it. It does not claim the corrected-source producer estimate.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51 Transfer

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **`lem:source-shell-summability` at the native member, with the 
edge-set radius.** The common constants and symmetric kernels control every
source tuple. For each finite edge set `E`, one positive radius controls the
Taylor expansions of all shell source terms and the full UV source on the
same source polydisc. -/
def SourceShellSummabilityByEdgeSet
    (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∃ (W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
      (Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ),
      (∀ j m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
        W j m (e ∘ σ) = W j m e) ∧
      (∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
        Wuv m (e ∘ σ) = Wuv m e) ∧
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
      ∀ (E : Finset CoefficientRgEdge), ∃ rE : ℝ, 0 < rE ∧
        ∀ (A : CoefficientRgFiniteSource E), ‖A‖ < rE →
          (∀ j, HasSum
            (fun m => coefficientRgSourceTaylorSum m
              (fun e => W j m (fun i => (e i).1)) A)
            (T.shellSource (E := E) j A)) ∧
          HasSum
            (fun m => coefficientRgSourceTaylorSum m
              (fun e => Wuv m (fun i => (e i).1)) A)
            (T.uvSource (E := E) A)

end Packet8NativeTrajectoryAt

private theorem tupleReadout_eq_of_symmetric_expansion_byEdgeSet
    (G : (F : Finset CoefficientRgEdge) → CoefficientRgFiniteSource F → ℂ)
    (W : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    {C : ℝ} (hC : 0 < C)
    (hW : ∀ m e, ‖W m e‖ ≤ C ^ m) (hW0 : ∀ e, W 0 e = 0)
    (hsym : ∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
      W m (e ∘ σ) = W m e)
    (hexp : ∀ F, ∃ r : ℝ, 0 < r ∧ ∀ A : CoefficientRgFiniteSource F,
      ‖A‖ < r → HasSum
        (fun m => coefficientRgSourceTaylorSum m
          (fun e => W m (fun i => (e i).1)) A) (G F A))
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    coefficientRgSourceTupleReadout G e = W m e := by
  let F := coefficientRgSourceTupleSupport e
  obtain ⟨r, hr, hExp⟩ := hexp F
  let u (i : Fin m) : F :=
    ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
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
      uvKernel_bound := fun k e => hW k (fun i => (e i).1)
      kernel_zero := fun _ _ => rfl
      uvKernel_zero := fun e => hW0 (fun i => (e i).1)
      expansion := by simp [coefficientRgSourceTaylorSum]
      uvExpansion := hExp }
  have h := T.iteratedFDeriv_limit_single m u
  have hsum (σ : Equiv.Perm (Fin m)) :
      T.coefficient m (fun i => u (σ i)) = W m e := by
    change W m (e ∘ σ) + ∑' _ : ℕ, (0 : ℂ) = W m e
    simp [hsym]
  have hlimit : coefficientRgSourceSeriesLimit (G F) (fun _ _ => 0) = G F := by
    funext A
    simp [coefficientRgSourceSeriesLimit]
  rw [hlimit] at h
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h
  change coefficientRgSourceTaylorReadout (G F) u = _
  have hf : (Nat.factorial m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero m)
  rw [coefficientRgSourceTaylorReadout, h, ← mul_assoc,
    inv_mul_cancel₀ hf, one_mul]

private theorem two_rpow_neg_three_mul_div_four_le_one_byEdgeSet (j : ℕ) :
    (2 : ℝ) ^ (-(3 : ℝ) * j / 4) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)

private theorem pow_bound_of_decay_byEdgeSet {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) {m j : ℕ} {S : ℝ} {z : ℂ}
    (h : ‖z‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      Real.exp (-c * Real.sqrt S)) : ‖z‖ ≤ C ^ m := by
  exact h.trans ((mul_exp_neg_sqrt_le (by positivity) hc.le).trans
    (mul_le_of_le_one_right (by positivity)
      (two_rpow_neg_three_mul_div_four_le_one_byEdgeSet j)))

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights} {d : ℝ}
variable {T : Packet8NativeTrajectoryAt hb hx w d}

/-- L2 from the radius-by-edge-set native source-shell statement. -/
theorem SourceShellSummabilityByEdgeSet.shellPointwise
    (h : T.SourceShellSummabilityByEdgeSet) : T.ShellPointwise := by
  obtain ⟨C, c, hC, hc, W, Wuv, hWsym, hUsym, hW0, hU0,
    hWb, hWtwo, hUb, hUtwo, hexp⟩ := h
  have hExp (j : ℕ) : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => W j m (fun i => (e i).1)) A)
          (T.shellSource (E := E) j A) := by
    intro E
    obtain ⟨r, hr, hA⟩ := hexp E
    exact ⟨r, hr, fun A hAr => (hA A hAr).1 j⟩
  have hG (j : ℕ) (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e = W j 2 e :=
    tupleReadout_eq_of_symmetric_expansion_byEdgeSet
      (fun E => T.shellSource (E := E) j) (W j) hC
      (fun m e => pow_bound_of_decay_byEdgeSet hC hc (hWb j m e))
      (hW0 j) (hWsym j) (hExp j) e
  refine ⟨2 * C, c, by positivity, hc, fun j e => ?_⟩
  change ‖2 * coefficientRgSourceTupleReadout
    (fun E => T.shellSource (E := E) j) e‖ ≤ _
  rw [hG, norm_mul, Complex.norm_two]
  calc
    2 * ‖W j 2 e‖ ≤ 2 * (C * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^
          (-(3 / 4 : ℝ)) * Real.exp (-c * Real.sqrt
            (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e))) :=
      mul_le_mul_of_nonneg_left (hWtwo j e) (by norm_num)
    _ = _ := by ring

/-- L3 from the radius-by-edge-set native source-shell statement. -/
theorem SourceShellSummabilityByEdgeSet.uvPointwise
    (h : T.SourceShellSummabilityByEdgeSet) : T.UVPointwise := by
  obtain ⟨C, c, hC, hc, W, Wuv, hWsym, hUsym, hW0, hU0,
    hWb, hWtwo, hUb, hUtwo, hexp⟩ := h
  have hUexp : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => Wuv m (fun i => (e i).1)) A)
          (T.uvSource (E := E) A) := by
    intro E
    obtain ⟨r, hr, hA⟩ := hexp E
    exact ⟨r, hr, fun A hAr => hA A hAr |>.2⟩
  have hU (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e = Wuv 2 e :=
    tupleReadout_eq_of_symmetric_expansion_byEdgeSet
      (fun E => T.uvSource (E := E)) Wuv hC
      (fun m e => (hUb m e).trans
        (mul_exp_neg_sqrt_le (by positivity) hc.le))
      hU0 hUsym hUexp e
  refine ⟨2 * C, c, by positivity, hc, fun e => ?_⟩
  change ‖2 * coefficientRgSourceTupleReadout
    (fun E => T.uvSource (E := E)) e‖ ≤ _
  rw [hU, norm_mul, Complex.norm_two]
  calc
    2 * ‖Wuv 2 e‖ ≤ 2 * (C *
        (1 + infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e) ^
          (-(3 / 4 : ℝ)) * Real.exp (-c * Real.sqrt
            (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e))) :=
      mul_le_mul_of_nonneg_left (hUtwo e) (by norm_num)
    _ = _ := by ring

/-- L1 from the radius-by-edge-set native source-shell statement. -/
theorem SourceShellSummabilityByEdgeSet.shellSeries
    (h : T.SourceShellSummabilityByEdgeSet) : T.ShellSeries := by
  obtain ⟨C, c, hC, hc, W, Wuv, hWsym, hUsym, hW0, hU0,
    hWb, hWtwo, hUb, hUtwo, hexp⟩ := h
  intro t
  have hbound : ∀ j m e, ‖W j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) :=
    fun j m e => (hWb j m e).trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  have hUV : ∀ m e, ‖Wuv m e‖ ≤ C ^ m :=
    fun m e => (hUb m e).trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  let E := coefficientRgSourceTupleSupport t
  obtain ⟨rE, hrE, hExp⟩ := hexp E
  have hU (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun F => T.uvSource (E := F)) e = Wuv 2 e := by
    have hUexp : ∀ F, ∃ r : ℝ, 0 < r ∧
        ∀ A : CoefficientRgFiniteSource F, ‖A‖ < r →
          HasSum (fun m => coefficientRgSourceTaylorSum m
            (fun e => Wuv m (fun i => (e i).1)) A)
            (T.uvSource (E := F) A) := by
      intro F
      obtain ⟨r, hr, hA⟩ := hexp F
      exact ⟨r, hr, fun A hAr => (hA A hAr).2⟩
    exact tupleReadout_eq_of_symmetric_expansion_byEdgeSet
      (fun F => T.uvSource (E := F)) Wuv hC hUV hU0 hUsym hUexp e
  have hG (j : ℕ) (e : Fin 2 → CoefficientRgEdge) :
      coefficientRgSourceTupleReadout (fun F => T.shellSource (E := F) j) e = W j 2 e := by
    have hGexp : ∀ F, ∃ r : ℝ, 0 < r ∧
        ∀ A : CoefficientRgFiniteSource F, ‖A‖ < r →
          HasSum (fun m => coefficientRgSourceTaylorSum m
            (fun e => W j m (fun i => (e i).1)) A)
            (T.shellSource (E := F) j A) := by
      intro F
      obtain ⟨r, hr, hA⟩ := hexp F
      exact ⟨r, hr, fun A hAr => (hA A hAr).1 j⟩
    exact tupleReadout_eq_of_symmetric_expansion_byEdgeSet
      (fun F => T.shellSource (E := F) j) (W j) hC
      (fun m e => pow_bound_of_decay_byEdgeSet hC hc (hWb j m e))
      (hW0 j) (hWsym j) hGexp e
  let u (i : Fin 2) : E := ⟨t i, mem_coefficientRgEdgeTupleSupport t i⟩
  let Tc : CoefficientRgSourceTaylorControl E (T.uvSource (E := E))
      (fun j => T.shellSource (E := E) j) :=
    coefficientRgSourceTaylorControlOfKernels W Wuv C rE hC hrE hbound hUV
      hW0 hU0 hExp
  have h2 := Tc.iteratedFDeriv_limit_single 2 u
  have hσ (σ : Equiv.Perm (Fin 2)) :
      Tc.coefficient 2 (fun i => u (σ i)) = Wuv 2 t + ∑' j, W j 2 t := by
    change Wuv 2 (t ∘ σ) + ∑' j, W j 2 (t ∘ σ) = _
    rw [hUsym]
    simp_rw [hWsym]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial_two, nsmul_eq_mul] at h2
  have hresp : T.responsePair t = 2 * ((Nat.factorial 2 : ℂ)⁻¹ *
      iteratedFDeriv ℂ 2
        (coefficientRgSourceSeriesLimit (T.uvSource (E := E))
          (fun j => T.shellSource (E := E) j))
        0 (fun i => Pi.single (u i) (1 : ℂ))) := rfl
  have hpair : ∀ j, T.shellPair j t = 2 * W j 2 t := fun j => by
    change 2 * coefficientRgSourceTupleReadout
      (fun F => T.shellSource (E := F) j) t = _
    rw [hG]
  have huv : T.uvPair t = 2 * Wuv 2 t := by
    change 2 * coefficientRgSourceTupleReadout
      (fun F => T.uvSource (E := F)) t = _
    rw [hU]
  rw [hresp, h2, huv]
  simp_rw [hpair]
  rw [tsum_mul_left, Nat.factorial_two]
  push_cast
  ring

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

end
