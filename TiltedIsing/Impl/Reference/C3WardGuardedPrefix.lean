-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardDressedStep
public import TiltedIsing.Impl.Reference.C3WardEven
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic.Abel

/-! # A guarded finite prefix on the absorbed C.3 history

The ultraviolet and shell vacuum guards keep the ordinary action
scalar-free. Telescoping the signed two-label step then uses the same
ordinary and source histories at every fixed depth.
-/

public section

open Filter

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem wardRestart_scalar_zero_of_uvGuard
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P χ c v g L N) ≠ 0) :
    scalarPart (gmt20NativeUVRestart P χ c v g L) = 0 := by
  have hlim : limUnder atTop (fun N : ℤ =>
      (basis _).repr (logNormalized (gmt20NativeUVWeight P χ c v g L N)) ∅) = 0 := by
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [hUV] with N hN
    exact (scalarPart_logNormalized hN).symm
  simp only [gmt20NativeUVRestart, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : S = ∅
  · subst S
    rw [hlim, zero_mul]
  · have hz : scalarPart (basis (irDim c L) S) = 0 := by
      simp only [scalarPart, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right hs]
    rw [hz, mul_zero]

/-- The two labelled terminal scalar at zero stop equals the prefix
of signed shell scalars plus the terminal scalar at the chosen depth.
The guard covers the kinetic ratios and the actual vacuum coefficients
through the stop. -/
theorem packet7C3WardTestedTerminal_eq_prefix_add_of_guards
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (H : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z k := P.scalarRatio (limitLocalValues c (V k))
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    let W k := packet7C3WardAbsorbedWeight G g L k (A k)
    let T k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L k) (V k L) (A k)
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    (∀ k < H, ‖z k‖ < 1 ∧ scalarPart (W k).ordinary ≠ 0) →
    (∀ k ≤ H, scalarPart (T k).ordinary ≠ 0) →
    packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ 0 =
      (∑ k ∈ Finset.range H, packet7C3WardTestedShellScalar G g L ω₁ ω₂ a₁ a₂ k) +
        packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ H := by
  intro P c V z A W T hUV hW hT
  have hV (k : ℕ) (hk : k ≤ H) : scalarPart (V k L) = 0 := by
    cases k with
    | zero => exact wardRestart_scalar_zero_of_uvGuard P packet7C3UVProfile c packet7Gaussian g L hUV
    | succ k =>
      have hOrd : logNormalized (W k).ordinary = V (k + 1) L :=
        packet7C3WardAbsorbedWeight_ordinary G g L k (A k)
      exact (congrArg scalarPart hOrd).symm.trans (scalarPart_logNormalized (hW k hk).2)
  have hStep k (hk : k < H) :=
    packet7C3WardTestedTerminal_step_of_even_and_guards G g L hL ω₁ ω₂ a₁ a₂ k
      (hW k hk).1 (hV k hk.le) (packet7C3WardEvenIncomings G g L ω₁ ω₂ a₁ a₂ k)
      (hW k hk).2 (hT k hk.le) (hT (k+1) hk)
  have hPrefix (n : ℕ) (hn : n ≤ H) :
      packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ 0 =
        (∑ k ∈ Finset.range n, packet7C3WardTestedShellScalar G g L ω₁ ω₂ a₁ a₂ k) +
          packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (Nat.le_of_succ_le hn), hStep n hn, Finset.sum_range_succ]
      abel
  exact hPrefix H le_rfl

end TiltedIsing.Impl.Reference
