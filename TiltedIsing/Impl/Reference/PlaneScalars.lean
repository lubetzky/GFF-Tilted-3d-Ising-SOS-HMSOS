-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import Mathlib.Tactic

/-! # The product of the physical seed factors of the vertices of a Wick matching

Step (b4-datum). With `pf f = s² (√σ / s)^f`, `σ = s √Δ`
(`packet7C3SeedPhysicalFactor`), the product of the physical factors of the `r + 1` vertices of a
matching with `q` contracted pairs and external degree `N`, `∑ f_v = N + 2 q`, is
`pf N * (s²)^r * (√Δ / s)^q`: the constant `(s²)^r (√Δ / s)^q` of the plane identity
`planeRows_readout_eq_latticeDatum`. -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The product over the vertices of the physical seed factors. -/
theorem prod_packet7C3SeedPhysicalFactor (G : AdaptedInfraredCutoffData) {r : ℕ}
    (f : Fin (r + 1) → ℕ) (N q : ℕ) (h : ∑ v, f v = N + 2 * q) :
    ∏ v, packet7C3SeedPhysicalFactor G (f v) =
      packet7C3SeedPhysicalFactor G N * (((packet7InitialRadius G / 2) ^ 2) ^ r *
        ((packet7C3Parameters G).sqrtDisc / (packet7InitialRadius G / 2)) ^ q) := by
  have hs : 0 < packet7InitialRadius G / 2 := packet7C3PositionScale_pos G
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have hScale : infraredScale G.shell 0 = (packet7InitialRadius G / 2) *
      (packet7C3Parameters G).sqrtDisc := packet7C3SeedScale_eq G
  set s := packet7InitialRadius G / 2 with hsdef
  set x := Real.sqrt (infraredScale G.shell 0) / s with hx
  have hx2 : x ^ 2 = (packet7C3Parameters G).sqrtDisc / s := by
    rw [hx, div_pow, Real.sq_sqrt hσ.le, hScale]
    field_simp
  have hpf (n : ℕ) : packet7C3SeedPhysicalFactor G n = s ^ 2 * x ^ n := rfl
  simp only [hpf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, h, pow_add x N, pow_mul x 2 q, hx2, pow_succ]
  ring

/-- The complex form of `prod_packet7C3SeedPhysicalFactor`, with the constant written as in
`planeRows_readout_eq_latticeDatum`. -/
theorem prod_packet7C3SeedPhysicalFactor_complex (G : AdaptedInfraredCutoffData) {r : ℕ}
    (f : Fin (r + 1) → ℕ) (N q : ℕ) (h : ∑ v, f v = N + 2 * q) :
    ∏ v, (packet7C3SeedPhysicalFactor G (f v) : ℂ) =
      (packet7C3SeedPhysicalFactor G N : ℂ) *
        (((((packet7InitialRadius G / 2) ^ 2 : ℝ) : ℂ) ^ r) *
          ((((packet7C3Parameters G).sqrtDisc : ℂ) / ((packet7InitialRadius G / 2 : ℝ) : ℂ)) ^ q)) := by
  have := congrArg (fun x : ℝ => (x : ℂ)) (prod_packet7C3SeedPhysicalFactor G f N q h)
  simpa only [Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    using this

end TiltedIsing.Impl.Reference.Packet7R1
