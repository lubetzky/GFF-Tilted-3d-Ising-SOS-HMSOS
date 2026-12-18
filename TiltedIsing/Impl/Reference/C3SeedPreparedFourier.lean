-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedNativeFourier
public import TiltedIsing.Impl.Reference.C3SeedFourierTransport
import all TiltedIsing.Impl.Reference.C3QuarticShellCarry
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeGraphHistory
import Mathlib.Tactic

/-! # The physical Fourier normalization of a prepared UV leaf -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock

/-- Outside degree two the compensating kinetic subtraction has zero
coordinate. The actual prepared shell input then multiplies the
unprepared coordinate by the inverse field ratio to half the degree. -/
theorem packet7C3Prepared_coord_of_card_ne_two
    (P : GMT20Parameters) (c L : ℝ) (z : ℂ) (V : Alg (irDim c L))
    (u : Finset (Fin (4*irDim c L))) (hu : u.card ≠ 2) :
    (basis _).coord u (gmt20NativeShellInput P c L z V) =
      (1+z)⁻¹ ^ (u.card/2) * (basis _).coord u V := by
  let v : LocalValues := ⟨fun _ => 0, fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc), 0⟩
  let Q := localQuadratic c L v.nu v.grad
  let b := (basis (irDim c L)).coord u
  have hQ : Q ∈ ⋀[ℂ]^2 (Gen (irDim c L)) := localQuadratic_mem_degree_two c L v
  have hker : ⋀[ℂ]^2 (Gen (irDim c L)) ≤ LinearMap.ker b := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply] using
      firstQuartic_coord_ιMulti_eq_zero w LinearMap.id u hu
  have hz : (basis _).coord u Q = 0 := LinearMap.mem_ker.mp (hker hQ)
  change (basis _).coord u (rescaleEven (1+z)⁻¹ (V-Q)) = _
  rw [quarticShell_coord_rescaleEven, map_sub, hz, sub_zero]

end TiltedIsing.Impl.Reference
