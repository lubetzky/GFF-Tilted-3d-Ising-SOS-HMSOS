-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarRestoredLimit
public import TiltedIsing.Impl.RG.ReferencePlanarGMT20Orientation

/-! # Small-coupling series for the connected coefficients

Pin and area-normalize the finite-volume spatial readout before taking the
thermodynamic limit order by order. The resulting series uses the same
finite-band measures as the adapted marked-tree estimate.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The order `r + 1` connected measure at finite volume, with the
fermion chart sign, the common area removed, and the explicit adapted
Jacobian and chiral normalization. Here `k` indexes the torus side and
`N` is the ultraviolet cutoff. -/
@[expose] noncomputable def referencePlanar_p115_finiteConnectedOrder
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ)
    {f : ℕ} (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) (N r k : ℕ) :
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ := by
  let w := s / Real.sqrt Δ
  have hw : 0 < w := div_pos hs (Real.sqrt_pos.2 hΔ)
  let T := referencePlanar_side k / w
  have hT : 0 < T := div_pos (referencePlanar_side_pos k) hw
  let L := w*T
  have hL : 0 < L := mul_pos hw hT
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < L) := ⟨hL⟩
  let J : ℂ := ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
  exact (J^(2*(r+1)-1) * ((c false * c true)^(r+1) /
    (∏ i, if (α i).2 then c (α i).1 else 1))) •
      (((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (referenceUV_torusRestoredCoefficient (r := r+1) L hL
          (referencePlanar_widthTorusPotential T w hT hw) Fin.elim0 α N 0 N j))

/-- The finite connected order converges to the coefficient that appears in
the two physical fields of `AdaptedIdentificationInputs`. -/
theorem referencePlanar_p115_finiteConnectedOrder_tendsto
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    {f : ℕ} (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) (N r : ℕ) :
    Tendsto (fun k =>
      (referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N Fin.elim0 α j D c -
        referencePlanar_p115_finiteConnectedOrder s Δ hs hΔ D c α j N r k).variation univ)
      atTop (𝓝 0) := by
  simpa only [referencePlanar_p115_finiteConnectedOrder, Nat.add_zero, Fin.prod_univ_zero, mul_one]
    using referencePlanar_p115_adaptedRestoredCoefficient_torus_tendsto (r := r+1) s Δ hs hΔ
      N 0 N (by exact le_rfl) (by simp) (Fin.elim0 : Fin 0 → Bool) α j D c hc

end TiltedIsing.Impl.RG
