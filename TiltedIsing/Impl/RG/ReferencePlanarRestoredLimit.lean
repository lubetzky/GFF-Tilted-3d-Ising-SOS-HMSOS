-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCoefficientLimit
public import TiltedIsing.Impl.RG.ReferencePlanarTorusMultiplier
public import TiltedIsing.Impl.RG.ReferencePlanarWidthConnectedReadout
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedPhysicalSummability

/-! # Planar coefficients from the finite connected readout

Signed reanchoring of the restored coefficient removes the free Haar
translation. The resulting area-normalized measures are on the same
chart as the adapted planar selected coefficients.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Reanchor the restored coefficient and divide by the Haar area.
This gives exactly the finite-volume pinned coefficient, including the
fermion chart sign. -/
theorem referencePlanar_p115_normalizedRestored_eq_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) [Fact (0 < T)] [Fact (0 < w*T)] (hside : 1 ≤ T)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    let L := w*T
    let hL := mul_pos hw hT
    let v := referencePlanar_widthTorusPotential T w hT hw
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j) =
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n j := by
  intro L hL v
  obtain ⟨a, b, c, _, _, _, hv⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  rw [referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v
    (hv T hT hside).continuous, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_smul]

/-- The actual restored coefficients, after signed pinning, Haar area
normalization and the adapted Jacobian and chiral factors, converge in
variation to the adapted selected planar coefficient. -/
theorem referencePlanar_p115_adaptedRestoredCoefficient_torus_tendsto
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0) :
    let w := s / Real.sqrt Δ
    let hw := div_pos hs (Real.sqrt_pos.2 hΔ)
    let a : ℂ := ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) ^ (2*r+q-1) *
      (((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (α i).2 then c (α i).1 else 1))
    Tendsto (fun k =>
      let T := referencePlanar_side k / w
      let hT := div_pos (referencePlanar_side_pos k) hw
      let L := w*T
      let hL := mul_pos hw hT
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < L) := ⟨hL⟩
      (referencePlanar_adaptedCoefficient (r := r) s Δ h n χ α j D c -
        a • (((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          (referenceUV_torusRestoredCoefficient (r := r) L hL
            (referencePlanar_widthTorusPotential T w hT hw) χ α M h n j))).variation univ)
      atTop (𝓝 0) := by
  intro w hw a
  refine (referencePlanar_p115_adaptedCoefficient_torus_tendsto (r := r)
    s Δ hs hΔ M h n hh hM χ α j D c hc).congr' ?_
  filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
  let T := referencePlanar_side k / w
  have hT : 0 < T := div_pos (referencePlanar_side_pos k) hw
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < w*T) := ⟨mul_pos hw hT⟩
  have he := referencePlanar_p115_normalizedRestored_eq_pinned (r := r) w T hw hT
    ((le_div_iff₀ hw).2 (by simpa using hk)) M h n χ α j
  dsimp only [T, w] at he ⊢
  rw [he]

end TiltedIsing.Impl.RG
