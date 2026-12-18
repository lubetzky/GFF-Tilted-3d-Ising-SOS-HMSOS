-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedPreparedCoordinate
import all TiltedIsing.Impl.Reference.C3QuarticShellCarry
import Mathlib.Tactic

/-! # The kinetic correction at every retained word of the C.3 restart -/

public section

namespace TiltedIsing.Impl.Reference

open Filter MeasureTheory Set
open scoped Topology ENNReal

open GMT20Parameters TiltedIsing.Impl.RG TwoBlock

open Classical in
/-- The quadratic in the native preparation is supported on the two
opposite exterior colours at the same retained mode and chirality.
In basis order the coefficient of each such pair is the positive
dispersion times the ratio, divided by the torus area. -/
theorem packet7C3Kinetic_coord_eq_sum (P : GMT20Parameters) (c L : ℝ)
    (z : ℂ) (u : Finset (Fin (4*irDim c L))) :
    (basis _).coord u (localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))) =
      ((L : ℂ)^2)⁻¹ * ∑ a : IRPair c L,
        if {phiIdx (irEquiv c L a) false, phiIdx (irEquiv c L a) true} = u then
          z * P.dispersion a.2 (P.modeMomentum L a.1.val)
        else 0 := by
  classical
  let F (n : ℤ × ℤ) (w : ℤˣ) :=
    (0 + ((adaptedMode L n).1 : ℂ) * (z * Complex.I * P.sqrtDisc) +
      ((adaptedMode L n).2 : ℂ) * (-z * ((w : ℤ) : ℂ) * P.sqrtDisc)) •
      (phiMode c L true n w * phiMode c L false n w)
  change (basis _).coord u (((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c L, ∑ w, F n w) = _
  rw [map_smul, smul_eq_mul, map_sum, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort (s := irModes c L) (f := fun n => (basis _).coord u (∑ w, F n w))]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let a := irEquiv c L (n, w)
  have hF : F n w =
      (z * P.dispersion w (P.modeMomentum L n)) •
        basis _ {phiIdx a false, phiIdx a true} := by
    dsimp only [F]
    rw [phiMode, dif_pos n.property, phiMode, dif_pos n.property]
    change _ • (phi true a * phi false a) = _
    rw [show phi true a * phi false a = -(phi false a * phi true a) from gen_anticomm _ _,
      phi_pair_eq_basis, smul_neg, ← neg_smul, GMT20Parameters.modeMomentum, P.dispersion_chart]
    congr 1
    ring
  rw [hF, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul]
  change z * P.dispersion w (P.modeMomentum L n) *
    (if {phiIdx a false, phiIdx a true} = u then 1 else 0) = _
  simp only [a, mul_ite, mul_one, mul_zero]

open Classical in
/-- The readout of the actual prepared input, including the kinetic
subtraction, at an arbitrary exterior word. -/
theorem packet7C3Prepared_coord_eq_sub_kinetic (P : GMT20Parameters) (c L : ℝ)
    (z : ℂ) (V : Alg (irDim c L)) (u : Finset (Fin (4*irDim c L))) :
    (basis _).coord u (gmt20NativeShellInput P c L z V) =
      (1+z)⁻¹ ^ (u.card/2) *
        ((basis _).coord u V - ((L : ℂ)^2)⁻¹ * ∑ a : IRPair c L,
          if {phiIdx (irEquiv c L a) false, phiIdx (irEquiv c L a) true} = u then
            z * P.dispersion a.2 (P.modeMomentum L a.1.val)
          else 0) := by
  let Q := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  change (basis _).coord u (rescaleEven (1+z)⁻¹ (V-Q)) = _
  rw [quarticShell_coord_rescaleEven, map_sub, packet7C3Kinetic_coord_eq_sum]

open Classical in
/-- The exact prepared leaf on the native UV restart, including the
diagonal kinetic correction in degree two. Its Fourier sum uses the
original area and the same outgoing field factor as the native input
in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem packet7C3PreparedUVRestart_coord_eq_pinnedFourier_sub_kinetic_of_cutoffLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let s := packet7InitialRadius G / 2
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ (M : ℕ) n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card)
        (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool),
      (∀ j, u.orderEmbOfFin rfl j = phiIdx (i j) (p j)) →
      let m j := (irEquiv c L).symm (i j)
      let labels j := (decide ((m j).2 = 1), !(p j))
      (∑ j, packet7C3RetainedPhaseSign (!(p j)) • referenceDensityShellMomentum (s*L) (m j).1.val) = 0 →
      ∀ (U : (Fin u.card → Bool × Bool) → ℕ → VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ β r, IsFiniteMeasure (U β r).variation) →
      (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
        (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β
          (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) →
      ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
      let V β r := (g / (P.discriminant : ℂ))^(r+1) • U β r
      ∀ hV : ∀ β, (∑' r, (V β r).variation univ) ≠ ⊤,
      let W β := referenceUV_sumCoefficients (V β) (hV β)
      ∀ z : ℂ,
        ((L : ℂ)^2)^u.card * (basis _).coord u
          (gmt20NativeShellInput P c L z (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) =
        (1+z)⁻¹ ^ (u.card/2) *
          (((L : ℂ)^2 * (packet7C3SeedPhysicalFactor G u.card : ℂ) *
              (∏ j, if p j then (1 : ℂ) else -1)) *
            (∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
              ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (fun j => (m (π j)).1.val)
                (fun j => !(p (π j))) x ∂[ContinuousLinearMap.mul ℝ ℂ; W (labels ∘ π)]) -
            ((L : ℂ)^2)^u.card * (((L : ℂ)^2)⁻¹ * ∑ a : IRPair c L,
              if {phiIdx (irEquiv c L a) false, phiIdx (irEquiv c L a) true} = u then
                z * P.dispersion a.2 (P.modeMomentum L a.1.val)
              else 0)) := by
  obtain ⟨γ, hγ, H⟩ := packet7C3UVRestart_coord_eq_pinnedFourier_of_cutoffLimits_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s c P L hL hs hFact hSide k hk top htop u hu i p hrow m labels hzero U hU hLim g hg V hV W z
  have he := H G hWidth L hL hs hSide k hk top htop u hu i p hrow hzero U hU hLim g hg hV
  rw [packet7C3Prepared_coord_eq_sub_kinetic, mul_left_comm, mul_sub, he]

end TiltedIsing.Impl.Reference
