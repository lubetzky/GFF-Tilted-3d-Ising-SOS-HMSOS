-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # A tagged UV primitive in the normalized cutoff-zero field pullback -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

private theorem tagged_normalizedLog_deriv {d : ℕ} (Z : Algebra d)
    (coord : Algebra d →ₗ[ℂ] ℂ) :
    let aug := grassmannScalarPart d
    let W (u : ℂ) := 1 + u • Z
    HasDerivAt (fun u => coord (finiteVolumeConnectedInteraction ((aug (W u))⁻¹ • W u)))
      (coord (Z - aug Z • 1)) 0 := by
  intro aug W
  let a := aug Z
  let h (u : ℂ) := 1 + u * a
  let c (u : ℂ) := u / h u
  let Y := Z - a • (1 : Algebra d)
  have hh : HasDerivAt h a 0 := by
    simpa only [h, id_eq, one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const a).const_add 1
  have h₀ : h 0 = 1 := by simp [h]
  have hc : HasDerivAt c 1 0 := by
    simpa [c, h₀, Pi.div_apply, id_eq] using (hasDerivAt_id (0 : ℂ)).fun_div hh (by simp [h₀])
  have hc₀ : c 0 = 0 := zero_div _
  have hn : ∀ᶠ u in 𝓝 (0 : ℂ), (aug (W u))⁻¹ • W u = 1 + c u • Y := by
    filter_upwards [hh.continuousAt.eventually_ne (show h 0 ≠ 0 by simp [h₀])] with u hu
    have haug : aug (W u) = h u := by
      simp only [W, h, a, aug, map_add, map_smul, smul_eq_mul, referenceUV_scalarPart_one]
    have he : (h u)⁻¹ + c u * a = 1 := by
      calc
        _ = (h u)⁻¹ * h u := by dsimp only [c, h]; ring
        _ = 1 := inv_mul_cancel₀ hu
    rw [haug]
    simp only [W, Y, smul_add, smul_sub, smul_smul]
    have hca : (h u)⁻¹ * u = c u := by simp [c, div_eq_mul_inv, mul_comm]
    have he' := eq_sub_iff_add_eq.mpr he
    rw [hca, he', sub_smul, one_smul, mul_smul]
    abel
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hn.mono fun u hu =>
    congrArg (fun W' => coord (finiteVolumeConnectedInteraction W')) hu)
  simp only [finiteVolumeConnectedInteraction, add_sub_cancel_left, smul_pow, map_sum, map_smul,
    smul_eq_mul]
  let s := (Finset.range ((Finset.univ : Finset (Finset (Fin (2*d)))).card + 1)).erase 0
  have h₁ : 1 ∈ s := by simp [s]
  have hr (r : ℕ) (hr : r ∈ s) :
      HasDerivAt (fun u => (((-1 : ℂ) ^ (r-1)) / (r : ℂ)) * (c u ^ r * coord (Y ^ r)))
        (if r = 1 then coord Y else 0) 0 := by
    have hpos : 0 < r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
    have hp := ((hc.fun_pow r).mul_const (coord (Y ^ r))).const_mul
      (((-1 : ℂ) ^ (r-1)) / (r : ℂ))
    by_cases h : r = 1
    · subst r
      simpa using hp
    · have hsub : r - 1 ≠ 0 := by omega
      simpa [h, hc₀, zero_pow hsub] using hp
  have hsum : (∑ r ∈ s, if r = 1 then coord Y else 0) = coord Y := by
    rw [Finset.sum_ite_eq', if_pos h₁]
  have hh := HasDerivAt.fun_sum (u := s) hr
  rw [hsum] at hh
  exact hh

/-- The coefficient of the tag in a retained degree-four coordinate of
the normalized connected cutoff-zero pullback. The input (1+uP)
retains the coefficient of the tagged original primitive, while the
compensator is independent of (u). The determinant and the residual
quadratic exponential contribute zero in this tag coefficient. -/
theorem physicalT3_taggedUVQuartic_deriv_of_cutoffZero
    {n m d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (P : Algebra n) (hP : GrassmannEven P)
    (I : Finset (Fin (2*d))) (hI : I.card = 4)
    (hA : (1 + J.transpose * C).det ≠ 0) :
    let L := firstStepGaussianLinearGeneratorMap b w
    let A := 1 + J.transpose * C
    let B := 1 + C * J.transpose
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap (B⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let site := fast + Matrix.of (fun i j => ∑ k, ∑ l, b i k * K k l * w j l)
    let M (u : ℂ) := finiteVolumeShellMoment 0 LinearMap.id emit
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id
        (finiteVolumeShellMoment fast LinearMap.id L (1 + u • P) * bilinearExp m J))
    let coord := (monomialBasis d).coord I
    HasDerivAt (fun u => coord (finiteVolumeConnectedInteraction
      ((grassmannScalarPart d (M u))⁻¹ • M u)))
      (coord (finiteVolumeShellMoment site LinearMap.id ((emit.comp R).comp L) P)) 0 := by
  intro L A B K R site M coord
  let Q := J - J * K.transpose * J
  let Qₑ := ExteriorAlgebra.map emit (bilinearForm m Q)
  let out := (emit.comp R).comp L
  let Z := finiteVolumeShellMoment site LinearMap.id out P
  let W (u : ℂ) := 1 + u • Z
  have hQ : IsNilpotent (bilinearForm m Q) := ⟨_, bilinearForm_pow_eq_zero Q⟩
  have hQₑ : IsNilpotent Qₑ := hQ.map (ExteriorAlgebra.map emit)
  have hEvenQ : GrassmannEven Qₑ := map_even emit (bilinearForm_even Q)
  have hEvenW (u : ℂ) : GrassmannEven (W u) := by
    rw [grassmannEven_iff_parityMap]
    simp only [W, map_add, map_one, map_smul,
      (grassmannEven_iff_parityMap Z).mp (shellMoment_even site LinearMap.id out hP)]
  have hW (u : ℂ) :
      finiteVolumeShellMoment site LinearMap.id out (1 + u • P) = W u := by
    change vacuumPlanarSpatial_shellMomentLinear site LinearMap.id out (1 + u • P) = _
    rw [map_add, map_smul, vacuumPlanarSpatial_shellMomentLinear_one]
    rfl
  have hM (u : ℂ) : M u = A.det • (IsNilpotent.exp Qₑ * W u) := by
    have h := vacuumPlanarSpatial_compensatedFieldMoment_eq_pulledBack fast C 0 J b w emit
      (1 + u • P) (by simpa only [add_zero] using hA)
    simp only [add_zero] at h
    change M u = A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) *
      finiteVolumeShellMoment site LinearMap.id out (1 + u • P)) at h
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, IsNilpotent.map_exp hQ, hW] at h
    exact h
  let aug := grassmannScalarPart d
  have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), aug (W u) ≠ 0 := by
    have h : ContinuousAt (fun u : ℂ => 1 + u * aug Z) 0 := by fun_prop
    simpa only [W, aug, map_add, map_smul, smul_eq_mul, referenceUV_scalarPart_one] using
      h.eventually_ne (show (1 + (0 : ℂ) * aug Z) ≠ 0 by simp)
  let f (u : ℂ) := finiteVolumeConnectedInteraction ((aug (W u))⁻¹ • W u)
  have hEq : (fun u => coord (finiteVolumeConnectedInteraction ((aug (M u))⁻¹ • M u))) =ᶠ[𝓝 0]
      fun u => coord Qₑ + coord (f u) := by
    filter_upwards [hnear] with u hu
    rw [hM u, vacuumPlanarSpatial_connectedInteraction_scaled_residual Qₑ (W u) A.det hA
      hQₑ hEvenQ (hEvenW u) hu, map_add]
  have hcoordOne : coord (1 : Algebra d) = 0 := by
    rw [← monomialBasis_empty d]
    have hx : ∅ ≠ I := by intro he; simp [← he] at hI
    simp [coord, Module.Basis.coord_apply, hx]
  have hcoord : HasDerivAt (fun u => coord (f u)) (coord Z) 0 := by
    have hh := tagged_normalizedLog_deriv Z coord
    simpa only [f, aug, W, map_sub, map_smul, hcoordOne, smul_zero, sub_zero] using hh
  exact (hcoord.const_add (coord Qₑ)).congr_of_eventuallyEq hEq

end TiltedIsing.Impl.RG.Packet3
