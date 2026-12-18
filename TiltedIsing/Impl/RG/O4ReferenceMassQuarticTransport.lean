-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassFourierEndpoint
import TiltedIsing.Impl.RG.ReferencePlanarTorusMultiplier
import Mathlib.Tactic

/-! # Quartic transport to the spatial mode convention

§5.7.1 [`sec:sharp-source-flow`]. Summing the transfer in the two
density modes imposes conservation on the four retained momenta.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

private theorem densityFourier_eq_bilinear (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    referenceDensityTorusDensityFourier L hL N ω p =
      referenceUV_bilinearFourier L hL N ω ω p := rfl

/-- The four-mode expansion of the torus interaction. Each ordered
black–white pair retains both of its chiral labels. -/
theorem referenceDensityTorusInteraction_eq_retainedModeSum (L : ℝ) (hL : 0 < L)
    (N : ℕ) (g : ℂ) (v : (ℤ × ℤ) → ℂ) :
    let R := ReferenceDensityRetainedMode L hL N
    let P := referenceUV_retainedModePair L hL N
    referenceDensityTorusInteraction L hL N g v =
      (g / (L : ℂ)^6) • ∑ a : R, ∑ d : R, ∑ k : R, ∑ l : R,
        if l.val - k.val = -(d.val - a.val) then
          v (d.val-a.val) • (P true true d a * P false false l k) else 0 := by
  classical
  intro R P
  let S := referenceDensityTorusDifferenceSet L hL N
  let U (p : ℤ × ℤ) (a d : R) :=
    if d.val-a.val = p then P true true d a else 0
  let V (p : ℤ × ℤ) (k l : R) :=
    if l.val-k.val = -p then P false false l k else 0
  have hd (p : ℤ × ℤ) :
      referenceDensityTorusDensityFourier L hL N true p =
        ((L : ℂ)^4)⁻¹ • ∑ a : R, ∑ d : R, U p a d := by
    rw [densityFourier_eq_bilinear, referenceUV_bilinearFourier_eq_retainedModeSum]
    exact congrArg _ Finset.sum_comm
  have hk (p : ℤ × ℤ) :
      referenceDensityTorusDensityFourier L hL N false (-p) =
        ((L : ℂ)^4)⁻¹ • ∑ k : R, ∑ l : R, V p k l := by
    rw [densityFourier_eq_bilinear, referenceUV_bilinearFourier_eq_retainedModeSum]
    exact congrArg _ Finset.sum_comm
  unfold referenceDensityTorusInteraction
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hterms (p : ℤ × ℤ) :
      (g * (L : ℂ)^2 * v p) •
        (referenceDensityTorusDensityFourier L hL N true p *
          referenceDensityTorusDensityFourier L hL N false (-p)) =
      (g / (L : ℂ)^6) • (v p • ((∑ a : R, ∑ d : R, U p a d) *
        (∑ k : R, ∑ l : R, V p k l))) := by
    rw [hd, hk, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
    <;> ring
  simp_rw [hterms]
  rw [← Finset.smul_sum]
  congr 1
  change (∑ p ∈ S, v p • ((∑ a : R, ∑ d : R, U p a d) *
    (∑ k : R, ∑ l : R, V p k l))) = _
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hp : d.val-a.val ∈ S := Finset.mem_image.mpr ⟨(d,a), Finset.mem_univ _, rfl⟩
  rw [Finset.sum_eq_single_of_mem (d.val-a.val) hp]
  · by_cases h : l.val-k.val = -(d.val-a.val) <;> simp [U, V, h]
  · intro p _ hp
    simp [U, Ne.symm hp]

/-- In the scaled torus the S5 interaction has coupling `g/Δ` and the
 Fourier multiplier. The two reversed pairs supply cancelling
exterior signs and exactly six inverse powers of the period. -/
theorem o4SpatialUVExteriorMap_vertex (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (v : (ℤ × ℤ) → ℂ)
    (hv : ∀ (u d : ℤ × ℤ), v (d-u) =
      (Real.exp (-(planeNorm (adaptedMode L u - adaptedMode L d))^2 / (4 * o4Det D)) : ℂ)) :
    o4SpatialUVExteriorMap D N L hL (o4GaussianVertex D g N L) =
      referenceDensityTorusInteraction (D.shell.dStar.val * L)
        (mul_pos D.shell.dStar.property hL) N ((g / o4Det D : ℝ) : ℂ) v := by
  classical
  let b := o4UVRadius D N
  let R := {n // n ∈ irModes b L}
  let s := D.shell.dStar.val
  let S := s*L
  let hS : 0 < S := mul_pos D.shell.dStar.property hL
  let e := o4SpatialRetainedModeEquiv D N L hL
  let A := o4SpatialUVExteriorMap D N L hL
  let P := referenceUV_retainedModePair S hS N
  let pos : O4SourceLabel := (1, 1)
  let neg : O4SourceLabel := (-1, -1)
  let Ψ (p : O4SourceLabel) (a d : ℤ × ℤ) :=
    phiMode b L true a p.1 * phiMode b L false d p.2
  let c : ℂ := (g / o4Det D : ℝ)
  let z : ℂ := ((s : ℂ)^3)⁻¹
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hcoef : (c / (L : ℂ)^6) * z^2 = c / (S : ℂ)^6 := by
    simp only [S, Complex.ofReal_mul, z]
    field_simp
    <;> ring
  have hval (a : R) : (e a).val = a.val := rfl
  have hpair₁ (a d : R) :
      A (Ψ pos a.val d.val) = z • P true true (e d) (e a) :=
    o4SpatialUVExteriorMap_phiMode_pair D N L hL pos a d
  have hpair₂ (k l : R) :
      A (Ψ neg k.val l.val) = z • P false false (e l) (e k) :=
    o4SpatialUVExteriorMap_phiMode_pair D N L hL neg k l
  have hroute (a d k : R) :
      A (Ψ pos a.val d.val * Ψ neg k.val (a.val-d.val+k.val)) =
        z^2 • ∑ l : R, if l.val-k.val = -(d.val-a.val) then
          P true true (e d) (e a) * P false false (e l) (e k) else 0 := by
    let n := a.val-d.val+k.val
    have he (l : R) : l.val-k.val = -(d.val-a.val) ↔ l.val = n := by
      unfold n
      constructor <;> intro h
      · apply Prod.ext
        · have H := congrArg Prod.fst h
          simp only [Prod.fst_sub, Prod.fst_neg, Prod.fst_add] at H ⊢
          omega
        · have H := congrArg Prod.snd h
          simp only [Prod.snd_sub, Prod.snd_neg, Prod.snd_add] at H ⊢
          omega
      · rw [h]
        abel
    simp_rw [he]
    by_cases hn : n ∈ irModes b L
    · let l : R := ⟨n, hn⟩
      have hl (x : R) : x.val = n ↔ x = l :=
        ⟨fun h => Subtype.ext (show x.val = l.val from h), fun h => congrArg Subtype.val h⟩
      simp only [hl]
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      · rw [if_pos rfl]
        change A (Ψ pos a.val d.val * Ψ neg k.val l.val) = _
        rw [map_mul, hpair₁, hpair₂, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
      · intro x _ hx
        exact if_neg hx
    · have hne (l : R) : ¬ l.val = n := fun h => hn (h ▸ l.property)
      have hz : Ψ neg k.val n = 0 := by
        unfold Ψ
        have hn0 : phiMode b L false n neg.2 = 0 := by
          unfold phiMode
          exact dite_eq_right hn
        rw [hn0, mul_zero]
      rw [hz, mul_zero, map_zero]
      simp only [hne, ite_false, Finset.sum_const_zero, smul_zero]
  have hsum :
      referenceDensityTorusInteraction S hS N c v =
        (c / (S : ℂ)^6) • ∑ a : R, ∑ d : R, ∑ k : R, ∑ l : R,
        if l.val-k.val = -(d.val-a.val) then
          v (d.val-a.val) • (P true true (e d) (e a) * P false false (e l) (e k)) else 0 := by
    rw [referenceDensityTorusInteraction_eq_retainedModeSum]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e.sum_comp]
    simp only [hval, P]
    rfl
  change A (o4GaussianVertex D g N L) = referenceDensityTorusInteraction S hS N c v
  rw [hsum]
  have hword (a d k : ℤ × ℤ) :
      phiMode b L true a 1 * phiMode b L false d 1 *
          phiMode b L true k (-1) * phiMode b L false (a-d+k) (-1) =
      Ψ pos a d * Ψ neg k (a-d+k) := by
    simp only [Ψ, pos, neg, mul_assoc]
  change A ((c / (L : ℂ)^6) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L,
    ∑ k ∈ irModes b L, (Real.exp (-(planeNorm (adaptedMode L a - adaptedMode L d))^2 /
      (4 * o4Det D)) : ℂ) •
      (phiMode b L true a 1 * phiMode b L false d 1 * phiMode b L true k (-1) *
        phiMode b L false (a-d+k) (-1))) = _
  simp only [hword]
  have hattach (f : ℤ × ℤ → Alg (irDim b L)) : (∑ a ∈ irModes b L, f a) = ∑ a : R, f a.val :=
    (Finset.sum_attach _ _).symm
  simp_rw [hattach, map_smul, map_sum]
  rw [← hcoef, ← smul_smul]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [← hv, map_smul A, hroute, smul_comm (v _), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split <;> first | rfl | simp only [smul_zero]

end TiltedIsing.Impl.RG
