-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceProfileSampling
public import TiltedIsing.Impl.RG.RouteBReferenceProfileFourier
public import TiltedIsing.Impl.RG.RouteBReferenceSourceCenter

/-! # Neutral Fourier readout at the common lattice source anchor -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap InnerProductSpace
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- For the relative edge positions at a fixed lattice placement,
sum the actual lattice tests over their common anchor. The result
uses the same inverse-Fourier profile factors and neutral momenta as
the tested plane occurrence. -/
theorem packet9RouteB_latticeProfile_anchor_hasSum_neutralFourier
    {n : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
    (c : Fin (n+1) → Fin 3) (d : Fin (n+1) → ℤ × ℤ) :
    let J (i : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = c i then 1 else 0) (a i) k true
    let F (i : Fin (n+1)) := (𝓕⁻ (J i) : 𝓢(ReferenceSamplingPlane, ℂ))
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    let place (x : ℤ × ℤ) := (finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x)
    HasSum (fun z : ℤ × ℤ => ∏ i, packet9LatticeProfiles a k i (z + d i, c i))
      (∫ p : Fin n → ReferenceSamplingPlane, (∏ i, F i (η p i)) *
        ∏ i, Complex.exp (referenceLatticeFourierPairing (η p i) (place (d i)))) := by
  intro J F η place
  let P := ReferenceSamplingPlane
  let x (i : Fin (n+1)) := referenceLatticePoint (place (d i))
  let K (p : P) (v : P) := ((-2 * Real.pi * ⟪p, v⟫_ℝ : ℝ) : ℂ) * Complex.I
  have hPhase (p : Fin n → P) :
      (∏ i, Complex.exp (referenceLatticeFourierPairing (η p i) (place (d i)))) =
        ∏ i : Fin n, Complex.exp (K (p i) (x i.succ - x 0)) := by
    change (∏ i, Complex.exp (K (η p i) (x i))) = _
    rw [← Complex.exp_sum, ← Complex.exp_sum]
    congr 1
    simp only [Fin.sum_univ_succ, η, Fin.cons_zero, Fin.cons_succ, K, inner_sub_right,
      inner_neg_left, sum_inner, Finset.mul_sum, mul_sub,
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_neg, sub_mul, neg_mul,
      mul_neg, Finset.sum_mul, neg_neg]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := packet9RouteB_latticeProfile_anchor_hasSum ha k hSmall c d
  change HasSum _ (∫ z : P, ∏ i, J i (z + x i)) at h
  have hJ (i : Fin (n+1)) (z : P) : J i z = (𝓕 (F i) : 𝓢(P, ℂ)) z := by
    simp [F]
  simp_rw [hJ] at h
  simp only [Fin.prod_univ_succ, SchwartzMap.fourier_coe] at h
  have hSpec := packet9RouteB_profileAnchor_integral_eq_neutralFourier
    (F 0) (F ∘ Fin.succ) (x 0) (x ∘ Fin.succ)
  simp only [SchwartzMap.fourier_coe, Function.comp_apply] at hSpec
  have hValue :
      (∫ z : P, 𝓕 (⇑(F 0) : P → ℂ) (z + x 0) *
        ∏ i : Fin n, 𝓕 (⇑(F i.succ) : P → ℂ) (z + x i.succ)) =
        ∫ p : Fin n → P, (∏ i, F i (η p i)) *
          ∏ i, Complex.exp (referenceLatticeFourierPairing (η p i) (place (d i))) := by
    rw [hSpec]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hPhase, Finset.prod_mul_distrib]
    simp only [η, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change F 0 (-∑ i, p i) * ((∏ i : Fin n, Complex.exp (K (p i) (x i.succ - x 0))) *
      ∏ i : Fin n, F i.succ (p i)) =
        (F 0 (-∑ i, p i) * ∏ i : Fin n, F i.succ (p i)) *
          ∏ i : Fin n, Complex.exp (K (p i) (x i.succ - x 0))
    ac_rfl
  rw [hValue] at h
  simpa only [Fin.prod_univ_succ] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
