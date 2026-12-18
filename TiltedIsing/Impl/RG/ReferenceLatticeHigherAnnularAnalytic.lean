-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourceBound
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourceNumerator
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourceVacuum
import Mathlib.Tactic

/-! # The analytic readout of higher finite-carrier density insertions -/

public section

open Classical Filter Metric TiltedIsing.Impl.Grassmann
open scoped BigOperators Topology Polynomial

namespace TiltedIsing.Impl.RG

/-- The product of the selected marked insertions in the finite even algebra. -/
@[expose] noncomputable def referenceLatticeCarrierHigherSourceProduct
    (D : ReferenceLatticeCarrierDatum) {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (A : Finset (Fin m)) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
  let X (i : Fin m) : Algebra.even n :=
    ⟨referenceLatticeCarrierSourceInsertion D (J i),
      (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).1⟩
  ((∏ i ∈ A, X i : Algebra.even n) : Algebra n)

/-- With the coefficientwise numerator limit supplied, the scalar polydisc
and route-X vacuum give the evaluated connected limit on a common small
coupling disc. This is the analytic assembly.
The radius precedes the torus, source list, and source order. -/
theorem referenceLatticeHigherConnected_tendsto_zero_of_numeratorCoefficients
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ (hB : B.det ≠ 0) (m : ℕ) (J : Fin m → ReferenceDensityTorusSource),
        let D := referenceLatticeDatum χ B hB
        let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
        let W N A := referenceLatticeCarrierInsertionPolynomial (D N) v
          (referenceLatticeCarrierHigherSourceProduct (D N) J A)
        (∀ r, Tendsto (fun N => (referenceLatticeSourceMomentNumerator (W N)).coeff r)
          atTop (𝓝 0)) →
        TendstoUniformlyOn (fun N g =>
          referenceTorus_terminalCoefficient (fun A => (W N A).eval g) ((W N ∅).eval g))
          0 atTop (closedBall 0 ε) := by
  obtain ⟨γ, hγ, hsource⟩ := referenceLatticeWardProjectedSources_bounded_of_gaussianWidth χ K
    hK hvol δ hδ
  obtain ⟨η, hη, hvac⟩ := referenceLatticeWardVacuum_unitCarrier_eventually_norm_ge_of_gaussianWidth
    P hP hδ hw χ K hK hvol
  let R := γ / 2
  let ε := min η (R / 2)
  have hR : 0 < R := half_pos hγ
  have hε : 0 < ε := lt_min hη (half_pos hR)
  have hεR : ε < R := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ε, hε, ?_⟩
  intro S hS V hV B hB m J D v W hcoeff
  obtain ⟨d, hd, hdN⟩ := hvac S hS V hV hB
  have hW (N : ℕ) (g : ℂ) : (W N ∅).eval g =
      referenceLatticeTorusPartition χ B hB N g v ∅ := by
    change (referenceLatticeCarrierInsertionPolynomial (D N) v
      (referenceLatticeCarrierHigherSourceProduct (D N) J ∅)).eval g =
      referenceLatticeCarrierPartition (D N) g v ∅
    rw [referenceLatticeCarrierInsertionPolynomial_eval]
    simp only [referenceLatticeCarrierHigherSourceProduct, Finset.prod_empty, Subalgebra.coe_one]
    exact referenceLatticeCarrierWardInsertion_one (D N) g v
  let F := Finset.univ.biUnion fun i => (J i).image fun j => j.momentum
  have hF (i : Fin m) (j : ReferenceDensityTorusSourceTerm) (hj : j ∈ J i) :
      j.momentum ∈ F := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hj⟩
  have hmoment (A : Finset (Fin m)) : ∃ M > (0 : ℝ),
      ∀ (N : ℕ) (g : ℂ), ‖g‖ = R → ‖(W N A).eval g‖ ≤ M := by
    let q := Fintype.card (↥A)
    let e : (↥A) ≃ Fin q := Fintype.equivFin _
    let X (i : Fin q) := J (e.symm i).val
    obtain ⟨M, hM, hMpoly⟩ := hsource S hS V hV hB F q
      (fun i => referenceLatticeWardSourceCoefficient (X i))
    refine ⟨M, hM, fun N g hg => ?_⟩
    have hγg : ‖g‖ < γ := by rw [hg]; dsimp [R]; linarith
    have hnorm := referenceLatticeCarrierHigherMoment_norm_le_of_polydisc (D N) g v F X
      (fun i j hj => hF (e.symm i).val j hj) M (fun z hz => by
        have hv : v = (fun p => (referenceLatticeWardGaussianWidthWeight w 0
            (referenceLatticePeriodicMomentum B p) : ℂ)) := funext fun p => hP _
        rw [hv]
        exact hMpoly w hw N g hγg z hz)
    let Y (i : Fin m) : Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode (D N))) :=
      ⟨referenceLatticeCarrierSourceInsertion (D N) (J i),
        (referenceLatticeCarrierSourceInsertion_even_zeroScalar (D N) (J i)).1⟩
    have hprod : (∏ i : Fin q, Y (e.symm i).val) = ∏ i ∈ A, Y i := by
      rw [Finset.prod_subtype A (fun _ => Iff.rfl)]
      exact e.symm.prod_comp (fun i : ↥A => Y i.val)
    rw [referenceLatticeCarrierInsertionPolynomial_eval, referenceLatticeCarrierWardInsertion,
      grassmannExp_eq_nilpotent_exp]
    dsimp only at hnorm
    rw [hprod] at hnorm
    exact hnorm
  choose M hM using hmoment
  let T := ∑ A : Finset (Fin m), M A
  have hT : 0 ≤ T := Finset.sum_nonneg (fun A _ => (hM A).1.le)
  let Fpoly N := referenceLatticeSourceMomentNumerator (W N)
  have hFeval (N : ℕ) (g : ℂ) : (Fpoly N).eval g =
      referenceLatticeSourceMomentNumerator (fun A => (W N A).eval g) := by
    exact referenceLatticeSourceMomentNumerator_map _ (Polynomial.aeval g)
  have hFpoly N g (hg : ‖g‖ = R) :
      ‖(Fpoly N).eval g‖ ≤ (∑ k ∈ (Finset.range (m + 1)).erase 0,
        ‖(((-1 : ℂ) ^ (k - 1)) / (k : ℂ))‖ * (k : ℝ) ^ m) * T ^ m := by
    rw [hFeval]
    refine referenceLatticeSourceMomentNumerator_norm_le _ hT fun A => ?_
    exact ((hM A).2 N g hg).trans (Finset.single_le_sum
      (fun A _ => (hM A).1.le) (Finset.mem_univ A))
  have hden : ∀ᶠ N : ℕ in atTop, ∀ g : ℂ, ‖g‖ ≤ ε → d ≤ ‖(W N ∅).eval g‖ := by
    filter_upwards [hdN] with N hN g hg
    rw [hW]
    exact hN g (hg.trans (min_le_left _ _))
  have hlim := referenceLatticeSourceQuotient_tendsto_zero_of_polynomialCoefficients
    Fpoly (fun N => W N ∅) m hε.le hεR hd hFpoly hcoeff hden
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro a ha
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim a ha, hden] with N hN hNden g hg
  have hne : (W N ∅).eval g ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (hNden g (mem_closedBall_zero_iff.mp hg)))
  rw [← referenceLatticeSourceMomentNumerator_div _ hne, ← hFeval]
  exact hN g hg

end TiltedIsing.Impl.RG
