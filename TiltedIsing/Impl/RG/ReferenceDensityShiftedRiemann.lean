-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Half-shifted lattice Riemann sums

This file proves the half-cell shift variant of the Riemann-sum limit needed after reindexing the
finite torus bubble to its ultraviolet transition annulus.
The proof compares shifted and unshifted samples using uniform continuity and the lattice-point
count limit, then applies Mathlib's box-integral Riemann-sum theorem. It does not assume a bubble
limit.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Bornology Filter MeasureTheory
open scoped Pointwise Topology

abbrev ReferenceDensityRiemannLattice :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

/-- Integer coordinates identify the unit square lattice used by the Riemann-sum theorem. -/
noncomputable def referenceDensityRiemannLatticeIntEquiv :
    ReferenceDensityRiemannLattice ≃ (Fin 2 → ℤ) where
  toFun x i := Int.floor (x.1 i)
  invFun z := ⟨(fun i => (z i : ℝ)), by
    apply ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ _).2
    intro i
    refine ⟨z i, ?_⟩
    simp [Pi.basisFun_repr]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hmem := ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ x.1).mp x.2 i
    rcases hmem with ⟨z, hz⟩
    have hcoord : x.1 i = (z : ℝ) := by
      change (z : ℝ) = _ at hz
      simpa only [Pi.basisFun_repr] using hz.symm
    change ((Int.floor (x.1 i) : ℤ) : ℝ) = x.1 i
    rw [hcoord, Int.floor_intCast]
  right_inv z := by
    funext i
    simp [Pi.basisFun_repr]

/-- Pair coordinates and function coordinates give equivalent presentations of `ℤ²`. -/
noncomputable def referenceDensityRiemannIntPairEquiv :
    (ℤ × ℤ) ≃ (Fin 2 → ℤ) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun z := (z 0, z 1)
  left_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext <;> simp
  right_inv z := by
    funext i
    fin_cases i <;> simp

/-- The physical mode carrier is bijective with the unscaled unit lattice. -/
noncomputable def referenceDensityRiemannIntPairToLattice :
    (ℤ × ℤ) ≃ ReferenceDensityRiemannLattice :=
  referenceDensityRiemannIntPairEquiv.trans referenceDensityRiemannLatticeIntEquiv.symm

/-- The lattice representative of a pair of integer modes has those two coordinates. -/
theorem referenceDensityRiemannIntPairToLattice_apply (k : ℤ × ℤ) :
    (referenceDensityRiemannIntPairToLattice k).1 =
      fun i => (((if i = 0 then k.1 else k.2) : ℤ) : ℝ) := by
  funext i
  simp [referenceDensityRiemannIntPairToLattice,
    referenceDensityRiemannIntPairEquiv, referenceDensityRiemannLatticeIntEquiv]

/-- Scaling by a nonzero mesh identifies the scaled integer lattice with the unit lattice. -/
noncomputable def referenceDensityScaledRiemannLatticeEquiv (m : ℝ) (hm : m ≠ 0) :
    {x : Fin 2 → ℝ // x ∈ m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))} ≃
      ReferenceDensityRiemannLattice :=
  Equiv.subtypeEquiv (Equiv.smulRight hm)
    (fun x => Set.mem_inv_smul_set_iff₀ hm ReferenceDensityRiemannLattice x)

/-- Integer pairs are exactly the coordinates of the mesh-scaled lattice points. -/
noncomputable def referenceDensityScaledRiemannIntPairEquiv (m : ℝ) (hm : m ≠ 0) :
    {x : Fin 2 → ℝ // x ∈ m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))} ≃
      (ℤ × ℤ) :=
  (referenceDensityScaledRiemannLatticeEquiv m hm).trans
    referenceDensityRiemannIntPairToLattice.symm

/-- The inverse scaled-lattice coordinate map sends an integer pair to its divided lattice point. -/
theorem referenceDensityScaledRiemannIntPairEquiv_symm_apply
    (m : ℝ) (hm : m ≠ 0) (k : ℤ × ℤ) :
    ((referenceDensityScaledRiemannIntPairEquiv m hm).symm k).1 =
      m⁻¹ • (referenceDensityRiemannIntPairToLattice k).1 := by
  simp [referenceDensityScaledRiemannIntPairEquiv,
    referenceDensityScaledRiemannLatticeEquiv, Equiv.subtypeEquiv]

/-- The unshifted coordinate of a mesh-scaled integer mode. -/
noncomputable def referenceDensityScaledRiemannPoint (m : ℝ) (k : ℤ × ℤ) :
    Fin 2 → ℝ :=
  m⁻¹ • (referenceDensityRiemannIntPairToLattice k).1

/-- The bounded scaled-lattice domain is equivalent to its corresponding integer mode pairs. -/
noncomputable def referenceDensityScaledRiemannRegionEquiv
    (m : ℝ) (hm : m ≠ 0) (s : Set (Fin 2 → ℝ)) :
    {x : Fin 2 → ℝ // x ∈ s ∩
      m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))} ≃
      {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} := by
  let p : (Fin 2 → ℝ) → Prop := fun x =>
    x ∈ m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))
  let e := referenceDensityScaledRiemannIntPairEquiv m hm
  have htransport : ∀ y : {x : Fin 2 → ℝ // p x},
      y.1 ∈ s ↔ referenceDensityScaledRiemannPoint m (e y) ∈ s := by
    intro y
    have hv : referenceDensityScaledRiemannPoint m (e y) = y.1 := by
      calc
        referenceDensityScaledRiemannPoint m (e y) = (e.symm (e y)).1 := by
          exact (referenceDensityScaledRiemannIntPairEquiv_symm_apply m hm (e y)).symm
        _ = y.1 := congrArg Subtype.val (e.symm_apply_apply y)
    rw [hv]
  exact
    (Equiv.subtypeEquivRight (fun x => and_comm)).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter p (fun x => x ∈ s)).symm.trans
        (e.subtypeEquiv htransport))

/-- The center of a half-shifted lattice cell, relative to the integer lattice point. -/
noncomputable def referenceDensityHalfCellShift (n : ℕ) : Fin 2 → ℝ :=
  (2 * ((n + 1 : ℕ) : ℝ))⁻¹ • (fun _ : Fin 2 => (1 : ℝ))

/-- The Riemann sum on the half-shifted lattice `(ℤ² + (1/2,1/2))/(n+1)`, restricted to a
bounded Jordan-measurable region. -/
noncomputable def referenceDensityHalfShiftedRiemannSum
    (s : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ) (n : ℕ) : ℝ :=
  (∑' x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • ReferenceDensityRiemannLattice)),
    F (x.1 + referenceDensityHalfCellShift n)) / ((n + 1 : ℕ) : ℝ) ^ 2

/-- Half-shifting every lattice sample by half a mesh width does not change the Riemann limit.
This is the shifted-lattice Riemann limit used for the rescaled cutoff transition annulus. -/
theorem referenceDensityHalfShiftedRiemannSum_tendsto_integral
    (s : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ)
    (hF : Continuous F) (hFU : UniformContinuous F)
    (hsB : IsBounded s) (hsM : MeasurableSet s)
    (hs0 : volume (frontier s) = 0) :
    Tendsto (referenceDensityHalfShiftedRiemannSum s F) atTop
      (𝓝 (∫ x in s, F x)) := by
  classical
  let lattice : Submodule ℤ (Fin 2 → ℝ) := ReferenceDensityRiemannLattice
  have hUnshifted : Tendsto
      (fun n : ℕ =>
        (∑' x : ↑(s ∩ ((n : ℝ)⁻¹ • lattice)), F x.1) / (n : ℝ) ^ 2)
      atTop (𝓝 (∫ x in s, F x)) := by
    simpa [lattice, Fintype.card_fin] using
      (tendsto_tsum_div_pow_atTop_integral s F hF hsB hsM hs0)
  have hCard : Tendsto
      (fun n : ℕ =>
        (Nat.card ↑(s ∩ ((n : ℝ)⁻¹ • lattice)) : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (volume.real s)) := by
    simpa [lattice, Fintype.card_fin] using
      (tendsto_card_div_pow_atTop_volume s hsB hsM hs0)
  have hUnshifted' : Tendsto
      (fun n : ℕ =>
        (∑' x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)), F x.1) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (∫ x in s, F x)) := by
    convert hUnshifted.comp (tendsto_add_atTop_nat 1) using 1 <;>
      ext n <;> simp [Function.comp_def, Nat.cast_add]
  have hCard' : Tendsto
      (fun n : ℕ =>
        (Nat.card ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)) : ℝ) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (volume.real s)) := by
    convert hCard.comp (tendsto_add_atTop_nat 1) using 1 <;>
      ext n <;> simp [Function.comp_def, Nat.cast_add]
  have hVol : 0 ≤ volume.real s := ENNReal.toReal_nonneg
  have hCardBound : ∀ᶠ n : ℕ in atTop,
      (Nat.card ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)) : ℝ) /
          ((n + 1 : ℕ) : ℝ) ^ 2 ≤ volume.real s + 1 := by
    have hEventually := (tendsto_order.1 hCard').2 (volume.real s + 1) (by linarith)
    filter_upwards [hEventually] with n hn
    exact le_of_lt hn
  have hShiftNorm : Tendsto
      (fun n : ℕ => ‖referenceDensityHalfCellShift n‖) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ))⁻¹)
        atTop (𝓝 0) := by
      have hn' : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hmul := hn'.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact tendsto_inv_atTop_zero.comp hmul
    have hnorm (n : ℕ) : ‖referenceDensityHalfCellShift n‖ =
        (2 * ((n + 1 : ℕ) : ℝ))⁻¹ := by
      rw [referenceDensityHalfCellShift, norm_smul]
      have hconst : ‖(fun _ : Fin 2 => (1 : ℝ))‖ = 1 := by
        rw [Pi.norm_def, Finset.sup_const (by simp : (Finset.univ : Finset (Fin 2)).Nonempty)]
        simp
      rw [hconst, Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring
    simpa only [hnorm] using hden
  have hError : Tendsto
      (fun n : ℕ => referenceDensityHalfShiftedRiemannSum s F n -
        (∑' x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)), F x.1) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hFU (ε / (volume.real s + 2))
      (div_pos hε (by positivity))
    have hsmall : ∀ᶠ n : ℕ in atTop, ‖referenceDensityHalfCellShift n‖ < δ := by
      filter_upwards [hShiftNorm.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hsmall.and hCardBound)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hsn, hcn⟩ := hN n hn
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    let S : Set (Fin 2 → ℝ) := s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)
    have hfinite : S.Finite := by
      let c : ℝ := ((n + 1 : ℕ) : ℝ)
      have hc : c ≠ 0 := by dsimp [c]; positivity
      have hright : (c • s ∩ (lattice : Set (Fin 2 → ℝ))).Finite :=
        ZSpan.setFinite_inter _ (IsBounded.smul₀ hsB c)
      let e : ↑S ≃ ↑(c • s ∩ (lattice : Set (Fin 2 → ℝ))) :=
        Equiv.subtypeEquiv (Equiv.smulRight hc) (fun x => by
          dsimp [S, Equiv.smulRight_apply]
          rw [Set.mem_inter_iff, Set.mem_inter_iff]
          constructor
          · rintro ⟨hxS, hxL⟩
            exact ⟨(Set.smul_mem_smul_set_iff₀ hc s x).mpr hxS,
              (Set.mem_inv_smul_set_iff₀ hc lattice x).mp hxL⟩
          · rintro ⟨hxS, hxL⟩
            exact ⟨(Set.smul_mem_smul_set_iff₀ hc s x).mp hxS,
              (Set.mem_inv_smul_set_iff₀ hc lattice x).mpr hxL⟩)
      letI : Finite ↑(c • s ∩ (lattice : Set (Fin 2 → ℝ))) := hright.to_subtype
      exact Finite.of_equiv _ e.symm
    letI : Fintype S := hfinite.fintype
    have hsumShift :
        (∑' x : ↑S, F (x.1 + referenceDensityHalfCellShift n)) =
          ∑ x : S, F (x.1 + referenceDensityHalfCellShift n) := by
      rw [tsum_fintype]
    have hsumBase : (∑' x : ↑S, F x.1) = ∑ x : S, F x.1 := by
      rw [tsum_fintype]
    have hsumdiff :
        (∑ x : S, F (x.1 + referenceDensityHalfCellShift n)) -
          ∑ x : S, F x.1 =
            ∑ x : S, (F (x.1 + referenceDensityHalfCellShift n) - F x.1) := by
      rw [← Finset.sum_sub_distrib]
    have hpoint (x : S) :
        |F (x.1 + referenceDensityHalfCellShift n) - F x.1| <
          ε / (volume.real s + 2) := by
      have hd : dist (x.1 + referenceDensityHalfCellShift n) x.1 < δ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hsn
      have h := hclose hd
      simpa [Real.dist_eq] using h
    have hnorm :
        ‖∑ x : S, (F (x.1 + referenceDensityHalfCellShift n) - F x.1)‖ ≤
          (Nat.card ↑S : ℝ) * (ε / (volume.real s + 2)) := by
      calc
        _ ≤ ∑ x : S,
            ‖F (x.1 + referenceDensityHalfCellShift n) - F x.1‖ := norm_sum_le _ _
        _ ≤ ∑ _x : S, ε / (volume.real s + 2) :=
          Finset.sum_le_sum fun x _ => le_of_lt (hpoint x)
        _ = (Nat.card ↑S : ℝ) * (ε / (volume.real s + 2)) := by simp [mul_comm]
    have hcount : (Nat.card ↑S : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ volume.real s + 1 := by
      change (Nat.card ↑S : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ volume.real s + 1
      simpa [S] using hcn
    have hbound :
        ‖referenceDensityHalfShiftedRiemannSum s F n -
          (∑' x : ↑S, F x.1) / ((n + 1 : ℕ) : ℝ) ^ 2‖ < ε := by
      rw [referenceDensityHalfShiftedRiemannSum, hsumShift, hsumBase]
      rw [← sub_div, hsumdiff, norm_div]
      have hdennorm : ‖((n + 1 : ℕ) : ℝ) ^ 2‖ = ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hnpos)]
      rw [hdennorm]
      have hcount' : (Nat.card ↑S : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ volume.real s + 1 := hcount
      calc
        ‖∑ x : S, (F (x.1 + referenceDensityHalfCellShift n) - F x.1)‖ /
            ((n + 1 : ℕ) : ℝ) ^ 2
          ≤ ((Nat.card ↑S : ℝ) * (ε / (volume.real s + 2))) /
              ((n + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hnorm (sq_nonneg _)
        _ = ((Nat.card ↑S : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) *
              (ε / (volume.real s + 2)) := by ring
        _ ≤ (volume.real s + 1) * (ε / (volume.real s + 2)) :=
          mul_le_mul_of_nonneg_right hcount' (by positivity)
        _ < ε := by
          have hdenpos : 0 < volume.real s + 2 := by linarith
          have hratio : (volume.real s + 1) / (volume.real s + 2) < 1 := by
            rw [div_lt_one hdenpos]
            linarith
          calc
            (volume.real s + 1) * (ε / (volume.real s + 2)) =
                ε * ((volume.real s + 1) / (volume.real s + 2)) := by ring
            _ < ε := by nlinarith [mul_lt_mul_of_pos_left hratio hε]
    simpa [dist_eq_norm, Real.dist_eq] using hbound
  have hsum : Tendsto
      (fun n : ℕ =>
        (referenceDensityHalfShiftedRiemannSum s F n -
          (∑' x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)), F x.1) /
            ((n + 1 : ℕ) : ℝ) ^ 2) +
        ((∑' x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)), F x.1) /
          ((n + 1 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 (0 + ∫ x in s, F x)) := hError.add hUnshifted'
  convert hsum using 1 <;>
    ext n <;> simp [referenceDensityHalfShiftedRiemannSum, sub_add_cancel, Nat.cast_add]

/-- The half-shifted lattice limit also holds for a sequence of integrands that converges
uniformly to the limiting integrand. The finite-grid count controls the accumulated uniform
error; this is the form used for the cutoff finite-difference quotient. -/
noncomputable def referenceDensityHalfShiftedRiemannSumSeq
    (s : Set (Fin 2 → ℝ)) (F : ℕ → (Fin 2 → ℝ) → ℝ) (n : ℕ) : ℝ :=
  (∑' x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • ReferenceDensityRiemannLattice)),
    F n (x.1 + referenceDensityHalfCellShift n)) / ((n + 1 : ℕ) : ℝ) ^ 2

/-- Uniform convergence of the integrands on the plane, together with the shifted lattice count,
passes the half-shifted Riemann sums to the integral of the limiting integrand. -/
theorem referenceDensityHalfShiftedRiemannSumSeq_tendsto_integral
    (s : Set (Fin 2 → ℝ)) (Fseq : ℕ → (Fin 2 → ℝ) → ℝ)
    (F : (Fin 2 → ℝ) → ℝ) (hF : Continuous F) (hFU : UniformContinuous F)
    (hsB : IsBounded s) (hsM : MeasurableSet s)
    (hs0 : volume (frontier s) = 0)
    (huniform : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x, |Fseq n x - F x| < ε) :
    Tendsto (referenceDensityHalfShiftedRiemannSumSeq s Fseq) atTop
      (𝓝 (∫ x in s, F x)) := by
  classical
  let lattice : Submodule ℤ (Fin 2 → ℝ) := ReferenceDensityRiemannLattice
  have hFixed := referenceDensityHalfShiftedRiemannSum_tendsto_integral
    s F hF hFU hsB hsM hs0
  have hCard : Tendsto
      (fun n : ℕ =>
        (Nat.card ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)) : ℝ) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (volume.real s)) := by
    have hbase :=
      (tendsto_card_div_pow_atTop_volume s hsB hsM hs0).comp
        (tendsto_add_atTop_nat 1)
    convert hbase using 1 <;> ext n <;> simp [lattice, Nat.cast_add]
  have hVol : 0 ≤ volume.real s := ENNReal.toReal_nonneg
  have hCardBound : ∀ᶠ n : ℕ in atTop,
      (Nat.card ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)) : ℝ) /
          ((n + 1 : ℕ) : ℝ) ^ 2 ≤ volume.real s + 1 := by
    have hEventually := (tendsto_order.1 hCard).2 (volume.real s + 1) (by linarith)
    filter_upwards [hEventually] with n hn
    exact le_of_lt hn
  have hError : Tendsto
      (fun n : ℕ => referenceDensityHalfShiftedRiemannSumSeq s Fseq n -
        referenceDensityHalfShiftedRiemannSum s F n)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η := ε / (volume.real s + 2)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.1 ((huniform η hη).and hCardBound)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hun, hcount⟩ := hN n hn
    let S : Set (Fin 2 → ℝ) := s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ • lattice)
    have hfinite : S.Finite := by
      let c : ℝ := ((n + 1 : ℕ) : ℝ)
      have hc : c ≠ 0 := by dsimp [c]; positivity
      have hright : (c • s ∩ (lattice : Set (Fin 2 → ℝ))).Finite :=
        ZSpan.setFinite_inter _ (IsBounded.smul₀ hsB c)
      let e : ↑S ≃ ↑(c • s ∩ (lattice : Set (Fin 2 → ℝ))) :=
        Equiv.subtypeEquiv (Equiv.smulRight hc) (fun x => by
          dsimp [S, Equiv.smulRight_apply]
          rw [Set.mem_inter_iff, Set.mem_inter_iff]
          constructor
          · rintro ⟨hxS, hxL⟩
            exact ⟨(Set.smul_mem_smul_set_iff₀ hc s x).mpr hxS,
              (Set.mem_inv_smul_set_iff₀ hc lattice x).mp hxL⟩
          · rintro ⟨hxS, hxL⟩
            exact ⟨(Set.smul_mem_smul_set_iff₀ hc s x).mp hxS,
              (Set.mem_inv_smul_set_iff₀ hc lattice x).mpr hxL⟩)
      letI : Finite ↑(c • s ∩ (lattice : Set (Fin 2 → ℝ))) := hright.to_subtype
      exact Finite.of_equiv _ e.symm
    letI : Fintype S := hfinite.fintype
    have hmoving :
        (∑' x : ↑S, Fseq n (x.1 + referenceDensityHalfCellShift n)) =
          ∑ x : S, Fseq n (x.1 + referenceDensityHalfCellShift n) := by
      rw [tsum_fintype]
    have hfixed :
        (∑' x : ↑S, F (x.1 + referenceDensityHalfCellShift n)) =
          ∑ x : S, F (x.1 + referenceDensityHalfCellShift n) := by
      rw [tsum_fintype]
    have hsumdiff :
        (∑ x : S, Fseq n (x.1 + referenceDensityHalfCellShift n)) -
          ∑ x : S, F (x.1 + referenceDensityHalfCellShift n) =
            ∑ x : S,
              (Fseq n (x.1 + referenceDensityHalfCellShift n) -
                F (x.1 + referenceDensityHalfCellShift n)) := by
      rw [← Finset.sum_sub_distrib]
    have hpoint (x : S) :
        |Fseq n (x.1 + referenceDensityHalfCellShift n) -
          F (x.1 + referenceDensityHalfCellShift n)| < η :=
      hun (x.1 + referenceDensityHalfCellShift n)
    have hnorm :
        ‖∑ x : S,
          (Fseq n (x.1 + referenceDensityHalfCellShift n) -
            F (x.1 + referenceDensityHalfCellShift n))‖ ≤
          (Nat.card ↑S : ℝ) * η := by
      calc
        _ ≤ ∑ x : S,
            ‖Fseq n (x.1 + referenceDensityHalfCellShift n) -
              F (x.1 + referenceDensityHalfCellShift n)‖ := norm_sum_le _ _
        _ ≤ ∑ _x : S, η := Finset.sum_le_sum fun x _ => le_of_lt (hpoint x)
        _ = (Nat.card ↑S : ℝ) * η := by simp [mul_comm]
    have hcount' :
        (Nat.card ↑S : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ volume.real s + 1 := by
      simpa [S, lattice] using hcount
    have hbound :
        ‖referenceDensityHalfShiftedRiemannSumSeq s Fseq n -
          referenceDensityHalfShiftedRiemannSum s F n‖ < ε := by
      rw [referenceDensityHalfShiftedRiemannSumSeq,
        referenceDensityHalfShiftedRiemannSum, hmoving, hfixed]
      rw [← sub_div, hsumdiff, norm_div]
      have hdennorm : ‖((n + 1 : ℕ) : ℝ) ^ 2‖ = ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (by positivity))]
      rw [hdennorm]
      calc
        ‖∑ x : S,
            (Fseq n (x.1 + referenceDensityHalfCellShift n) -
              F (x.1 + referenceDensityHalfCellShift n))‖ /
            ((n + 1 : ℕ) : ℝ) ^ 2
          ≤ ((Nat.card ↑S : ℝ) * η) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnorm (sq_nonneg _)
        _ = ((Nat.card ↑S : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) * η := by ring
        _ ≤ (volume.real s + 1) * η := mul_le_mul_of_nonneg_right hcount' (le_of_lt hη)
        _ < ε := by
          dsimp [η]
          have hd : 0 < volume.real s + 2 := by positivity
          have hr : (volume.real s + 1) / (volume.real s + 2) < 1 := by
            rw [div_lt_one hd]
            linarith
          calc
            (volume.real s + 1) * (ε / (volume.real s + 2)) =
                ε * ((volume.real s + 1) / (volume.real s + 2)) := by ring
            _ < ε := by nlinarith [mul_lt_mul_of_pos_left hr hε]
    simpa [Real.dist_eq] using hbound
  have hsum := hError.add hFixed
  convert hsum using 1 <;>
    ext n <;> simp [referenceDensityHalfShiftedRiemannSumSeq,
      referenceDensityHalfShiftedRiemannSum, sub_add_cancel, Nat.cast_add]

/-- Complex version of the varying half-shifted Riemann sum, assembled from its real and
imaginary sums. -/
noncomputable def referenceDensityHalfShiftedComplexRiemannSumSeq
    (s : Set (Fin 2 → ℝ)) (F : ℕ → (Fin 2 → ℝ) → ℂ) (n : ℕ) : ℂ :=
  (referenceDensityHalfShiftedRiemannSumSeq s (fun m x => (F m x).re) n : ℂ) +
    Complex.I *
      (referenceDensityHalfShiftedRiemannSumSeq s (fun m x => (F m x).im) n : ℂ)

/-- Uniform convergence of complex integrands passes the half-shifted Riemann sums to the complex
integral. Integrability is stated explicitly so the real and imaginary integral maps commute with
the restricted integral. -/
theorem referenceDensityHalfShiftedComplexRiemannSumSeq_tendsto_integral
    (s : Set (Fin 2 → ℝ)) (Fseq : ℕ → (Fin 2 → ℝ) → ℂ)
    (F : (Fin 2 → ℝ) → ℂ) (hF : Continuous F) (hFU : UniformContinuous F)
    (hInt : IntegrableOn F s)
    (hsB : IsBounded s) (hsM : MeasurableSet s)
    (hs0 : volume (frontier s) = 0)
    (huniform : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x, ‖Fseq n x - F x‖ < ε) :
    Tendsto (referenceDensityHalfShiftedComplexRiemannSumSeq s Fseq) atTop
      (𝓝 (∫ x in s, F x)) := by
  have hFRe : Continuous fun x => (F x).re := Complex.continuous_re.comp hF
  have hFIm : Continuous fun x => (F x).im := Complex.continuous_im.comp hF
  have hFReU : UniformContinuous fun x => (F x).re := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hFU ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy
    rw [Real.dist_eq]
    have hbound : |(F x).re - (F y).re| ≤ ‖F x - F y‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    exact hbound.trans_lt (by simpa [dist_eq_norm] using hclose hxy)
  have hFImU : UniformContinuous fun x => (F x).im := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hFU ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy
    rw [Real.dist_eq]
    have hbound : |(F x).im - (F y).im| ≤ ‖F x - F y‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    exact hbound.trans_lt (by simpa [dist_eq_norm] using hclose hxy)
  have huniformRe : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ x, |(Fseq n x).re - (F x).re| < ε := by
    intro ε hε
    filter_upwards [huniform ε hε] with n hn x
    have hbound : |(Fseq n x).re - (F x).re| ≤ ‖Fseq n x - F x‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    exact hbound.trans_lt (hn x)
  have huniformIm : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ x, |(Fseq n x).im - (F x).im| < ε := by
    intro ε hε
    filter_upwards [huniform ε hε] with n hn x
    have hbound : |(Fseq n x).im - (F x).im| ≤ ‖Fseq n x - F x‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    exact hbound.trans_lt (hn x)
  have hRe := referenceDensityHalfShiftedRiemannSumSeq_tendsto_integral
    s (fun n x => (Fseq n x).re) (fun x => (F x).re) hFRe hFReU
      hsB hsM hs0 huniformRe
  have hIm := referenceDensityHalfShiftedRiemannSumSeq_tendsto_integral
    s (fun n x => (Fseq n x).im) (fun x => (F x).im) hFIm hFImU
      hsB hsM hs0 huniformIm
  let combine : ℝ × ℝ → ℂ := fun z => (z.1 : ℂ) + Complex.I * (z.2 : ℂ)
  have hcombine : Continuous combine := by fun_prop
  have hparts : combine ((∫ x in s, (F x).re), (∫ x in s, (F x).im)) =
      ∫ x in s, F x := by
    dsimp [combine]
    simpa [mul_comm] using (setIntegral_re_add_im hInt)
  have hpair : Tendsto
      (fun n => (referenceDensityHalfShiftedRiemannSumSeq s
          (fun m x => (Fseq m x).re) n,
        referenceDensityHalfShiftedRiemannSumSeq s
          (fun m x => (Fseq m x).im) n)) atTop
      (𝓝 ((∫ x in s, (F x).re), (∫ x in s, (F x).im))) := by
    simpa only [← nhds_prod_eq] using hRe.prodMk hIm
  have hmap := hcombine.tendsto
      ((∫ x in s, (F x).re), (∫ x in s, (F x).im))
  have hfinal := hmap.comp hpair
  change Tendsto
    (fun n => combine
      (referenceDensityHalfShiftedRiemannSumSeq s (fun m x => (Fseq m x).re) n,
        referenceDensityHalfShiftedRiemannSumSeq s (fun m x => (Fseq m x).im) n))
    atTop (𝓝 (∫ x in s, F x))
  rw [← hparts]
  simpa only [Function.comp_def] using hfinal

/-! ### Supporting statement — complex varying-integrand Riemann limit

```lean
theorem referenceDensityHalfShiftedComplexRiemannSumSeq_tendsto_integral
    (s : Set (Fin 2 → ℝ)) (Fseq : ℕ → (Fin 2 → ℝ) → ℂ)
    (F : (Fin 2 → ℝ) → ℂ) (hF : Continuous F) (hFU : UniformContinuous F)
    (hInt : IntegrableOn F s)
    (hsB : IsBounded s) (hsM : MeasurableSet s)
    (hs0 : volume (frontier s) = 0)
    (huniform : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x, ‖Fseq n x - F x‖ < ε) :
    Tendsto (referenceDensityHalfShiftedComplexRiemannSumSeq s Fseq) atTop
      (𝓝 (∫ x in s, F x))
```

- Integrands: `Fseq n` converges uniformly in complex norm to continuous `F`, and `F` is
  integrable on `s`.
- Region: `s` is bounded and measurable with null frontier.
- Conclusion: the complex half-shifted sums converge to the restricted complex integral.
 -/

/-! ### Half-shifted Riemann limit

```lean
theorem referenceDensityHalfShiftedRiemannSum_tendsto_integral
    (s : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ)
    (hF : Continuous F) (hFU : UniformContinuous F)
    (hsB : IsBounded s) (hsM : MeasurableSet s)
    (hs0 : volume (frontier s) = 0) :
    Tendsto (referenceDensityHalfShiftedRiemannSum s F) atTop
      (𝓝 (∫ x in s, F x))
```

- Function: `F` is continuous and uniformly continuous, and is sampled at the half-cell shift.
- Region: `hsB`, `hsM`, and `hs0` give a bounded measurable region with null frontier.
- Quantifier: `Tendsto ... atTop` gives the limit along all natural mesh sizes.
- Conclusion: the half-shifted lattice Riemann sums converge to the integral over `s`.
- The theorem is a Riemann-sum result; it makes no assumption about the reference bubble.
 -/

/-! ### Supporting statement — varying-integrand shifted Riemann limit

```lean
theorem referenceDensityHalfShiftedRiemannSumSeq_tendsto_integral
    (s : Set (Fin 2 → ℝ)) (Fseq : ℕ → (Fin 2 → ℝ) → ℝ)
    (F : (Fin 2 → ℝ) → ℝ) (hF : Continuous F) (hFU : UniformContinuous F)
    (hsB : IsBounded s) (hsM : MeasurableSet s)
    (hs0 : volume (frontier s) = 0)
    (huniform : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x, |Fseq n x - F x| < ε) :
    Tendsto (referenceDensityHalfShiftedRiemannSumSeq s Fseq) atTop
      (𝓝 (∫ x in s, F x))
```

- Integrands: `Fseq n` converges uniformly on the plane to the continuous uniformly continuous
  function `F`.
- Region: `s` is bounded and measurable with null frontier.
- Conclusion: the centered half-cell Riemann sums of the varying integrands converge to the
  integral of `F` over `s`.
 -/

end TiltedIsing.Impl.RG
