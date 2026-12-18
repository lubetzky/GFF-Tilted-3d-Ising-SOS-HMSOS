-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWeightedReadout
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # The absolute rooted probe mass at one comparison coupling

At the bare top shell the full datum is a monomial in the real bare
quartic coordinate. A geometric order bound for the two rooted
absolute masses at a positive comparison value therefore gives the
required majorant for their normalized remainders.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The legs of the rooted kinetic probe of the first horizontal sine
coefficient. -/
def planeTopKineticProbe (r : Position) : Fin 2 → Leg := ![(0, 0), (-r, 0)]

/-- Rooted kinetic weight including the extraction factor `-I` in
the signed ratio. -/
noncomputable def planeTopKineticWeight (r : Position) : ℂ := (r.1 : ℂ) * fermiPhase 0 r

/-- Positions and ordered color assignment of one quartic probe. -/
abbrev PlaneTopQuarticProbe := (Position × Position × Position) × Equiv.Perm (Fin 4)

/-- The four ordered legs with the first position fixed at zero. -/
def planeTopQuarticProbe (i : PlaneTopQuarticProbe) : Fin 4 → Leg :=
  localizedQuarticWord i.1.1 i.1.2.1 i.1.2.2 i.2

/-- The signed phased weight in the ordered quartic extraction. -/
noncomputable def planeTopQuarticWeight (i : PlaneTopQuarticProbe) : ℂ :=
  ((Equiv.Perm.sign i.2 : ℤ) : ℂ) *
    ∏ j, fermiPhase (planeTopQuarticProbe i j).2 (planeTopQuarticProbe i j).1

/-- The kinetic weighted sum equals the signed ratio exactly. -/
theorem planeRatio_eq_topProbe (K : PlaneKernel) :
    planeRatio K = ∑' r, planeTopKineticWeight r * K 0 (planeTopKineticProbe r) := by
  rw [planeRatio, planeKineticA, ← tsum_mul_left]
  apply tsum_congr
  intro r
  simp only [planeSineTerm, planeRootedQuadratic, planeTopKineticWeight, planeTopKineticProbe]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- The quartic weighted support sum has the exact normalization of
the localized quartic readout. -/
theorem planeEll_eq_topProbe_of_summable (K : PlaneKernel)
    (h : Summable fun i : PlaneTopQuarticProbe =>
      planeTopQuarticWeight i * K 1 (planeTopQuarticProbe i)) :
    planeEll K = ∑' i, planeTopQuarticWeight i * K 1 (planeTopQuarticProbe i) := by
  rw [h.tsum_prod, planeEll]
  apply tsum_congr
  intro x
  rw [tsum_fintype, planeQuarticTerm]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [planeTopQuarticWeight, planeTopQuarticProbe]
  ring

/-- Degree-two bare insertions vanish, so the kinetic probe starts at
bare power one. -/
theorem planeTopKineticProbe_zero_of_lt (i : PlaneTopReadoutDatum Position 0)
    (h : planeWickBarePower i.2.2 < 1) :
    planeTopReadoutDatumCoeff planeTopKineticProbe planeTopKineticWeight i = 0 := by
  unfold planeTopReadoutDatumCoeff
  by_cases hW : planeWickTerm (planeCovariance 0 0) planeBareUnit
      (planeTopKineticProbe i.1) i.2.2 = 0
  · rw [hW, mul_zero]
  · have := planeWickBarePower_ge_of_nonzero hW
    omega

/-- The linear bare quartic is a carry. The fast quartic probe starts
at bare power two. -/
theorem planeTopQuarticProbe_zero_of_lt (i : PlaneTopReadoutDatum PlaneTopQuarticProbe 1)
    (h : planeWickBarePower i.2.2 < 2) :
    planeTopReadoutDatumCoeff planeTopQuarticProbe planeTopQuarticWeight i = 0 := by
  unfold planeTopReadoutDatumCoeff
  by_cases hW : planeWickTerm (planeCovariance 0 0) planeBareUnit
      (planeTopQuarticProbe i.1) i.2.2 = 0
  · rw [hW, mul_zero]
  · have := planeWickBarePower_quartic_ge_two_of_nonzero hW
    omega

/-- Positive-order datum on the comparison bare coupling with the
rooted weight and the insertion factorial included. -/
noncomputable def planeTopWeightedWickDatum {ι : Type*} {m : ℕ}
    (a : ℝ) (leg : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (s : ℕ)
    (i : ι × PlaneWickDatum (s + 1) m) : ℂ :=
  weight i.1 * ((s + 1).factorial : ℂ)⁻¹ *
    planeWickTerm (planeCovariance 0 (planeRatio (planeBare a)))
      (planePrepared (planeBare a)) (leg i.1) i.2

private theorem summable_geometric_sigma {α : ℕ → Type*} (f : ∀ k, α k → ℝ)
    (hf : ∀ k i, 0 ≤ f k i) {B q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hmass : ∀ s (U : Finset (α s)), (∑ i ∈ U, f s i) ≤ B * q ^ s) :
    Summable (fun i : Σ s, α s => f i.1 i.2) := by
  have hs (s : ℕ) : Summable (f s) := summable_of_sum_le (hf s) (hmass s)
  have hg (s : ℕ) : (∑' i, f s i) ≤ B * q ^ s := (hs s).tsum_le_of_sum_le (hmass s)
  have H := ((summable_geometric_of_lt_one hq₀ hq₁).mul_left B).of_nonneg_of_le
    (fun s => tsum_nonneg (hf s)) hg
  exact (summable_sigma_of_nonneg (fun i : Σ s, α s => hf i.1 i.2)).mpr ⟨hs, H⟩

private theorem normalized_monomial_norm (ρ : ℝ) (hρ : 0 < ρ) (p k : ℕ) (c : ℂ)
    (hzero : p < k → c = 0) :
    (ρ ^ k)⁻¹ * ‖(ρ : ℂ) ^ p * c‖ = ρ ^ (p - k) * ‖c‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  by_cases hl : p < k
  · simp [hzero hl]
  · have hp : k + (p - k) = p := by omega
    have he : ρ ^ p = ρ ^ k * ρ ^ (p - k) := by rw [← pow_add, hp]
    rw [he, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]

/-- A uniform geometric bound on the absolute rooted mass at a single
positive bare coordinate establishes the normalized majorant. -/
theorem planeTopReadout_majorant_of_orderMass {ι : Type*} {m : ℕ}
    (leg : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (k : ℕ)
    {a B q : ℝ} (ha : 0 < bareCoordinate a) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hzero : ∀ i : PlaneTopReadoutDatum ι m, planeWickBarePower i.2.2 < k →
      planeTopReadoutDatumCoeff leg weight i = 0)
    (hmass : ∀ s (U : Finset (ι × PlaneWickDatum (s + 1) m)),
      (∑ i ∈ U, ‖planeTopWeightedWickDatum a leg weight s i‖) ≤ B * q ^ s) :
    Summable (fun i : PlaneTopReadoutDatum ι m =>
      bareCoordinate a ^ (planeWickBarePower i.2.2 - k) *
        ‖planeTopReadoutDatumCoeff leg weight i‖) := by
  let f (s : ℕ) (i : ι × PlaneWickDatum (s + 1) m) :=
    ‖planeTopWeightedWickDatum a leg weight s i‖
  have hu : Summable (fun i : (Σ s, ι × PlaneWickDatum (s + 1) m) => f i.1 i.2) :=
    summable_geometric_sigma f (fun _ _ => norm_nonneg _) hq₀ hq₁ hmass
  let E : PlaneTopReadoutDatum ι m ≃ (Σ s, ι × PlaneWickDatum (s + 1) m) :=
    { toFun := fun i => ⟨i.2.1, i.1, i.2.2⟩
      invFun := fun i => (i.2.1, ⟨i.1, i.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : Summable (fun i : PlaneTopReadoutDatum ι m => f (E i).1 (E i).2) :=
    E.summable_iff.mpr hu
  refine (hsum.mul_left (bareCoordinate a ^ k)⁻¹).congr fun i => ?_
  have h : planeTopWeightedWickDatum a leg weight i.2.1 (i.1, i.2.2) =
      (bareCoordinate a : ℂ) ^ planeWickBarePower i.2.2 *
        planeTopReadoutDatumCoeff leg weight i := by
    rw [planeTopWeightedWickDatum, planeTopWickTerm_factor, planeTopReadoutDatumCoeff]
    ring
  change (bareCoordinate a ^ k)⁻¹ *
    ‖planeTopWeightedWickDatum a leg weight i.2.1 (i.1, i.2.2)‖ = _
  rw [h]
  exact normalized_monomial_norm _ ha _ _ _ (hzero i)

end TiltedIsing.Impl.Reference.GMT17Native
