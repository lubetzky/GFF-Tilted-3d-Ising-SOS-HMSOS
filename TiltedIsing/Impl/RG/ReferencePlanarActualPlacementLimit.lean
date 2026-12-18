-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryLimit
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer
import Mathlib.Tactic

/-! # The planar limit for an actual Gaussian reference placement -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- A balanced placement of the actual torus contraction has the
planar BBF readout with the actual incoming coefficients as its
limit. The fixed cutoff and the signed output chart are independent of
the sides tending to infinity. -/
theorem referencePlanar_p115_actualPlacement_pair_tendsto
    {r d f q : ℕ} (w : ℝ) (hw : 0 < w)
    (M : ℕ) (h : ℤ) (N : ℕ) (hh : h + (N : ℤ) ≤ M)
    (r' f' q' : Fin (r+1) → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (χ' : ∀ i, Fin (q' i) → Bool)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L₀ : ℝ) [Fact (0 < L₀)] (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K) (root : Fin (r+1)) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let b (i : Fin m) := pick (Fin.castAdd n (Fin.castAdd m i))
    let v (i : Fin m) := pick (Fin.castAdd n (Fin.natAdd m i))
    let χ (i : Fin m) := (β (b i).1 (b i).2).1
    let ψ (i : Fin m) := (β (v i).1 (v i).2).1
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    let R (k : ℕ) := referencePlanar_side k / w
    let hR (k : ℕ) := div_pos (referencePlanar_side_pos k) hw
    let L (k : ℕ) := w * R k
    let hL (k : ℕ) := mul_pos hw (hR k)
    letI : ∀ k, Fact (0 < L k) := fun k => ⟨hL k⟩
    let potential (k : ℕ) := referencePlanar_widthTorusPotential (R k) w (hR k) hw
    let τ (k : ℕ) := referenceUV_coefficientProduct (fun i =>
      referenceUV_torusRestoredCoefficient (r := r' i) (L k) (hL k) (potential k)
        (χ' i) (β i) M h N (j₀ i))
    let D (k : ℕ) (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance (L k) (hL k) (h-1) h M)
        (fun i => referenceUV_torusPlacedWord (L k) (hL k) M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let B := ContinuousLinearMap.mul ℝ ℂ
    let V (k : ℕ) := ((τ k).withDensity (D k) B).map keep
    let P (i : Fin (r+1)) := referencePlanar_widthCoefficient (r := r' i) w (χ' i) (β i) h N (j₀ i)
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
    let p' := p.sumCongr (Equiv.refl (Fin q))
    Tendsto (fun k => ((L k : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[B;
      referenceUV_wrappedCoefficientReanchor L₀ j
        (referenceUV_wrappedCoefficientReanchor (L k) j (V k))])) atTop
      (𝓝 (∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        ∫ᵛ x, (∫ z, referencePlanar_planarHistoryTest a E' u S H L₀ h χ ψ
          f' q' pick t (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i l => x i l + Z z i)
          ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
          ∂[B; referenceUV_coefficientProduct P])) := by
  classical
  intro role m n σ pick a b v χ ψ E' R hR L hL potential τ D keep B V P I Z p hp p'
  letI periodPositive : ∀ k, Fact (0 < L k) := fun k => ⟨hL k⟩
  let T (k : ℕ) (i : Fin (r+1)) := referenceUV_torusCoefficient (r := r' i)
    (L k) (hL k) (potential k) (χ' i) (β i) M h N (j₀ i)
  have hT (k : ℕ) (i : Fin (r+1)) : IsFiniteMeasure (T k i).variation :=
    referenceUV_torusCoefficient_finiteVariation _ _ _ _ _ _ _ _ _
  have hv (i : Fin (r+1)) : Tendsto (fun k => (P i - T k i).variation univ) atTop (𝓝 0) :=
    referencePlanar_widthCoefficient_tendsto w hw M h N hh (χ' i) (β i) (j₀ i)
  have hP (i : Fin (r+1)) : IsFiniteMeasure (P i).variation := by
    obtain ⟨k, hk⟩ := ((hv i).eventually (Iio_mem_nhds (ENNReal.zero_lt_top))).exists
    have : IsFiniteMeasure (P i - T k i).variation := ⟨hk⟩
    rw [show P i = (P i - T k i) + T k i from (sub_add_cancel (P i) (T k i)).symm]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have ht : Tendsto L atTop atTop := referencePlanar_side_tendsto.congr (fun k => by
    dsimp only [L, R]
    field_simp)
  obtain ⟨_, _, _, _, _, _, hpotential⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hcont : ∀ᶠ k in atTop, Continuous (potential k) := by
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
    letI : Fact (0 < R k) := ⟨hR k⟩
    exact (hpotential (R k) (hR k) ((one_le_div hw).2 hk)).continuous
  have hpin : ∀ᶠ k in atTop, ∀ i, ∀ᵐ x ∂(T k i).variation, x (j₀ i) = 0 := by
    filter_upwards [hcont] with k hk
    exact fun i => referenceUV_torusCoefficient_anchor_eq_zero_ae
      (L k) (hL k) (potential k) hk (χ' i) (β i) M h N (j₀ i)
  have hvar (i : Fin (r+1)) : Tendsto (fun k => (T k i - P i).variation univ) atTop (𝓝 0) :=
    (hv i).congr (fun k => by rw [← neg_sub, VectorMeasure.variation_neg])
  have hconv := referencePlanar_placedShell_pair_tendsto_of_variation L ht M h (by omega)
    f' q' T P hvar j₀ hpin β κ e t E u j heven hc L₀ F hF K hK hFb root p hp
  refine hconv.congr' ?_
  filter_upwards [hcont] with k hk
  have he (i : Fin (r+1)) :
      referenceUV_torusRestoredCoefficient (r := r' i) (L k) (hL k) (potential k)
        (χ' i) (β i) M h N (j₀ i) =
      referenceUV_restoreCoefficient (L k) (referenceUV_wrappedCoefficientReanchor (L k) (j₀ i) (T k i)) := by
    rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient _ _ _ hk]
    exact congrArg (referenceUV_restoreCoefficient (L k))
      (referenceUV_torusCoefficient_wrapReanchor (L k) (hL k) (potential k) hk
        (χ' i) (β i) M h N (j₀ i) (j₀ i))
  dsimp only [V, τ]
  simp_rw [he]
  rfl

end TiltedIsing.Impl.RG
