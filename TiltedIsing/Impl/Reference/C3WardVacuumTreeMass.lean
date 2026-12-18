-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumMass
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTreeHaarMass
import Mathlib.Tactic

/-! # The free translation in an occupied scalar shell tree -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The unweighted Haar density of the outgoing-cutoff line. -/
@[expose] noncomputable def packet7C3WardVacuumEdgeMass
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (j : ℕ) (z : ℂ)
    (w : ℤˣ) (p : ReferenceUVSquareTorus L) : ℝ≥0∞ :=
  ‖packet7C3WardVacuumPosition P c L j z w (referenceUV_squareCellLift L p)‖ₑ

/-- The unweighted Haar edge mass is definitionally the norm of the
outgoing Ward position evaluated at the square-cell lift. -/
theorem packet7C3WardVacuumEdgeMass_eq
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)]
    (j : ℕ) (z : ℂ) (w : ℤˣ) (p : ReferenceUVSquareTorus L) :
    packet7C3WardVacuumEdgeMass P c L j z w p =
      ‖packet7C3WardVacuumPosition P c L j z w
        (referenceUV_squareCellLift L p)‖ₑ := rfl

/-- Taking the unweighted mass spends only the existing weighted Haar
budget of the outgoing-cutoff line. -/
theorem packet7C3WardVacuumEdgeMass_haarMass_le :
    ∃ C > (0 : ℝ), ∀ (G : AdaptedInfraredCutoffData) (c : ℝ), 0 < c →
      ∀ (L : ℝ) [Fact (0 < L)], 0 < L →
        ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ w : ℤˣ,
          let P := packet7C3Parameters G
          let s := c / (2 * (2 : ℝ)^j)
          (∫⁻ p, packet7C3WardVacuumEdgeMass P c L j z w p ∂volume) ≤
            ENNReal.ofReal (C / (s*P.sqrtDisc)) := by
  obtain ⟨κ,C,hκ,hC,H⟩ := packet7C3WardVacuumPosition_haarMass_le
  refine ⟨C,hC,?_⟩
  intro G c hc L _ hL j z hz w P s
  refine (lintegral_mono (fun p => ?_)).trans (H G c hc L hL j z hz w)
  rw [packet7C3WardVacuumEdgeMass, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply le_mul_of_one_le_right (norm_nonneg _)
  have hs : 0 < s := by dsimp [s]; positivity
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by have := norm_nonneg p; nlinarith))
    (Real.one_le_exp (by positivity))

/-- The scalar integral of a restored tree has one free Haar translation.
All other translations are paid by the actual outgoing-cutoff lines.
The bound on the signed residual factor can be supplied by the BBF
determinant estimate and is independent of all relative positions. -/
theorem packet7C3WardVacuumTree_integral_le_of_pointwise
    {n : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (j : ℕ) (z : ℂ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, Fin (f (p i)))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, Fin (f i.val))
    (w : {i : Fin (n+1) // i ≠ root} → ℤˣ)
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (D : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (B : ℝ≥0∞) (hB : ∀ x, ‖D x‖ₑ ≤ B * ∏ i : {i : Fin (n+1) // i ≠ root},
        ‖packet7C3WardVacuumPosition P c L j z (w i)
          (x i.val (.inl (b i)) - x (p i) (.inl (a i)))‖ₑ) :
    let G := ReferenceUVSquareTorus L
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))
    let F := fun i => packet7C3WardVacuumEdgeMass P c L j z (w i)
    ‖∫ᵛ x, D x
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      (B * ∏ i, (K i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ i, ∫⁻ y, F i y ∂volume) := by
  classical
  intro G σ F
  let I := {i : Fin (n+1) // i ≠ root}
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let ν := Measure.pi fun i => (K i).variation
  let η := (Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod ν
  let R (x : (Fin (n+1) → G) × X) (i : Fin (n+1)) :=
    referenceUV_restoreLift L (x.1 i,x.2 i)
  let d (i : I) (x : X) : G :=
    referenceUV_toSquareTorus L (x i.val (.inl (b i))) -
      referenceUV_toSquareTorus L (x (p i) (.inl (a i)))
  have hd (i : I) : Measurable (d i) :=
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (Sum.inl (b i) : Fin (f i.val) ⊕ Fin 0)).comp
        (measurable_pi_apply i.val))).sub
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (Sum.inl (a i) : Fin (f (p i)) ⊕ Fin 0)).comp
        (measurable_pi_apply (p i))))
  have hF (i : I) : Measurable (F i) := by
    have hcont : Continuous (packet7C3WardVacuumPosition P c L j z (w i)) := by
      unfold packet7C3WardVacuumPosition momentumPairing
      fun_prop
    exact (hcont.measurable.comp (referenceUV_squareCellLift_measurable L)).enorm
  have hE : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have hEdge (x : (Fin (n+1) → G) × X) (i : I) :
      ‖packet7C3WardVacuumPosition P c L j z (w i)
        (R x i.val (.inl (b i)) - R x (p i) (.inl (a i)))‖ₑ =
        F i (x.1 i.val + (d i x.2 - x.1 (p i))) := by
    let y := R x i.val (.inl (b i)) - R x (p i) (.inl (a i))
    have hq (k : Fin (n+1)) (v : Fin (f k) ⊕ Fin 0) :
        referenceUV_toSquareTorus L (R x k v) = referenceUV_toSquareTorus L (x.2 k v) + x.1 k :=
      referenceUV_squareCellLift_quotient L _
    have hsub (u v : ℝ × ℝ) : referenceUV_toSquareTorus L (u-v) =
        referenceUV_toSquareTorus L u - referenceUV_toSquareTorus L v :=
      Prod.ext (AddCircle.coe_sub L u.1 v.1) (AddCircle.coe_sub L u.2 v.2)
    have he : referenceUV_toSquareTorus L y = x.1 i.val + (d i x.2 - x.1 (p i)) := by
      dsimp only [y]
      rw [hsub, hq, hq]
      unfold d
      abel
    change ‖packet7C3WardVacuumPosition P c L j z (w i) y‖ₑ =
      ‖packet7C3WardVacuumPosition P c L j z (w i)
        (referenceUV_squareCellLift L (x.1 i.val + (d i x.2 - x.1 (p i))))‖ₑ
    rw [← he, ← ofReal_norm, ← ofReal_norm,
      packet7C3WardVacuumPosition_norm_cellLift P c L hL j z (w i) y]
  let E (x : (Fin (n+1) → G) × X) : ℝ≥0∞ :=
    B * ∏ i : I, F i (x.1 i.val + (d i x.2 - x.1 (p i)))
  have hR : Measurable R := Measurable.of_eval fun i =>
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hv : σ.variation ≤ η.map R := referenceUV_torusRestoreProduct_variation_le L K
  let M := ContinuousLinearMap.mul ℝ ℂ
  have ht : (σ.transpose M).variation = σ.variation :=
    VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [M, nnnorm_mul])
  have hQ (x : (Fin (n+1) → G) × X) : ‖D (R x)‖ₑ ≤ E x := by
    simpa only [E, hEdge] using hB (R x)
  change ‖∫ᵛ x, D x ∂[M; σ]‖ₑ ≤ _
  calc
    _ ≤ ∫⁻ x, ‖D x‖ₑ ∂σ.variation := by
      rw [← ht]
      exact VectorMeasure.enorm_integral_le_lintegral_enorm_transpose
    _ ≤ ∫⁻ x, ‖D x‖ₑ ∂η.map R := lintegral_mono' hv le_rfl
    _ ≤ ∫⁻ x, E x ∂η :=
      (lintegral_map_le _ hR.aemeasurable).trans (lintegral_mono hQ)
    _ = _ := by
      have h := referenceUV_rootedTree_haarMass_with_weight
        (volume : Measure G) ν root rank hr p hp d hd F hF (fun _ => B) measurable_const
      change (∫⁻ x, E x ∂η) = _
      rw [h, lintegral_const, show ν Set.univ = ∏ i, (K i).variation Set.univ from
        Measure.pi_univ _]

/-- The tree bound for the product of the outgoing shell lines and a
scalar residual factor, with its signs retained under the integral. -/
theorem packet7C3WardVacuumTree_integral_le
    {n : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (j : ℕ) (z : ℂ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, Fin (f (p i)))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, Fin (f i.val))
    (w : {i : Fin (n+1) // i ≠ root} → ℤˣ)
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (D : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (B : ℝ≥0∞) (hB : ∀ x, ‖D x‖ₑ ≤ B) :
    let G := ReferenceUVSquareTorus L
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))
    let F := fun i => packet7C3WardVacuumEdgeMass P c L j z (w i)
    ‖∫ᵛ x, D x * ∏ i : {i : Fin (n+1) // i ≠ root},
        packet7C3WardVacuumPosition P c L j z (w i)
          (x i.val (.inl (b i)) - x (p i) (.inl (a i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      (B * ∏ i, (K i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ i, ∫⁻ y, F i y ∂volume) := by
  intro G σ F
  let Q x := D x * ∏ i : {i : Fin (n+1) // i ≠ root},
    packet7C3WardVacuumPosition P c L j z (w i)
      (x i.val (.inl (b i)) - x (p i) (.inl (a i)))
  refine packet7C3WardVacuumTree_integral_le_of_pointwise
    P c L hL j z root rank hr p hp a b w K Q B (fun x => ?_)
  let line (i : {i : Fin (n+1) // i ≠ root}) :=
    packet7C3WardVacuumPosition P c L j z (w i)
      (x i.val (.inl (b i)) - x (p i) (.inl (a i)))
  have hprod : ‖∏ i, line i‖ₑ = ∏ i, ‖line i‖ₑ := by
    rw [← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg _)]
    simp only [ofReal_norm]
  change ‖D x * ∏ i, line i‖ₑ ≤ B * ∏ i, ‖line i‖ₑ
  rw [enorm_mul, hprod]
  exact mul_le_mul' (hB _) le_rfl

end TiltedIsing.Impl.Reference
