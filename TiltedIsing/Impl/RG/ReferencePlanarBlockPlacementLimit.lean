-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActualPlacementLimit
import Mathlib.Tactic

/-! # Planar history readout for a finite block family -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Grassmann

open scoped Classical in
/-- The planar readout of a single balanced placement on the fixed signed
output chart, expressed as a sum over spanning trees and contraction
histories of the incoming blocks. -/
@[expose] noncomputable def referencePlanar_p115_placementHistoryPair
    {b d f q : ℕ} (w : ℝ) (h : ℤ) (N : ℕ)
    (r' f' q' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (χ' : ∀ i, Fin (q' i) → Bool)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L₀ : ℝ) [Fact (0 < L₀)] (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (root : Fin b)
    (p : Fin (firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .external) ≃ Fin f) : ℂ := by
  classical
  cases b with
  | zero => exact Fin.elim0 root
  | succ r =>
    exact
      let role := referenceUV_torusPlacedRole β κ
      let m := firstTreeRoleCount role .fastBlack
      let n := firstTreeRoleCount role .external
      let σ := firstTreeBalancedRoleEnum role hc
      let pick := σ.trans (jetKernelOneStepInputEnum f').symm
      let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
      let black (i : Fin m) := pick (Fin.castAdd n (Fin.castAdd m i))
      let v (i : Fin m) := pick (Fin.castAdd n (Fin.natAdd m i))
      let χ (i : Fin m) := (β (black i).1 (black i).2).1
      let ψ (i : Fin m) := (β (v i).1 (v i).2).1
      let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
      let B := ContinuousLinearMap.mul ℝ ℂ
      let P (i : Fin (r+1)) := referencePlanar_widthCoefficient (r := r' i) w (χ' i) (β i) h N (j₀ i)
      let I := {i : Fin (r+1) // i ≠ root}
      let Z (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
      let p' := p.sumCongr (Equiv.refl (Fin q))
      (∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ∫ᵛ x, (∫ z, referencePlanar_planarHistoryTest a E' u S H L₀ h χ ψ
            f' q' pick t (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i l => x i l + Z z i)
            ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
            ∂[B; referenceUV_coefficientProduct P])

set_option backward.isDefEq.respectTransparency false in
/-- A block placement converges to its planar history readout with the
polarization applied separately at the block level. -/
theorem referencePlanar_p115_blockPlacement_pair_tendsto
    {b d f q : ℕ} (w : ℝ) (hw : 0 < w)
    (M : ℕ) (h : ℤ) (N : ℕ) (hh : h + (N : ℤ) ≤ M)
    (r' f' q' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (χ' : ∀ i, Fin (q' i) → Bool)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L₀ : ℝ) [Fact (0 < L₀)] (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K) (root : Fin b) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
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
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
    Tendsto (fun k => ((L k : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[B;
      referenceUV_wrappedCoefficientReanchor L₀ j
        (referenceUV_wrappedCoefficientReanchor (L k) j (V k))])) atTop
      (𝓝 (referencePlanar_p115_placementHistoryPair w h N r' f' q' j₀ χ' β κ t
        E u j hc L₀ F root p)) := by
  cases b with
  | zero => exact Fin.elim0 root
  | succ r =>
    intro role m n σ pick R hR L hL potential τ D keep B V p hp
    simpa only [referencePlanar_p115_placementHistoryPair] using
      referencePlanar_p115_actualPlacement_pair_tendsto w hw M h N hh
        r' f' q' j₀ χ' β κ e t E u j heven hc L₀ F hF K hK hFb root p hp

end TiltedIsing.Impl.RG
