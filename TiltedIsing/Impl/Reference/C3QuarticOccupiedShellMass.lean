-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHistoryMass
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # The retained history bound in the original coupling units -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem occupiedShellMass_reorder (d₁ d₂ k b v w g : ℝ≥0∞) :
    (d₁ * d₂) * ((b * g * k) * (v * w)) = ((b * v * k) * (d₁ * g)) * (d₂ * w) := by
  ac_rfl

/-- Charge the determinant conversion to the Gram bound on each residual
pair and to the mass of each selected tree edge. The exterior factor
keeps its original Fourier area and degree factorial. -/
theorem packet7C3OccupiedRetainedHistory_integral_le_of_shellMass
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (u : Finset (Fin (2 * irDim (2*s) L)))
    (v : Fin u.card → Σ i, Fin (f i)) (β : Fin u.card → Bool × Bool)
    (Γ η : ℝ)
    (hGram : P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ w, ENNReal.ofReal P.sqrtDisc * (∫⁻ y, packet7C3WardVacuumEdgeMass P 2 (s*L) j z w y ∂volume) ≤ ENNReal.ofReal η) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let G := ReferenceUVSquareTorus T
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let C (x : X) : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i k => ∑ l,
        packet7C3RetainedPositionProbe c L T a (χ i,true) (x (b i).1 (.inl (b i).2))
          (phiIdx l false) * packet7C3WardShellVacuumCovariance P c L j z l *
        packet7C3RetainedPositionProbe c L T a (ψ k,false) (x (w k).1 (.inl (w k).2))
          (phiIdx l true)
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (K i))
    let E (x : X) := (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
      phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) (x (v i).1 (.inl (v i).2))))))
    let B := ENNReal.ofReal ((u.card.factorial : ℝ) * (‖a⁻¹‖ * (T^2)⁻¹)^u.card)
    ‖∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
        contractionCovarianceProduct (C x) H.val * E x ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      (B * (volume : Measure G) Set.univ * ∏ i, (K i).variation Set.univ) *
        ENNReal.ofReal Γ^(m-n) * ENNReal.ofReal η^n := by
  intro c T a G X C σ E B
  let e := S.toList.length
  let d := ENNReal.ofReal P.sqrtDisc
  let γ := 2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)
  let M k := ∫⁻ y, packet7C3WardVacuumEdgeMass P 2 T j z
    (if χ (jetKernelOneStepHistoryBlackEmbedding H.val k) then 1 else -1) y ∂volume
  have he : e = n := wickSpanningTrees_toList_length S hS
  have hDisc := P.sqrtDisc_pos
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hPairs : e ≤ m := contractionHistory_le H.val
  have hPower : (d * ENNReal.ofReal γ)^(m-e) ≤ ENNReal.ofReal Γ^(m-e) := by
    apply pow_le_pow_left'
    rw [← ENNReal.ofReal_mul P.sqrtDisc_pos.le]
    exact ENNReal.ofReal_le_ofReal hGram
  have hEdges : (∏ k : Fin e, d * M k) ≤ ENNReal.ofReal η^e := by
    calc
      _ ≤ ∏ _ : Fin e, ENNReal.ofReal η :=
        Finset.prod_le_prod (fun _ _ => hEdge _)
      _ = _ := by simp
  refine (packet7C3OccupiedRetainedHistory_integral_le P s L hs hL j z hz root S hS
    b w χ ψ H K u v β).trans ?_
  change ENNReal.ofReal (P.sqrtDisc^m) *
      (((B * ENNReal.ofReal (γ^(m-e))) * ∏ i, (K i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ k : Fin e, M k)) ≤ _
  rw [ENNReal.ofReal_pow P.sqrtDisc_pos.le, ENNReal.ofReal_pow hγ]
  change d^m * (((B * ENNReal.ofReal γ^(m-e)) * ∏ i, (K i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ k : Fin e, M k)) ≤ _
  have hSplit : d^m = d^(m-e) * d^e := by
    rw [← pow_add, Nat.sub_add_cancel hPairs]
  have hProd : (∏ k : Fin e, d * M k) = d^e * ∏ k : Fin e, M k := by
    rw [Finset.prod_mul_distrib]
    simp
  rw [hSplit]
  calc
    _ = (B * (volume : Measure G) Set.univ * ∏ i, (K i).variation Set.univ) *
        ((d * ENNReal.ofReal γ)^(m-e)) * ∏ k : Fin e, d * M k := by
      rw [hProd, mul_pow]
      exact occupiedShellMass_reorder _ _ _ _ _ _ _
    _ ≤ (B * (volume : Measure G) Set.univ * ∏ i, (K i).variation Set.univ) *
        ENNReal.ofReal Γ^(m-e) * ENNReal.ofReal η^e :=
      mul_le_mul' (mul_le_mul' le_rfl hPower) hEdges
    _ = _ := by simp only [he]

end TiltedIsing.Impl.Reference
