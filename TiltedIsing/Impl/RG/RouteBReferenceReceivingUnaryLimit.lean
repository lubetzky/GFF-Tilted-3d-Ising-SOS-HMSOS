-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingUnaryMass
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
import TiltedIsing.Impl.RG.RouteBReferenceMatchedUnaryFibre

/-! # The signed proper unary sum of the two incoming columns -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The proper unary coefficient paired with the outgoing native test. -/
@[expose] noncomputable def routeBReceivingUnaryTest
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (V : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (amp : ℂ)
    (l : I 1) (K : NativePositionProperUnarySubset (L.colors 1 l)) : ℂ :=
  let dirs : Fin 1 → Fin (L.degree 1 l) → List (Fin 2) := fun _ => L.directions 1 l
  routeBPlaneOutgoingProbe D g w (j+1) amp K.val.colors (K.val.directions dirs)
    (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
      (fun _ => V 1 l) (fun _ => (nativeDivisor D g j)⁻¹) 1)

private theorem receivingUnary_sum_summable
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (V : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (amp : ℂ)
    (hAbs : Summable (fun l => ∑' K, ‖routeBReceivingUnaryTest L V D g w j amp l K‖)) :
    Summable (fun l => ∑' K, routeBReceivingUnaryTest L V D g w j amp l K) := by
  apply Summable.of_norm
  exact hAbs.of_nonneg_of_le (fun _ => norm_nonneg _) fun _ =>
    norm_tsum_le_tsum_norm Summable.of_finite

/-- The joined lattice unary fibre determines the limit of the two
weighted native probes, with the incoming chirality preserved in the sum. -/
theorem routeB_joinedUnaryProbe_tendsto_of_signedFibre
    {I J : Fin 2 → Type*} (L : NativePositionWordLabels I) (R : NativePositionWordLabels J)
    (V : NativePositionWords L) (U : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (amp x y d : ℂ)
    (left right : ℝ → ℂ) (value : ℂ) :
    let F := routeBReceivingUnaryTest L V D g w j amp
    let H := routeBReceivingUnaryTest R U D g w j amp
    let A := nativePositionSumWordLabels L R
    let W := nativePositionSumWords V U
    let G := routeBReceivingUnaryTest A W D g w j amp
    let a (l : I 1 ⊕ J 1) := l.elim (fun _ => x) (fun _ => y)
    Summable (fun l => ∑' K, ‖F l K‖) → Summable (fun l => ∑' K, ‖H l K‖) →
    Tendsto left atTop (𝓝 (∑' l, ∑' K, F l K)) →
    Tendsto right atTop (𝓝 (∑' l, ∑' K, H l K)) →
    (Summable (fun l => ∑' K, ‖a l * G l K‖) →
      HasSum (fun l => -(d * (a l * ∑' K, G l K))) value) →
    Tendsto (fun t => (-(d*x)) * left t + (-(d*y)) * right t) atTop (𝓝 value) := by
  classical
  intro F H A W G a hF hH hLeft hRight hFibre
  have hAbs : Summable (fun l => ∑' K, ‖a l * G l K‖) := by
    refine (Summable.sum (f := Sum.elim (fun l => ‖x‖ * ∑' K, ‖F l K‖)
      (fun l => ‖y‖ * ∑' K, ‖H l K‖)) (hF.mul_left _) (hH.mul_left _)).congr ?_
    rintro (l | l)
    · change ‖x‖ * (∑' K, ‖F l K‖) = ∑' K, ‖x * F l K‖
      calc
        _ = ∑' K, ‖x‖ * ‖F l K‖ := tsum_mul_left.symm
        _ = _ := tsum_congr fun _ => (norm_mul _ _).symm
    · change ‖y‖ * (∑' K, ‖H l K‖) = ∑' K, ‖y * H l K‖
      calc
        _ = ∑' K, ‖y‖ * ‖H l K‖ := tsum_mul_left.symm
        _ = _ := tsum_congr fun _ => (norm_mul _ _).symm
  have hF' := receivingUnary_sum_summable L V D g w j amp hF
  have hH' := receivingUnary_sum_summable R U D g w j amp hH
  have hs : HasSum (fun l => -(d * (a l * ∑' K, G l K)))
      ((-(d*x)) * (∑' l, ∑' K, F l K) + (-(d*y)) * (∑' l, ∑' K, H l K)) := by
    refine (HasSum.sum (f := Sum.elim (fun l => (-(d*x)) * ∑' K, F l K)
      (fun l => (-(d*y)) * ∑' K, H l K)) (hF'.hasSum.mul_left _) (hH'.hasSum.mul_left _)).congr_fun ?_
    rintro (l | l)
    · symm
      change (-(d*x)) * (∑' K, F l K) = -(d * (x * ∑' K, F l K))
      rw [neg_mul, mul_assoc]
    · symm
      change (-(d*y)) * (∑' K, H l K) = -(d * (y * ∑' K, H l K))
      rw [neg_mul, mul_assoc]
  rw [(hFibre hAbs).unique hs]
  exact (hLeft.const_mul _).add (hRight.const_mul _)

end TiltedIsing.Impl.Reference.Packet7R1
