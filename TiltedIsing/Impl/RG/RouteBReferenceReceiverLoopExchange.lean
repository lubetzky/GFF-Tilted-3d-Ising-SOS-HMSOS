-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.PlaneRoutedSpectrum
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
import TiltedIsing.Impl.RG.RouteBReferenceVacuumLine
import TiltedIsing.Impl.Reference.PlaneLeafBound
import TiltedIsing.Impl.Reference.NativeRoutedTuples
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Finite exchanges of local input sums with the routed integral -/

public section

open Classical MeasureTheory Set
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The leaf readout, including its field-derivative multipliers, is continuous on
the ordered momentum tuple. -/
theorem routeB_continuous_receiverLeaf
    (D : AdaptedInfraredCutoffData) {f m : ℕ}
    (B : VM f m) [IsFiniteMeasure B.variation] (dirs : Fin f → List (Fin 2)) :
    Continuous (receiverLeaf D B dirs) := by
  unfold receiverLeaf planeLeafSymbolTerm
  let P := packet7C3Parameters D
  let hs := packet7C3PositionScale_pos D
  have hDeriv : Continuous (fun p : Slots f m → Plane =>
      ∏ l, planeDerivFactor P hs (p (.inl l)) (dirs l)) :=
    continuous_finsetProd _ fun l _ =>
      (continuous_planeDerivFactor P hs (dirs l)).comp (continuous_apply (Sum.inl l))
  exact hDeriv.mul (continuous_planeLeafReadout
    (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0) P hs B)

/-- Each free loop coordinate appears as its own line momentum, so compact support on
the sampled lines controls products with continuous child symbols and permits the finite
exchange of their local sums. No bound uniform in the number of vertices is needed. -/
theorem routeB_routedIntegral_prod_sum
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (F : Fin q → ReferenceSamplingPlane → ℂ)
    (hF : ∀ e, Continuous (F e)) (hK : ∀ e, HasCompactSupport (F e))
    {I : V → Type*} [∀ v, Fintype (I v)] :
    let L := {e : Fin q // e ∉ Set.range G.parentLine}
    let W (k : L → ReferenceSamplingPlane) := ∏ e, F e (G.routeMomenta a k e)
    ∀ (ν : Measure (L → ReferenceSamplingPlane)) [IsFiniteMeasureOnCompacts ν]
      (H : ∀ v, I v → (L → ReferenceSamplingPlane) → ℂ),
      (∀ v i, Continuous (H v i)) →
      (∫ k, W k * ∏ v, ∑ i, H v i k ∂ν) =
        ∑ i : ∀ v, I v, ∫ k, W k * ∏ v, H v (i v) k ∂ν := by
  intro L W ν _ H hH
  have hWC : Continuous W := continuous_finsetProd _ fun e _ =>
    (hF e).comp (continuous_routeMomenta G a e)
  let K : Set (L → ReferenceSamplingPlane) := {k | ∀ e : L, k e ∈ tsupport (F e.val)}
  have hKC : IsCompact K := isCompact_pi_infinite (fun e => hK e.val)
  have hWK : HasCompactSupport W := by
    apply hKC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hKC.isClosed
    intro k hk e
    apply subset_closure
    have h := Finset.prod_ne_zero_iff.mp hk e.val (Finset.mem_univ _)
    rwa [DiracConnectedIncidence.routeMomenta_loop] at h
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  apply integral_finsetSum
  intro i _
  exact (hWC.mul (continuous_finsetProd _ fun v _ => hH v (i v))).integrable_of_hasCompactSupport
    (hWK.mul_right)

/-- Expand all local receiver permutations and field labels inside a connected native
loop. The momentum map on each child permutes its field slots and fixes its source slots. -/
theorem routeB_sampledLoop_expandReceiverActions
    (A : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q : ℕ} (G : DiracConnectedIncidence (Fin (r+1)) q)
    (a : Fin (r+1) → ReferenceSamplingPlane) (ω : Fin q → Fin 2)
    (f n : Fin (r+1) → ℕ) (B : SelectedPlaneWords) (c : ∀ v, Fin (n v) → Fin 3)
    (γ : ∀ v, Fin (f v) → Bool × Bool) (valid : Fin (r+1) → Prop) :
    let D := physicalNativeShellChart A
    let L := {e : Fin q // e ∉ Set.range G.parentLine}
    let ν : Measure (L → ReferenceSamplingPlane) := volume
    let W (k : L → ReferenceSamplingPlane) :=
      ∏ e, criticalComplexShells D z true j (ω e)
        (referenceWickAngularMomentum (G.routeMomenta a k e))
    ∀ μ : ∀ v, (L → ReferenceSamplingPlane) → Slots (f v) (n v) → Plane,
      (∀ v, Continuous (μ v)) →
      let I v := Equiv.Perm (Fin (f v)) × ReceiverLegs (f v)
      let read (v) (i : I v) (k : L → ReferenceSamplingPlane) :=
        (if valid v ∧ (fun l => (i.2 l).1) = γ v ∘ i.1 then (i.1.sign : ℂ) else 0) *
          receiverLeaf D (B (f v) (n v) i.2 (c v)) (selectedPlaneDirections ∘ i.2)
            (μ v k ∘ Equiv.sumCongr i.1 (Equiv.refl (Fin (n v))))
      (∫ k, W k * ∏ v, (if valid v then receiverAction D B (c v) (γ v) (μ v k) else 0) ∂ν) =
        ∑ i : ∀ v, I v, ∫ k, W k * ∏ v, read v (i v) k ∂ν := by
  intro D L ν W μ hμ I read
  let F (e : Fin q) := nativeLineMult D z j (ω e)
  have hW (k : L → ReferenceSamplingPlane) : W k = ∏ e, F e (G.routeMomenta a k e) := by
    apply Finset.prod_congr rfl
    intro e _
    unfold F nativeLineMult
    rw [← chirality_of_orientedFlavor D (ω e)]
    exact (vacuumPlaneLine_eq_sampled A z j (ω e) _).symm
  have hRead (v) (i : I v) : Continuous (read v i) := by
    let : IsFiniteMeasure (B (f v) (n v) i.2 (c v)).variation :=
      complexMeasure_isFiniteMeasure_variation _
    refine continuous_const.mul ((routeB_continuous_receiverLeaf D _ _).comp ?_)
    exact continuous_pi fun l => (continuous_apply _).comp (hμ v)
  have hExpand (v) (k : L → ReferenceSamplingPlane) :
      (if valid v then receiverAction D B (c v) (γ v) (μ v k) else 0) =
        ∑ i : I v, read v i k := by
    rw [Fintype.sum_prod_type]
    by_cases hv : valid v
    · simp only [hv, ite_true, read, true_and, receiverAction, receiverAlt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun β _ => by
        split <;> simp_all
    · simp [read, hv]
  simp_rw [hExpand, hW]
  let : IsFiniteMeasureOnCompacts ν := by dsimp only [ν]; infer_instance
  exact routeB_routedIntegral_prod_sum (I := I) G a F
    (fun e => continuous_nativeLineMult D z j hz (ω e))
    (fun e => hasCompactSupport_nativeLineMult D z j (ω e)) ν read hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
