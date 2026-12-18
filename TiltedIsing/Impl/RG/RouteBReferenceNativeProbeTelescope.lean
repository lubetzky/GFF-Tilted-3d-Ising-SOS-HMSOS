-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbePinned
public import TiltedIsing.Impl.Reference.PositionTorusHistoryTelescope

/-! # Signed changes of the incoming words in the native diagonal probe -/

public section

open Filter MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At a retained subset, replacing the finite native words by the
periodized plane words gives a sum of terms with one differenced
vertex. The replacement is made before taking the norm of the probe. -/
theorem routeB_nativeOutgoingProbe_subset_sub_eq_vertexSum_of_finite
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (d : Fin (r+1) → ℂ) (orderFactor a : ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let coeff (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
      K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep W d orderFactor
    let splice (i k : Fin (r+1)) := if k = i then U k - V k else if k < i then U k else V k
    let read (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
      nativeOutgoingProbe D g w L (j+1)
        (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) (coeff W))
    IsFiniteMeasure (coeff U).variation → IsFiniteMeasure (coeff V).variation →
    (∀ i, IsFiniteMeasure (coeff (splice i)).variation) →
    read U - read V = ∑ i, read (splice i) := by
  classical
  intro c T coeff splice read hU hV hSplice
  letI : IsFiniteMeasure (coeff U).variation := hU
  letI : IsFiniteMeasure (coeff V).variation := hV
  letI (i : Fin (r+1)) : IsFiniteMeasure (coeff (splice i)).variation := hSplice i
  let test (y : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c L T a (nativeOutgoingProbe D g w L (j+1))
      K.colors (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl)
  obtain ⟨hm, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    (nativeOutgoingProbe D g w L (j+1)) K.colors
    (fun l => (K.directions dirs l).map ![(1,0),(0,1)])
  have hTest : Measurable test :=
    hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l))
  have hInt (μ : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure μ.variation] : μ.Integrable test :=
    Integrable.of_bound hTest.aestronglyMeasurable B
      (Eventually.of_forall fun y => hB (y ∘ Sum.inl))
  have hPair (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure (coeff W).variation] :
      read W = (T : ℂ)^2 * ∫ᵛ y, test y ∂[ContinuousLinearMap.mul ℝ ℂ; coeff W] :=
    routeB_nativeOutgoingProbe_pairedWord_eq_pinned D g w L T (j+1) a K.colors
      (K.directions dirs) (coeff W)
  have hDiff : coeff U - coeff V = ∑ i, coeff (splice i) :=
    K.coefficientT_sub_eq_sum D g j hL root dirs keep U V d orderFactor
  rw [hPair U, hPair V, ← mul_sub, ← VectorMeasure.integral_sub_vectorMeasure
    (hInt (coeff U)) (hInt (coeff V)), hDiff,
    VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => hInt (coeff (splice i))),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hPair (splice i)).symm

end TiltedIsing.Impl.Reference.Packet7R1
