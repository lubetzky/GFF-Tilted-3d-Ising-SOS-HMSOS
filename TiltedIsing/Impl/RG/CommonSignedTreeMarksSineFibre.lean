-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFiniteDerivative

import Mathlib.Tactic

/-! # Signed covariance marks commute with the sine displacement sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory Grassmann
open scoped BigOperators

/-- The line and cofactor marks of the actual compatible history,
including its two signs and the original interpolation measure. -/
@[expose] noncomputable def wickHistoryMarkedChannel {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  (d.wickSign * (contractionHistorySign h.2.val : ℂ)) *
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      jetWickHistorySignedMarks h.1.val d.blackVertex d.whiteVertex C dC t h.2.val

/-- The derivative of the compatible signed channel is its original
line and entry insertions, with the exterior coordinate of the
canonical ordered word. -/
theorem wickHistory_hasDerivAt_markedChannel {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) :
    HasDerivAt (fun θ : ℝ =>
      renormalizedVertexBBFChannel d (C + (θ : ℂ) • dC) h.1.val h.2.val)
      (wickHistoryMarkedChannel d h C dC) 0 := by
  have ht := jetWickHistoryIntegral_hasDerivAt_signedMarks h.1.val h.1.property
    d.blackVertex d.whiteVertex C dC h.2.val
  have hsign := ht.const_mul (d.wickSign * (contractionHistorySign h.2.val : ℂ))
  simpa only [wickHistoryMarkedChannel, jetWickHistorySignedMarks, renormalizedVertexBBFChannel,
    renormalizedExternalVectors_monomial, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, integral_const_mul, mul_one, mul_assoc] using hsign

/-- Signed displacement sums on the original covariance commute with
a line or cofactor variation. The matching full ordinary and
differentiated matrices on the right are centered in the same
occurrence labels. All sums over moved sites occur before moduli. -/
theorem wickHistoryMarkedChannel_sum_displacements {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (a b : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt)
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
    let C (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (u v : Fin q → Bool) :
        Matrix (Fin q) (Fin q) ℂ := fun i j =>
      G ((x i).1, sineWickSite (a i) (x i).2 (u i))
        ((y j).1, sineWickSite (b j) (y j).2 (v j))
    let E (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
        Matrix (Fin q) (Fin q) ℂ := fun i j =>
      sineWickCovariance G (a i) (b j) (x i) (y j)
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      ((∏ i, (sineWickWeight (a i) (u i) : ℂ)) * (∏ j, (sineWickWeight (b j) (v j) : ℂ))) *
        wickHistoryMarkedChannel d h (C g u v) (C dg u v)) =
      wickHistoryMarkedChannel d h (E g) (E dg) := by
  intro C E
  let G (θ : ℝ) (u v : JetLeg × Pt) := g u v + (θ : ℂ) * dg u v
  let weight (u v : Fin q → Bool) :=
    (∏ i, (sineWickWeight (a i) (u i) : ℂ)) * (∏ j, (sineWickWeight (b j) (v j) : ℂ))
  have hC (θ : ℝ) (u v : Fin q → Bool) : C (G θ) u v = C g u v + (θ : ℂ) • C dg u v := rfl
  have hE (θ : ℝ) : E (G θ) = E g + (θ : ℂ) • E dg := by
    ext i j
    let w (u v : Bool) := (sineWickWeight (a i) u : ℂ) * (sineWickWeight (b j) v : ℂ)
    let l (u : Bool) := ((x i).1, sineWickSite (a i) (x i).2 u)
    let m (v : Bool) := ((y j).1, sineWickSite (b j) (y j).2 v)
    change (∑ u : Bool, ∑ v : Bool, w u v * (g (l u) (m v) + (θ : ℂ) * dg (l u) (m v))) =
      (∑ u : Bool, ∑ v : Bool, w u v * g (l u) (m v)) +
        (θ : ℂ) * ∑ u : Bool, ∑ v : Bool, w u v * dg (l u) (m v)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hsum (θ : ℝ) :
      (∑ u : Fin q → Bool, ∑ v : Fin q → Bool, weight u v *
          renormalizedVertexBBFChannel d (C (G θ) u v) h.1.val h.2.val) =
        renormalizedVertexBBFChannel d (E (G θ)) h.1.val h.2.val :=
    wickHistory_sum_channel d h (fun i u => (sineWickWeight (a i) u : ℂ))
      (fun j v => (sineWickWeight (b j) v : ℂ))
      (fun i j u v => (G θ) ((x i).1, sineWickSite (a i) (x i).2 u)
        ((y j).1, sineWickSite (b j) (y j).2 v))
  have hdiff : HasDerivAt
      (fun θ : ℝ => ∑ u, ∑ v, weight u v *
        renormalizedVertexBBFChannel d (C (G θ) u v) h.1.val h.2.val)
      (∑ u, ∑ v, weight u v * wickHistoryMarkedChannel d h (C g u v) (C dg u v)) 0 := by
    apply HasDerivAt.fun_sum
    intro u _
    apply HasDerivAt.fun_sum
    intro v _
    apply HasDerivAt.const_mul
    simpa only [hC] using wickHistory_hasDerivAt_markedChannel d h (C g u v) (C dg u v)
  simp_rw [hsum, hE] at hdiff
  exact hdiff.unique (wickHistory_hasDerivAt_markedChannel d h (E g) (E dg))

end TiltedIsing.Impl.RG.Packet3
