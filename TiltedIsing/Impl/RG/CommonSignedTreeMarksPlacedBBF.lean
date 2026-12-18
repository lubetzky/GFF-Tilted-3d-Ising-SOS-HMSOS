-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacementSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBBFSupport
public import TiltedIsing.Impl.RG.JetKernelSymbol

/-! # The BBF bound on physical field and edge supports -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

/-- Full labels distinguish occurrences at the same physical location
when counting choices of the contraction line. -/
@[expose] noncomputable def correctionExpandedSupport (S : Finset FieldOccurrence) :
    Finset (FieldOccurrence × JetLeg) :=
  S ×ˢ Finset.univ

/-- The actual physical vacuum and field placements obey the same BBF
support bound. The output support is determined by the retained fields
and the original source word. -/
theorem correctionBBF_le_placedSupports
    [LinearOrder FieldOccurrence]
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a₀ c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c R < ⊤)
    {κ s c₁ cΓ a : ℝ} (G : JetKernelTreeShellControl (pairing T) κ s c₁ cΓ)
    (hs₁ : s ≤ 1) (ha : 0 ≤ a)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (z : Fin (q+q) → JetLeg × Pt) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (l : SourceWord) (owner : Fin l.length → Fin (r+1))
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (hk : ∀ u v, k u v = k v u)
    (hC : ∀ i j : Fin q,
      let b := z (Fin.castAdd q i)
      let w := z (Fin.natAdd q j)
      ENNReal.ofReal (‖(pairing T).value b w‖ *
        Real.exp (2*a*occurrenceEdgeCost (correctionSite b).1 (correctionSite w).1)) ≤
          k (correctionSite b).1 (correctionSite w).1) :
    let y := jetKernelOneStepOccurrences z α x
    let μ := fun v => counts (subword l owner v).get
    let S := correctionChildSupport f y μ
    let U := firstBulkSourceMarkedSupport
      (Finset.univ.image fun i => (correctionSite (α i, x i)).1) (counts l.get)
    let P := jetKernelOneStepInputProduct f
      (fun v b u => input T (subword l owner v) (f.words v).length b u) y
    let C := jetKernelOneStepCovariance (pairing T).value z
    U.Nonempty →
    ENNReal.ofReal (∑ V ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories V.toList f.blackVertex f.whiteVertex,
        ‖P * renormalizedVertexBBFChannel f C V h‖ * Real.exp (a * anchoredTreeLength U)) ≤
      ‖P‖ₑ * ENNReal.ofReal ((cΓ*s)^(q-r) * (∏ v, Real.exp (2*a*anchoredTreeLength (S v)))) *
        ∑ V : {V : Finset (ForestPair (Fin (r+1))) // V ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun u v => 2*k u.1 v.1)
            (correctionExpandedSupport (S (firstTreeLabelledParent V j)))
            (correctionExpandedSupport (S j.succ)) := by
  intro y μ S U P C hU
  by_cases hP : P = 0
  · simp [hP]
  have hChild (v : Fin (r+1)) :=
    input_placement_of_ne_zero T a₀ c R hR hW (subword l owner v) (f.words v).length
      (y ∘ (f.words v).get)
      (fun hz => hP (Finset.prod_eq_zero (Finset.mem_univ v) hz))
  have hplace := correctionSite_injective_on_owners f y (fun v => (hChild v).2)
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
  let bl (i : Fin q) : {u // u ∈ S (f.blackVertex i)} :=
    ⟨(correctionSite (y (b i))).1, correctionSite_mem_childSupport f y μ (b i)⟩
  let wh (j : Fin q) : {u // u ∈ S (f.whiteVertex j)} :=
    ⟨(correctionSite (y (w j))).1, correctionSite_mem_childSupport f y μ (w j)⟩
  have hcover : U ⊆ Finset.univ.biUnion S := by
    simpa only [U, S, μ, y, jetKernelOneStepOccurrences, Fin.append_right] using
      correctionOutputSupport_subset f y l owner (Fin.natAdd (q+q))
  have hbbf := correctionBBF_le_supportProducts G hs₁ f z S
    (fun v => correctionChildSupport_nonempty f y μ v (by have := (hChild v).1; omega)) bl wh
    U hU hcover a ha (correctionSite ∘ y ∘ b) (correctionSite ∘ y ∘ w)
    (fun v => correctionExpandedSupport (S v)) (fun u v => k u.1 v.1)
    (fun u v => hk u.1 v.1)
    (fun i j h => by
      have he := congrArg (fun v : Fin (q+q+n) => v.val) (hplace h)
      exact Fin.ext he)
    (fun i j h => by
      have he := congrArg (fun v : Fin (q+q+n) => v.val) (hplace h)
      change q + i.val = q + j.val at he
      exact Fin.ext (Nat.add_left_cancel he))
    (fun i => Finset.mem_product.mpr ⟨(bl i).2, Finset.mem_univ _⟩)
    (fun j => Finset.mem_product.mpr ⟨(wh j).2, Finset.mem_univ _⟩)
    (fun i j => by simpa only [b, w, bl, wh, y, jetKernelOneStepOccurrences,
      Function.comp_apply, Fin.append_left, jetKernelOneStepCovariance] using hC i j)
  rw [mul_assoc, ← ofReal_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbbf bot_le)
  rw [← ENNReal.ofReal_mul (norm_nonneg _)]
  simp only [norm_mul, mul_assoc, Finset.mul_sum]
  exact le_rfl

end TiltedIsing.Impl.RG.P188
