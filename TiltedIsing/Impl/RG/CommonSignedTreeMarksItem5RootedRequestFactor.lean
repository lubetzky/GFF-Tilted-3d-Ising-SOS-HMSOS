-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestProduct

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthFactor

/-! # Parent factor of the translation-uniform original-cutoff branch envelope -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem engineering_weight_translate (p : Item5RemainderSlot) (b t : ℝ) (u : Pt) :
    let W (q : Item5RemainderSlot) := ENNReal.ofReal (b ^ q.degree / q.degree.factorial *
      t ^ (-engineeringDimension q.degree q.word.length) * t ^ jetWordOrder q.legs)
    W (p.translateSources u) = W p := by
  intro W
  simp only [W, Item5RemainderSlot.translateSources, List.length_map]

private theorem enorm_mul_lineProd {ι : Type} [Fintype ι] (M : ℂ) (L : ι → ℝ)
    (hL : ∀ i, 0 ≤ L i) :
    ‖M‖ₑ * (∏ i, ENNReal.ofReal (L i)) = ENNReal.ofReal (‖M‖ * ∏ i, L i) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hL i),
    ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]

private theorem placement_fields {q n m : ℕ} {u : Pt}
    (p : (Fin (q + q + n) → JetLeg × Pt) × Item5PinnedSources m u) :
    jetKernelOneStepOccurrences (p.1 ∘ Fin.castAdd n) (Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q))
      (Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)) = p.1 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · exact Fin.append_left _ _ k
  · exact (Fin.append_right _ _ k).trans Prod.mk.eta

/-- Evaluate the normalized Wick factor at the zero anchor. This
translation leaves the original Wick word and chosen mark intact, and
the modulus encloses the complete signed factor. -/
theorem rootedBranchFactor_eq_zeroAnchor {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (κ b t τ : ℝ) (u : Pt) :
    rootedBranchFactor X Y j d pivot v κ b t τ u =
      rootedBranchFactor X Y j d pivot v κ b t τ 0 := by
  let q (y : Pt) := (item5PinnedBranchEquiv d.family pivot v.2.1 y).symm v.2.2.2.2
  let addr (y : Pt) := item5BranchAddressAt v.2.1 (q y) v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l (y : Pt) := Prod.fst ∘ (q y).1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x (y : Pt) := Prod.snd ∘ (q y).1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let H : Hist j := fun k => X.history k.val
  let K : Hist j := fun k => Y.history k.val
  let M (y : Pt) := (addr y).wickFactor (D := D) H K (X.source j) (Y.source j)
    d.mask (X.paired j).value (Y.paired j).value (l y) (x y)
  let s := infraredScale D.shell j
  let h := v.2.2.1
  let W (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) k :=
    Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z) k).1 (wickLineSites h.2.val (Prod.snd ∘ z) k).2)
  let E (p : Item5RemainderSlot) := ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
    t ^ (-engineeringDimension p.degree p.word.length) * t ^ jetWordOrder p.legs)
  let p (y : Pt) := ((rootedEquiv (u := y) pivot).symm v).probeSlot
  have hslot : p u = (p 0).translateSources u := rooted_probeSlot_translate d pivot v u
  have hE : E (p u) = E (p 0) :=
    (congrArg E hslot).trans (engineering_weight_translate (p 0) b t u)
  let z (y : Pt) := jetKernelOneStepOccurrences (addr y).2.2.1 (l y) (x y)
  have hz (y : Pt) : z y = (q y).1 := @placement_fields d.pairs d.external m y (q y)
  have hnorm (y : Pt) := item5_rootedBranch_norm_wickFactor_mul_weight_eq (D := D)
    pivot v.2.1 y v.2.2.2.2.1 v.2.2.2.2.2 h v.2.2.2.1.1 v.2.2.2.1.2 H K
    (X.source j) (Y.source j) d.mask (X.paired j) (Y.paired j) (κ + τ) s
  have hreal : ‖M u‖ * (∏ k, W (q u).1 k) = ‖M 0‖ * ∏ k, W (q 0).1 k :=
    (hnorm u).trans (hnorm 0).symm
  have hwick : ‖M u‖ₑ * (∏ k, ENNReal.ofReal (W (z u) k)) =
      ‖M 0‖ₑ * (∏ k, ENNReal.ofReal (W (z 0) k)) := by
    rw [hz u, hz 0]
    rw [enorm_mul_lineProd _ _ (fun _ => Real.exp_nonneg _),
      enorm_mul_lineProd _ _ (fun _ => Real.exp_nonneg _), hreal]
  change (d.external.factorial : ENNReal)⁻¹ * E (p u) * _ =
    (d.external.factorial : ENNReal)⁻¹ * E (p 0) * _
  exact congrArg₂ (· * ·) (congrArg ((d.external.factorial : ENNReal)⁻¹ * ·) hE) hwick

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
