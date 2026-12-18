-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
public import TiltedIsing.Impl.RG.FirstSourcesProductExpansion
import Mathlib.Tactic

/-! # Actual torus source Taylor factors

A source variable remains attached to its original labelled quotient
edge. Interaction inputs use the exponential, and each free-source
input has strictly positive Taylor degree (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- The source argument on the actual input labels. -/
noncomputable def torusFirstTreesSourceArgument {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) :
    TorusFirstTreesInput T F → ℂ
  | .inl P => ∑ e ∈ P.val, A e
  | .inr e => A e.val

/-- Free-source vertices have no degree-zero term. -/
def torusFirstTreesPureSource {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} : TorusFirstTreesInput T F → Bool
  | .inl _ => false
  | .inr _ => true

/-- The product of original source factors has an absolutely convergent
Taylor expansion on each ordered input tuple, including repetitions.
The coefficients keep their actual source arguments. -/
theorem torusFirstTrees_sourceFactors_hasSum
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) (p : Fin r → TorusFirstTreesInput T F) :
    let coef v := firstSource_expCoefficient (torusFirstTreesPureSource (p v))
      (torusFirstTreesSourceArgument A (p v))
    (Summable (fun a : Fin r → ℕ => ‖∏ v, coef v (a v)‖)) ∧
      HasSum (fun a : Fin r → ℕ => ∏ v, coef v (a v))
        (∏ v, match p v with
          | .inl P => rgTorusPatternSourceMultiplier P A
          | .inr e => Complex.exp (A e.val) - 1) := by
  apply firstSource_fin_product_hasSum
  · intro v
    exact firstSource_expCoefficient_norm_summable _ _
  · intro v
    cases hp : p v with
    | inl P =>
      simpa [hp, torusFirstTreesSourceArgument, torusFirstTreesPureSource,
        rgTorusPatternSourceMultiplier, Complex.exp_sum] using
        firstSource_expCoefficient_hasSum false (∑ e ∈ P.val, A e)
    | inr e =>
      simpa [hp, torusFirstTreesSourceArgument, torusFirstTreesPureSource] using
        firstSource_expCoefficient_hasSum true (A e.val)

/-- Absolute torus Taylor variation at one node has the stated exponential
size factor or free-source factor. The radius is a bound at each edge. -/
theorem torusFirstTrees_sourceTaylorMass_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ)
    (hA : ∀ e, ‖A e‖ ≤ ρ) (p : TorusFirstTreesInput T F) :
    (∑' m, ‖firstSource_expCoefficient (torusFirstTreesPureSource p)
      (torusFirstTreesSourceArgument A p) m‖) ≤
      match p with
      | .inl P => Real.exp (ρ * rgTorusPatternSize P)
      | .inr _ => Real.exp ρ - 1 := by
  have hsum (pure : Bool) (z : ℂ) :
      (∑' m, ‖firstSource_expCoefficient pure z m‖) =
        (if pure then Real.exp ‖z‖ - 1 else Real.exp ‖z‖) := by
    rw [← (firstSource_expMajorant_hasSum pure ‖z‖).tsum_eq]
    apply tsum_congr
    intro m
    unfold firstSource_expCoefficient firstSource_expMajorant
    split_ifs
    · simp
    · simp [norm_div, norm_pow, Complex.norm_natCast]
  cases p with
  | inl P =>
    simp only [hsum, torusFirstTreesPureSource, torusFirstTreesSourceArgument, Bool.false_eq_true,
      ite_false]
    apply Real.exp_le_exp.mpr
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _e ∈ P.val, ρ := Finset.sum_le_sum fun e _ => hA e
      _ = _ := by simp [rgTorusPatternSize, mul_comm]
  | inr e =>
    simp only [hsum, torusFirstTreesPureSource, torusFirstTreesSourceArgument, ite_true]
    exact sub_le_sub_right (Real.exp_le_exp.mpr (hA e.val)) _

/-- The edge variables incident to an actual input, keeping the edge
orbit labels even when two orbits have the same quotient endpoints. -/
noncomputable def torusFirstTreesInputSourceEdges {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} :
    TorusFirstTreesInput T F → Finset (RGTorusEdgeOrbit T)
  | .inl P => P.val
  | .inr e => {e.val}

/-- An occurrence of an edge variable in the ordered input tuple.
Repeated edges in different inputs are allocated separately before
regrouping by the physical edge multi-index. -/
abbrev TorusFirstTreesSourceOccurrence {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F) :=
  Σ j : Fin r, {e // e ∈ torusFirstTreesInputSourceEdges (p j)}

/-- The physical Taylor index of an occurrence allocation, adding the
degrees on repeated copies of the same quotient edge (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def torusFirstTreesSourceAllocationIndex {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : TorusFirstTreesSourceOccurrence p → ℕ) : RGTorusEdgeOrbit T →₀ ℕ :=
  ∑ s, Finsupp.single s.2.val (m s)

/-- The degree used in the absolute Taylor norm is unchanged by identifying
copies of an edge in the tuple. -/
theorem torusFirstTrees_sourceAllocation_degree {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : TorusFirstTreesSourceOccurrence p → ℕ) :
    (torusFirstTreesSourceAllocationIndex p m).sum (fun _ k => k) = ∑ s, m s := by
  unfold torusFirstTreesSourceAllocationIndex
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

/-- Every positively marked source endpoint is visited by the original
input traversal. This charges source locations to the corresponding input
even when all the fermion fields have been contracted (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_sourceAllocation_marks_on_input {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : TorusFirstTreesSourceOccurrence p → ℕ)
    (x : Lozenge.QuotientHexVertex (rgPeriodLattice T.basis))
    (hx : x ∈ rgTorusEdgeFamilySupport (torusFirstTreesSourceAllocationIndex p m).support) :
    ∃ j, x ∈ torusFirstTreesInputSupport (p j) := by
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  have hm : ∃ s : TorusFirstTreesSourceOccurrence p, s.2.val = e := by
    by_contra! h
    apply (Finsupp.mem_support_iff.mp he)
    simp [torusFirstTreesSourceAllocationIndex, h]
  obtain ⟨⟨j, f⟩, hf⟩ := hm
  subst e
  have hp : f.val ∈ torusFirstTreesInputSourceEdges (p j) := f.property
  refine ⟨j, ?_⟩
  cases h : p j with
  | inl P =>
    apply Finset.mem_biUnion.mpr
    exact ⟨f.val, by simpa only [h, torusFirstTreesInputSourceEdges] using hp, hxe⟩
  | inr g =>
    have heq : f.val = g.val := by simpa [h, torusFirstTreesInputSourceEdges] using hp
    simpa only [torusFirstTreesInputSupport, heq] using hxe

/-- Coefficients for a finite Taylor allocation, with a zero constant
for the single-edge free-source input. Each factor includes its factorial. -/
noncomputable def torusFirstTreesSourceAllocationScalar {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : TorusFirstTreesSourceOccurrence p → ℕ) : ℝ :=
  ∏ s, firstSource_expMajorant (torusFirstTreesPureSource (p s.1)) 1 (m s)

/-- The absolute Taylor radius is paid per occurrence before grouping
repeated edges (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_sourceAllocation_radius {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : TorusFirstTreesSourceOccurrence p → ℕ) (ρ : ℝ) :
    torusFirstTreesSourceAllocationScalar p m *
        ρ^((torusFirstTreesSourceAllocationIndex p m).sum (fun _ k => k)) =
      ∏ s, firstSource_expMajorant (torusFirstTreesPureSource (p s.1)) ρ (m s) := by
  rw [torusFirstTrees_sourceAllocation_degree, ← Finset.prod_pow_eq_pow_sum]
  unfold torusFirstTreesSourceAllocationScalar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  unfold firstSource_expMajorant
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

/-- The regrouped coefficient on the actual physical edge multi-index.
All allocations of one edge, including repetitions, contribute to the
same coefficient. -/
noncomputable def torusFirstTreesSourceCoefficient {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : RGTorusEdgeOrbit T →₀ ℕ) : ℝ :=
  ∑' n : {n : TorusFirstTreesSourceOccurrence p → ℕ //
      torusFirstTreesSourceAllocationIndex p n = m},
    torusFirstTreesSourceAllocationScalar p n.val

/-- Absolute Taylor mass after regrouping at a nonnegative radius.
The product keeps all edge labels and each free-source factor. -/
theorem torusFirstTrees_sourceCoefficient_hasSum {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    HasSum (fun m : RGTorusEdgeOrbit T →₀ ℕ =>
      torusFirstTreesSourceCoefficient p m * ρ^(m.sum (fun _ k => k)))
      (∏ s : TorusFirstTreesSourceOccurrence p,
        if torusFirstTreesPureSource (p s.1) then Real.exp ρ - 1 else Real.exp ρ) := by
  let O := TorusFirstTreesSourceOccurrence p
  let e : Fin (Fintype.card O) ≃ O := (Fintype.equivFin O).symm
  let pure (s : O) := torusFirstTreesPureSource (p s.1)
  let term (s : O) := firstSource_expMajorant (pure s) ρ
  let val (s : O) := if pure s then Real.exp ρ - 1 else Real.exp ρ
  have h : HasSum (fun n : O → ℕ => ∏ s, term s (n s)) (∏ s, val s) := by
    apply (Equiv.arrowCongr e (Equiv.refl ℕ)).hasSum_iff.mp
    have hf := (firstSource_fin_product_hasSum (Fintype.card O) (term ∘ e) (val ∘ e)
      (fun j => firstSource_expMajorant_norm_summable (pure (e j)) ρ hρ)
      (fun j => firstSource_expMajorant_hasSum (pure (e j)) ρ)).2
    rw [Fintype.prod_equiv e (val ∘ e) val (fun _ => rfl)] at hf
    convert hf using 1
    funext n
    exact (Fintype.prod_equiv e (fun j => term (e j) (n j)) _
      (fun j => by simp [Equiv.arrowCongr])).symm
  have hh := h.tsum_fiberwise (torusFirstTreesSourceAllocationIndex p)
  convert hh using 1
  funext m
  unfold torusFirstTreesSourceCoefficient
  rw [← tsum_mul_right]
  apply tsum_congr
  intro n
  exact (congrArg (fun k : RGTorusEdgeOrbit T →₀ ℕ =>
    torusFirstTreesSourceAllocationScalar p n.val * ρ^(k.sum (fun _ j => j))) n.property).symm.trans
    (torusFirstTrees_sourceAllocation_radius p n.val ρ)

end TiltedIsing.Impl.RG
