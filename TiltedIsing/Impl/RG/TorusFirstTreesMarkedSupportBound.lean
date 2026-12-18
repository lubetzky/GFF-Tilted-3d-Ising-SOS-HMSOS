-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientHistoryCover
public import TiltedIsing.Impl.RG.TorusFirstTreesConnectedSupportBound
import TiltedIsing.Impl.RG.FirstTreesHistoryCoverage
import Mathlib.Tactic

/-! # Quotient marked cumulants and positive support products

The norm is on the quotient positions of the external fields. The
twisted-grid Gram determinant is used before the endpoint sums are
relaxed, with one external slot held at the fixed root.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal

namespace TiltedIsing.Impl.RG
open Grassmann

private theorem markedChoice_coverage
    {q r t D : ℕ} {A X : Type*} [Fintype A] [Nonempty A]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (black white : Fin q → A)
    (hb : ∀ i, block (black i) = family.blackVertex i)
    (hw : ∀ j, block (white j) = family.whiteVertex j)
    (site : A → X) (centre : Fin t → A) (output : Fin D → X)
    (marks : Finset X) (hmarks : ∀ x ∈ marks, x ∈ Set.range site)
    (a : ℝ) (ha : 0 ≤ a) :
    let cost (x y : X) := 2*a*torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
    let internal := ∑ edge ∈ inputs.edgeFinset,
      Sym2.lift ⟨fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position (site x)) (position (site y)),
        fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩ edge
    ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
    ∀ h ∈ compatibleContractionHistories S.toList family.blackVertex family.whiteVertex,
    ∀ f : Fin t → Fin D,
      Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ (Finset.univ.image f).image output)) ≤
        Real.exp (2*a*internal + torusFirstTreesHistoryLength
          (fun i j => cost (site (black i)) (site (white j))) h) *
        ∏ i, Real.exp (cost (site (centre i)) (output (f i))) := by
    intro cost internal
    intro S hS h hh f
    have hconn := (wickSpanningTrees_isTree hS).connected
    have hcov := torusFirstTrees_historyCover_quotient_marks Γ position block inputs
      (forestEdgeSetGraph (fun e => e.1.1) (fun e => e.1.2) S) hconn hinput S.toList
      (fun i j hij => by
        have he : s(i,j) ∈ (forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
          (fun e => e.1.2) S).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hij
        rw [forestEdgeSetGraph_edgeFinset] at he
        obtain ⟨e, he, hij⟩ := Finset.mem_image.mp he
        exact ⟨e, Finset.mem_toList.mpr he, hij.symm⟩)
      family.blackVertex family.whiteVertex black white hb hw h (Finset.mem_filter.mp hh).2
      site centre (output ∘ f) marks hmarks a ha
    simpa only [Finset.image_image, cost, Function.comp_apply] using hcov

/-- A balanced complete occurrence choice is estimated in the quotient
spatial norm by the support tree and its single marked leg. -/
theorem torusFirstTrees_markedChoice_le_of_siteBudgets_withSourceMarks
    {q r m d t : ℕ} {A X H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H) (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (black white : Fin q → A)
    (hb : ∀ i, block (black i) = family.blackVertex i)
    (hw : ∀ j, block (white j) = family.whiteVertex j)
    (site : A → X) (centre : Fin t → A)
    (support : Fin (r+1) → Finset X) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (hiB : Function.Injective (fun i => (family.blackVertex i, site (black i))))
    (hiW : Function.Injective (fun j => (family.whiteVertex j, site (white j))))
    (hB : ∀ i, site (black i) ∈ support (family.blackVertex i))
    (hW : ∀ j, site (white j) ∈ support (family.whiteVertex j))
    (output : Fin (2*d) → X) (root : Fin (2*d))
    (marks : Finset X) (hmarks : ∀ x ∈ marks, ∃ i : A, site i = x)
    (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, ENNReal.ofReal (‖C (b i) (w j)‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (position (site (black i))) (position (site (white j))))) ≤
          k (site (black i)) (site (white j)))
    (external profile : Fin t → ℝ)
    (he : ∀ j, 0 ≤ external j) (hp : ∀ j, 0 ≤ profile j)
    (hmark : ∀ j, ‖e j root‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (centre j))) (position (output root))) ≤ external j * profile j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (centre j))) (position (output y)))) ≤ external j) :
    let internal := ∑ edge ∈ inputs.edgeFinset,
      Sym2.lift ⟨fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position (site x)) (position (site y)),
        fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩ edge
    (∑ U, ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output)) else 0)) ≤
      ENNReal.ofReal ((((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) *
        ∏ i, external i) * Real.exp (2*a*internal) * ∑ j, profile j) *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  intro internal
  let cost (x y : X) := 2*a*torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
  let leg i y := Real.exp (cost (site (centre i)) (output y))
  let W (U : Finset (Fin (2*d))) :=
    Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output))
  let contraction : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    (Real.exp (cost (site (black i)) (site (white j))) : ℂ) * C (b i) (w j)
  have hcover := markedChoice_coverage Γ position family block inputs hinput black white
    hb hw site centre output marks hmarks a ha
  have hp' : (∑ i : Fin t, (‖e i root‖ * leg i root) *
        ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ * leg j y) ≤
      (∏ i, external i) * ∑ i, profile i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hs (j : Fin t) : 0 ≤ ∑ y, ‖e j y‖ * leg j y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hl := Finset.prod_le_prod₀ (s := Finset.univ.erase i)
      (fun j _ => hs j) (fun j _ => hleg j)
    have hm := mul_le_mul (hmark i) hl
      (Finset.prod_nonneg fun j _ => hs j) (mul_nonneg (he i) (hp i))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simpa only [leg, cost, mul_comm, mul_left_comm, mul_assoc] using hm
  have hfinite := torusFirstTrees_markedCumulant_le_of_historyCover C family b w e u v
    heven hgram root W (fun _ => (Real.exp_pos _).le) leg (fun _ _ => (Real.exp_pos _).le)
    (fun i j => cost (site (black i)) (site (white j))) (2*a*internal) hcover
  have hwood := firstTreeEndpointSum_le_supportProducts family.blackVertex family.whiteVertex
    contraction (site ∘ black) (site ∘ white) support k hk hiB hiW hB hW
    (fun i j => by
      simpa only [contraction, cost, Function.comp_apply, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm] using hC i j)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun U _ => by split_ifs <;> positivity)]
  apply (ENNReal.ofReal_le_ofReal hfinite).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg _ _ contraction)]
  have hG : 0 ≤ ((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) * Real.exp (2*a*internal) := by
    positivity
  have hp'' := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp' hG)
  refine (mul_le_mul hwood hp'' bot_le bot_le).trans_eq ?_
  rw [mul_comm]
  congr 1
  ring

/-- Bound one choice with an output root and no prescribed source marks. -/
theorem torusFirstTrees_markedChoice_le_of_siteBudgets
    {q r m d t : ℕ} {A X H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H) (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (black white : Fin q → A)
    (hb : ∀ i, block (black i) = family.blackVertex i)
    (hw : ∀ j, block (white j) = family.whiteVertex j)
    (site : A → X) (centre : Fin t → A)
    (support : Fin (r+1) → Finset X) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (hiB : Function.Injective (fun i => (family.blackVertex i, site (black i))))
    (hiW : Function.Injective (fun j => (family.whiteVertex j, site (white j))))
    (hB : ∀ i, site (black i) ∈ support (family.blackVertex i))
    (hW : ∀ j, site (white j) ∈ support (family.whiteVertex j))
    (output : Fin (2*d) → X) (root : Fin (2*d)) (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, ENNReal.ofReal (‖C (b i) (w j)‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (position (site (black i))) (position (site (white j))))) ≤
          k (site (black i)) (site (white j)))
    (external profile : Fin t → ℝ)
    (he : ∀ j, 0 ≤ external j) (hp : ∀ j, 0 ≤ profile j)
    (hmark : ∀ j, ‖e j root‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (centre j))) (position (output root))) ≤ external j * profile j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (centre j))) (position (output y)))) ≤ external j) :
    let internal := ∑ edge ∈ inputs.edgeFinset,
      Sym2.lift ⟨fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position (site x)) (position (site y)),
        fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩ edge
    (∑ U, ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (U.image output)) else 0)) ≤
      ENNReal.ofReal ((((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) *
        ∏ i, external i) * Real.exp (2*a*internal) * ∑ j, profile j) *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  simpa only [Finset.empty_union] using
    torusFirstTrees_markedChoice_le_of_siteBudgets_withSourceMarks Γ position C family b w e u v
      heven hgram block inputs hinput black white hb hw site centre support k hk hiB hiW hB hW
      output root ∅ (fun _ h => (Finset.notMem_empty _ h).elim) a ha hC external profile he hp hmark hleg

/-- An input-source root does not pin an output leg. Every source
endpoint is retained in the quotient weight, including for scalar output. -/
theorem torusFirstTrees_sourceInputChoice_le_of_siteBudgets
    {q r m d t : ℕ} {A X H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H) (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (black white : Fin q → A)
    (hb : ∀ i, block (black i) = family.blackVertex i)
    (hw : ∀ j, block (white j) = family.whiteVertex j)
    (site : A → X) (centre : Fin t → A)
    (support : Fin (r+1) → Finset X) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (hiB : Function.Injective (fun i => (family.blackVertex i, site (black i))))
    (hiW : Function.Injective (fun j => (family.whiteVertex j, site (white j))))
    (hB : ∀ i, site (black i) ∈ support (family.blackVertex i))
    (hW : ∀ j, site (white j) ∈ support (family.whiteVertex j))
    (output : Fin (2*d) → X)
    (marks : Finset X) (hmarks : ∀ x ∈ marks, x ∈ Set.range site)
    (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, ENNReal.ofReal (‖C (b i) (w j)‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (position (site (black i))) (position (site (white j))))) ≤
          k (site (black i)) (site (white j)))
    (external : Fin t → ℝ)
    (hleg : ∀ j, (∑ y, ‖e j y‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (centre j))) (position (output y)))) ≤ external j) :
    let internal := ∑ edge ∈ inputs.edgeFinset,
      Sym2.lift ⟨fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position (site x)) (position (site y)),
        fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩ edge
    (∑ U, ENNReal.ofReal (
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output)))) ≤
      ENNReal.ofReal ((((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) *
        ∏ i, external i) * Real.exp (2*a*internal)) *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  intro internal
  let cost (x y : X) := 2*a*torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
  let leg i y := Real.exp (cost (site (centre i)) (output y))
  let W (U : Finset (Fin (2*d))) :=
    Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output))
  let contraction : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    (Real.exp (cost (site (black i)) (site (white j))) : ℂ) * C (b i) (w j)
  have hcover := markedChoice_coverage Γ position family block inputs hinput black white
    hb hw site centre output marks hmarks a ha
  have hfinite := torusFirstTrees_sourceInputCumulant_le_of_historyCover C family b w e u v
    heven hgram W (fun _ => (Real.exp_pos _).le) leg (fun _ _ => (Real.exp_pos _).le)
    (fun i j => cost (site (black i)) (site (white j))) (2*a*internal) hcover
  have hwood := firstTreeEndpointSum_le_supportProducts family.blackVertex family.whiteVertex
    contraction (site ∘ black) (site ∘ white) support k hk hiB hiW hB hW
    (fun i j => by
      simpa only [contraction, cost, Function.comp_apply, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm] using hC i j)
  have hp : (∏ i : Fin t, ∑ y, ‖e i y‖ * leg i y) ≤ ∏ i, external i :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp [leg]; positivity)
      (fun i _ => hleg i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun U _ => by positivity)]
  apply (ENNReal.ofReal_le_ofReal hfinite).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg _ _ contraction)]
  have hG : 0 ≤ ((∏ i, max 1 ‖u i‖) * ∏ j, max 1 ‖v j‖) * Real.exp (2*a*internal) := by
    positivity
  have hbudget := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hG)
  refine (mul_le_mul hwood hbudget bot_le bot_le).trans_eq ?_
  rw [mul_comm]
  congr 1
  ring

/-- Sum the balanced choices for the actual complete-word cumulant.
The marked output remains at one site, and the internal graph is charged
once at each original input, including inputs with no external field. -/
theorem torusFirstTrees_allChoices_marked_le_of_siteBudgets_withSourceMarks
    {N r m d : ℕ} {A X H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (slot : Fin N → A) (hslot : ∀ j, block (slot j) = family.owner j)
    (site : A → X) (support : Fin (r+1) → Finset X) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j, site (slot j))) {j | colour j = true})
    (hw : Set.InjOn (fun j => (family.owner j, site (slot j))) {j | colour j = false})
    (hpos : ∀ j, site (slot j) ∈ support (family.owner j))
    (output : Fin (2*d) → X) (root : Fin (2*d))
    (marks : Finset X) (hmarks : ∀ x ∈ marks, ∃ i : A, site i = x)
    (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, colour i = true → colour j = false →
      ENNReal.ofReal (‖C (b i) (w j)‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (position (site (slot i))) (position (site (slot j))))) ≤ k (site (slot i)) (site (slot j)))
    (external profile : Fin N → ℝ)
    (he : ∀ j, 0 ≤ external j) (hp : ∀ j, 0 ≤ profile j)
    (hmark : ∀ j, ‖e j root‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (slot j))) (position (output root))) ≤ external j * profile j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (slot j))) (position (output y)))) ≤ external j) :
    let internal := ∑ edge ∈ inputs.edgeFinset,
      Sym2.lift ⟨fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position (site x)) (position (site y)),
        fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩ edge
    (∑ U, ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeOriginalFastVectors colour b w + fun j => (0, e j))))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output)) else 0)) ≤
      ENNReal.ofReal ((∏ j, (external j + if colour j then max 1 ‖u j‖ else max 1 ‖v j‖)) *
        Real.exp (2*a*internal) * ∑ j, profile j) *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  intro internal
  let choices := (Finset.univ : Finset (Finset (Fin N))).filter
    (fun E => firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
  let z := fun E U => (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))
  let fast j := if colour j then max 1 ‖u j‖ else max 1 ‖v j‖
  let cost (E : Finset (Fin N)) := (∏ j ∈ E, fast j) * ∏ j ∈ Eᶜ, external j
  let factor := Real.exp (2*a*internal) * ∑ j, profile j
  let weight := fun (U : Finset (Fin (2*d))) =>
    Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output))
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  have hf (j : Fin N) : 0 ≤ fast j := by dsimp [fast]; split <;> positivity
  have hcost (E : Finset (Fin N)) : 0 ≤ cost E :=
    mul_nonneg (Finset.prod_nonneg fun j _ => hf j) (Finset.prod_nonneg fun j _ => he j)
  have hfactor : 0 ≤ factor := mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => hp j)
  have hfpoint (E : Finset (Fin N)) (hE : E ∈ choices) :
      (∑ U, ENNReal.ofReal (if root ∈ U then ‖z E U‖ * weight U else 0)) ≤
        ENNReal.ofReal (cost E * factor) * trees := by
    let role := firstTreeChoiceRole colour E
    let h := (Finset.mem_filter.mp hE).2
    let black := firstTreeRoleBlackSlot role h
    let white := firstTreeRoleWhiteSlot role h
    let ext := firstTreeRoleExternalSlot role h
    let fam := firstTreeOccurrenceRelabel family (firstTreeBalancedRoleEnum role h)
    have Hblack (i : Fin _) : colour (black i) = true :=
      firstTreeChoiceRole_black_colour colour E _ (firstTreeRoleBlackSlot_role role h i)
    have Hwhite (j : Fin _) : colour (white j) = false :=
      firstTreeChoiceRole_white_colour colour E _ (firstTreeRoleWhiteSlot_role role h j)
    have hbound := torusFirstTrees_markedChoice_le_of_siteBudgets_withSourceMarks Γ position C fam
      (b ∘ black) (w ∘ white) (e ∘ ext) (u ∘ black) (v ∘ white)
      (firstTreeOccurrenceRelabel_even family _ heven) (fun i j => hgram _ _ (Hblack i) (Hwhite j))
      block inputs hinput (slot ∘ black) (slot ∘ white)
      (fun i => hslot (black i)) (fun j => hslot (white j)) site (slot ∘ ext)
      support k hk
      (fun i j hij => firstTreeRoleBlackSlot_injective role h (hb (Hblack i) (Hblack j) hij))
      (fun i j hij => firstTreeRoleWhiteSlot_injective role h (hw (Hwhite i) (Hwhite j) hij))
      (fun i => hpos (black i)) (fun j => hpos (white j))
      output root marks hmarks a ha (fun i j => hC _ _ (Hblack i) (Hwhite j))
      (external ∘ ext) (profile ∘ ext) (fun i => he (ext i)) (fun i => hp (ext i))
      (fun i => hmark (ext i)) (fun i => hleg (ext i))
    have hbudget := torusFirstTrees_balancedChoice_cost colour E h
      (fun j => max 1 ‖u j‖) (fun j => max 1 ‖v j‖) external
    change (((∏ i, max 1 ‖u (black i)‖) * ∏ j, max 1 ‖v (white j)‖) *
      ∏ i, external (ext i)) = cost E at hbudget
    have hpoly := firstTreeBalancedChoice_cumulant C family (firstTreeChoiceRole colour E) h b w e
    dsimp only [z, weight]
    simp_rw [hpoly]
    apply hbound.trans
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply ENNReal.ofReal_le_ofReal
    simp only [Function.comp_apply, hbudget, factor, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (firstTreeRole_marking_sum_le role h profile hp)
      (mul_nonneg (hcost E) (Real.exp_pos _).le)
  have hz (U : Finset (Fin (2*d))) :
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
          (family.insertion (firstTreeOriginalFastVectors colour b w + fun j => (0, e j)))) =
        ∑ E ∈ choices, z E U := by
    simpa only [choices, z, eq_comm] using
      firstTreeActualCoefficient_balanced_choices C family colour b w e U
  calc
    _ ≤ ∑ U : Finset (Fin (2*d)), ∑ E ∈ choices,
        ENNReal.ofReal (if root ∈ U then ‖z E U‖ * weight U else 0) := by
      apply Finset.sum_le_sum
      intro U _
      by_cases hr : root ∈ U
      · simp only [hr, ite_true]
        rw [hz, ← ENNReal.ofReal_sum_of_nonneg (fun E _ => by dsimp [weight]; positivity),
          ← Finset.sum_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le)
      · simp [hr]
    _ = ∑ E ∈ choices, ∑ U : Finset (Fin (2*d)),
        ENNReal.ofReal (if root ∈ U then ‖z E U‖ * weight U else 0) := Finset.sum_comm
    _ ≤ ∑ E ∈ choices, ENNReal.ofReal (cost E * factor) * trees :=
      Finset.sum_le_sum (fun E h => hfpoint E h)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun E _ => mul_nonneg (hcost E) hfactor), ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      change (∑ E ∈ choices, cost E) * factor ≤ (∏ j, (external j + fast j)) * factor
      apply mul_le_mul_of_nonneg_right _ hfactor
      simpa only [cost, fast, add_comm] using firstTreeRestrictedChoiceSum_le
        fast external hf he choices

/-- Output-rooted estimate with the source marks empty. -/
theorem torusFirstTrees_allChoices_marked_le_of_siteBudgets
    {N r m d : ℕ} {A X H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (slot : Fin N → A) (hslot : ∀ j, block (slot j) = family.owner j)
    (site : A → X) (support : Fin (r+1) → Finset X) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j, site (slot j))) {j | colour j = true})
    (hw : Set.InjOn (fun j => (family.owner j, site (slot j))) {j | colour j = false})
    (hpos : ∀ j, site (slot j) ∈ support (family.owner j))
    (output : Fin (2*d) → X) (root : Fin (2*d)) (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, colour i = true → colour j = false →
      ENNReal.ofReal (‖C (b i) (w j)‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (position (site (slot i))) (position (site (slot j))))) ≤ k (site (slot i)) (site (slot j)))
    (external profile : Fin N → ℝ)
    (he : ∀ j, 0 ≤ external j) (hp : ∀ j, 0 ≤ profile j)
    (hmark : ∀ j, ‖e j root‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (slot j))) (position (output root))) ≤ external j * profile j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (slot j))) (position (output y)))) ≤ external j) :
    let internal := ∑ edge ∈ inputs.edgeFinset,
      Sym2.lift ⟨fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position (site x)) (position (site y)),
        fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩ edge
    (∑ U, ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeOriginalFastVectors colour b w + fun j => (0, e j))))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (U.image output)) else 0)) ≤
      ENNReal.ofReal ((∏ j, (external j + if colour j then max 1 ‖u j‖ else max 1 ‖v j‖)) *
        Real.exp (2*a*internal) * ∑ j, profile j) *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  simpa only [Finset.empty_union] using
    torusFirstTrees_allChoices_marked_le_of_siteBudgets_withSourceMarks Γ position C family colour
      b w e u v heven hgram block inputs hinput slot hslot site support k hk hb hw hpos
      output root ∅ (fun _ h => (Finset.notMem_empty _ h).elim) a ha hC external profile he hp hmark hleg

/-- Sum all retained-field choices with each source endpoint present
in the actual quotient output weight. The root is supplied by an input. -/
theorem torusFirstTrees_allChoices_sourceInput_le_of_siteBudgets
    {N r m d : ℕ} {A X H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (C : Matrix (Fin m) (Fin m) ℂ) (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (slot : Fin N → A) (hslot : ∀ j, block (slot j) = family.owner j)
    (site : A → X) (support : Fin (r+1) → Finset X) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j, site (slot j))) {j | colour j = true})
    (hw : Set.InjOn (fun j => (family.owner j, site (slot j))) {j | colour j = false})
    (hpos : ∀ j, site (slot j) ∈ support (family.owner j))
    (output : Fin (2*d) → X)
    (marks : Finset X) (hmarks : ∀ x ∈ marks, x ∈ Set.range site)
    (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, colour i = true → colour j = false →
      ENNReal.ofReal (‖C (b i) (w j)‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (position (site (slot i))) (position (site (slot j))))) ≤ k (site (slot i)) (site (slot j)))
    (external : Fin N → ℝ) (he : ∀ j, 0 ≤ external j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ * Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
      (position (site (slot j))) (position (output y)))) ≤ external j) :
    let internal := ∑ edge ∈ inputs.edgeFinset,
      Sym2.lift ⟨fun x y => torusFirstTreesQuotientEdgeCost Γ
        (position (site x)) (position (site y)),
        fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩ edge
    (∑ U, ENNReal.ofReal (
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeOriginalFastVectors colour b w + fun j => (0, e j))))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output)))) ≤
      ENNReal.ofReal ((∏ j, (external j + if colour j then max 1 ‖u j‖ else max 1 ‖v j‖)) *
        Real.exp (2*a*internal)) *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  intro internal
  let choices := (Finset.univ : Finset (Finset (Fin N))).filter
    (fun E => firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
  let z := fun E U => (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))
  let fast j := if colour j then max 1 ‖u j‖ else max 1 ‖v j‖
  let cost (E : Finset (Fin N)) := (∏ j ∈ E, fast j) * ∏ j ∈ Eᶜ, external j
  let factor := Real.exp (2*a*internal)
  let weight := fun (U : Finset (Fin (2*d))) =>
    Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ U.image output))
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  have hf (j : Fin N) : 0 ≤ fast j := by dsimp [fast]; split <;> positivity
  have hcost (E : Finset (Fin N)) : 0 ≤ cost E :=
    mul_nonneg (Finset.prod_nonneg fun j _ => hf j) (Finset.prod_nonneg fun j _ => he j)
  have hfactor : 0 ≤ factor := (Real.exp_pos _).le
  have hfpoint (E : Finset (Fin N)) (hE : E ∈ choices) :
      (∑ U, ENNReal.ofReal (‖z E U‖ * weight U)) ≤
        ENNReal.ofReal (cost E * factor) * trees := by
    let role := firstTreeChoiceRole colour E
    let h := (Finset.mem_filter.mp hE).2
    let black := firstTreeRoleBlackSlot role h
    let white := firstTreeRoleWhiteSlot role h
    let ext := firstTreeRoleExternalSlot role h
    let fam := firstTreeOccurrenceRelabel family (firstTreeBalancedRoleEnum role h)
    have Hblack (i : Fin _) : colour (black i) = true :=
      firstTreeChoiceRole_black_colour colour E _ (firstTreeRoleBlackSlot_role role h i)
    have Hwhite (j : Fin _) : colour (white j) = false :=
      firstTreeChoiceRole_white_colour colour E _ (firstTreeRoleWhiteSlot_role role h j)
    have hbound := torusFirstTrees_sourceInputChoice_le_of_siteBudgets Γ position C fam
      (b ∘ black) (w ∘ white) (e ∘ ext) (u ∘ black) (v ∘ white)
      (firstTreeOccurrenceRelabel_even family _ heven) (fun i j => hgram _ _ (Hblack i) (Hwhite j))
      block inputs hinput (slot ∘ black) (slot ∘ white)
      (fun i => hslot (black i)) (fun j => hslot (white j)) site (slot ∘ ext)
      support k hk
      (fun i j hij => firstTreeRoleBlackSlot_injective role h (hb (Hblack i) (Hblack j) hij))
      (fun i j hij => firstTreeRoleWhiteSlot_injective role h (hw (Hwhite i) (Hwhite j) hij))
      (fun i => hpos (black i)) (fun j => hpos (white j))
      output marks hmarks a ha (fun i j => hC _ _ (Hblack i) (Hwhite j))
      (external ∘ ext) (fun i => hleg (ext i))
    have hbudget := torusFirstTrees_balancedChoice_cost colour E h
      (fun j => max 1 ‖u j‖) (fun j => max 1 ‖v j‖) external
    change (((∏ i, max 1 ‖u (black i)‖) * ∏ j, max 1 ‖v (white j)‖) *
      ∏ i, external (ext i)) = cost E at hbudget
    have hpoly := firstTreeBalancedChoice_cumulant C family (firstTreeChoiceRole colour E) h b w e
    dsimp only [z, weight]
    simp_rw [hpoly]
    apply hbound.trans
    simp only [Function.comp_apply, hbudget, factor, internal, trees, le_refl]
  have hz (U : Finset (Fin (2*d))) :
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
          (family.insertion (firstTreeOriginalFastVectors colour b w + fun j => (0, e j)))) =
        ∑ E ∈ choices, z E U := by
    simpa only [choices, z, eq_comm] using
      firstTreeActualCoefficient_balanced_choices C family colour b w e U
  calc
    _ ≤ ∑ U : Finset (Fin (2*d)), ∑ E ∈ choices,
        ENNReal.ofReal (‖z E U‖ * weight U) := by
      apply Finset.sum_le_sum
      intro U _
      rw [hz, ← ENNReal.ofReal_sum_of_nonneg (fun E _ => by dsimp [weight]; positivity),
        ← Finset.sum_mul]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le)
    _ = ∑ E ∈ choices, ∑ U : Finset (Fin (2*d)),
        ENNReal.ofReal (‖z E U‖ * weight U) := Finset.sum_comm
    _ ≤ ∑ E ∈ choices, ENNReal.ofReal (cost E * factor) * trees :=
      Finset.sum_le_sum (fun E h => hfpoint E h)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun E _ => mul_nonneg (hcost E) hfactor), ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      change (∑ E ∈ choices, cost E) * factor ≤ (∏ j, (external j + fast j)) * factor
      apply mul_le_mul_of_nonneg_right _ hfactor
      simpa only [cost, fast, add_comm] using firstTreeRestrictedChoiceSum_le
        fast external hf he choices

end TiltedIsing.Impl.RG
