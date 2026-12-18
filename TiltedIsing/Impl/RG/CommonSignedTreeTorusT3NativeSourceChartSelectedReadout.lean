-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAbsoluteVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartChoiceSum
import Mathlib.Tactic

/-! # Signed selected readout on the absolute colour fiber -/

public section

open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The membership of an absolute coordinate tuple in its chosen colour
fiber is equivalent to the complete input masks. -/
private theorem coordinateColor_iff {r : ℕ} {f : Fin r → ℕ} {X : Type*}
    (color : (i : Fin r) → Fin (f i) → Bool)
    (y : (i : Fin r) → Fin (f i) → JetLeg × X) :
    (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color ↔
      ∀ i, jetKernelOneStepWordColorMask (color i) (fun j => (y i j).1) := by
  constructor
  · intro h i
    exact (jetKernelOneStepWordColorMask_iff _ _).2 (congrFun h i)
  · intro h
    exact funext fun i => (jetKernelOneStepWordColorMask_iff _ _).1 (h i)

/-- Recover the nonconstant absolute selection as a signed contraction
with the physical coefficients. The input kernel restores the word
factorial and the choice polynomial divides by it once. -/
theorem finiteVolumeBBF_absoluteSelection_eq_contraction
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d n j : ℕ}
    (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : JetLeg × Q[Γ] → Fin n)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace j) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (f : Fin (r + 1) → Fin (2 * d)) {e : Fin (r + 1) → ℕ}
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (color : JetKernelOneStepColorFiber (fun i => (f i).val) e S) :
    let a := jetKernelOneStepDatumOfFiber (by omega) (fun i => (f i).val) e S color
    let K (i : Fin (r + 1)) (β : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :=
      let y j := (β (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))
      if jetKernelOneStepWordColorMask (color.val i) (fun j => (y j).1) then
        ((a.family.words i).length.factorial : ℂ) *
          c i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
      else 0
    (∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color.val},
      finiteVolumeBBFAbsoluteSelectionPolynomial Γ c C b w (fun x => t • ψ x) f S color.val y.val) =
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ (a.external / 2)) •
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
          jetKernelOneStepContraction a.family (fun l z => C (b l) (w z))
            (fun i β y => ((a.family.words i).length.factorial : ℂ)⁻¹ * K i β y) α x •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => ψ (α j, x j))) := by
  intro a K
  rw [a.physicalAbsolutePolynomial_eq_choiceSum ζ t ht C b w ψ K]
  let Y := (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]
  let good (y : Y) := (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color.val
  let L (y : Y) := finiteVolumeBBFAbsoluteSelectionPolynomial Γ c C b w
    (fun x => t • ψ x) f S color.val y
  have hsub := Finset.sum_subtype (Finset.univ.filter good) (p := good) (F := inferInstance)
    (fun _ => by simp) L
  change (∑ y : Subtype good, L y.val) = _
  rw [← hsub, Finset.smul_sum]
  have hfactor (y : Y) (i : Fin (r + 1)) :
      ((a.family.words i).length.factorial : ℂ)⁻¹ *
        K i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2) =
        if jetKernelOneStepWordColorMask (color.val i) (fun j => (y i j).1)
        then c i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩ else 0 := by
    have hne : ((a.family.words i).length.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [K]
    simp only [Fin.cast, Fin.eta, Prod.mk.eta, mul_ite, mul_zero, inv_mul_cancel_left₀ hne]
    rfl
  let coeff (y : Y) (i : Fin (r + 1)) :=
    ((a.family.words i).length.factorial : ℂ)⁻¹ *
      K i (fun j => (y i (Fin.cast (a.length i) j)).1)
        (fun j => (y i (Fin.cast (a.length i) j)).2)
  symm
  refine (Finset.sum_subset (Finset.filter_subset good Finset.univ) (f := _) ?_).symm.trans ?_
  · intro y _ hy
    have hbad : ¬ good y := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hmissing : ∃ i, ¬ jetKernelOneStepWordColorMask (color.val i) (fun j => (y i j).1) := by
      by_contra! h
      exact hbad ((coordinateColor_iff color.val y).2 h)
    obtain ⟨i, hi⟩ := hmissing
    have hz : (∏ i, coeff y i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      dsimp only [coeff]
      rw [hfactor y i, ite_eq_right hi])
    change ((r + 1).factorial : ℂ)⁻¹ • ((∏ i, coeff y i) • _) = 0
    rw [hz, zero_smul, smul_zero]
  · apply Finset.sum_congr rfl
    intro y hy
    have hall := (coordinateColor_iff color.val y).1 (Finset.mem_filter.mp hy).2
    have hc : (∏ i, coeff y i) =
        ∏ i, c i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩ :=
      Finset.prod_congr rfl fun i _ => (hfactor y i).trans (ite_eq_left (hall i))
    change ((r + 1).factorial : ℂ)⁻¹ • ((∏ i, coeff y i) • _) = L y
    rw [hc, smul_smul]
    dsimp only [L, finiteVolumeBBFAbsoluteSelectionPolynomial]
    rw [dite_eq_left color.property.1]
    rfl

/-- The signed absolute selection is the polynomial of its half-scale
chart, with the physical pairing and incoming word coefficients expressed
in unit BBF coordinates. -/
theorem finiteVolumeBBF_absoluteSelection_eq_sourcedChartPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d n j m cap : ℕ}
    (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : JetLeg × Q[Γ] → Fin n)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace j) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (f : Fin (r + 1) → Fin (2 * d)) {e : Fin (r + 1) → ℕ}
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (color : JetKernelOneStepColorFiber (fun i => (f i).val) e S)
    (pos : Fin m → Q[Γ]) (κ ρ s cg : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg) :
    let a := jetKernelOneStepDatumOfFiber (by omega) (fun i => (f i).val) e S color
    a.external - 2 < cap →
    let K (i : Fin (r + 1)) (β : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :=
      let y j := (β (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))
      if jetKernelOneStepWordColorMask (color.val i) (fun j => (y j).1) then
        ((a.family.words i).length.factorial : ℂ) *
          c i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
      else 0
    let p := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let M := fun i => ((ρ ^ ((a.family.words i).length) *
      (Real.sqrt s) ^ ((a.family.words i).length) : ℝ) : ℂ)
    let out := sourcedBBFRescaledDatumChart Γ pos κ ρ s cg hρ hs ζ a.nonconstant a.family
      (fun l z => ((cg * s : ℝ) : ℂ)⁻¹ * ((p l.1)⁻¹ * (p z.1)⁻¹ * C (b l) (w z)))
      (fun i β y => M i * (∏ k, p (β k)) * K i β y)
    (∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color.val},
      finiteVolumeBBFAbsoluteSelectionPolynomial Γ c C b w (fun x => t • ψ x) f S color.val y.val) =
      sourcedJetChartPolynomial Γ pos κ ρ (s / 2) cap (fun l z => ψ (l, z)) out := by
  intro a hcap K p M out
  have hchart := a.sourcedDatumChart_eq_choiceSum hcap Γ pos κ ρ s cg hρ hs hcg ζ t ht C b w ψ K
  dsimp only at hchart
  change _ = sourcedJetChartPolynomial Γ pos κ ρ (s / 2) cap (fun l z => ψ (l, z))
    (sourcedBBFRescaledDatumChart Γ pos κ ρ s cg hρ hs ζ a.nonconstant a.family _ _)
  rw [hchart, ← a.physicalAbsolutePolynomial_eq_choiceSum ζ t ht C b w ψ K]
  exact finiteVolumeBBF_absoluteSelection_eq_contraction Γ c C b w ψ ζ t ht f S color

/-- The signed absolute selection vanishes when the retained degree exceeds
the dimension of the finite exterior generators. -/
theorem finiteVolumeBBF_absoluteSelection_eq_zero_of_degree_gt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d n j : ℕ}
    (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : JetLeg × Q[Γ] → Fin n)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace j)
    (f : Fin (r + 1) → Fin (2 * d)) {e : Fin (r + 1) → ℕ}
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (color : JetKernelOneStepColorFiber (fun i => (f i).val) e S)
    (h : 2 * j < ∑ i, e i) :
    (∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i k => decide ((y i k).1.1.val % 2 = 0)) = color.val},
      finiteVolumeBBFAbsoluteSelectionPolynomial Γ c C b w ψ f S color.val y.val) = 0 := by
  have he := finiteVolumeBBF_absoluteSelection_eq_contraction Γ c C b w ψ 1 1 (by simp) f S color
  dsimp only at he
  simp only [one_smul] at he
  rw [he]
  let a := jetKernelOneStepDatumOfFiber (by omega) (fun i => (f i).val) e S color
  have ha : 2 * j < a.external := by
    unfold JetKernelOneStepColorDatum.external
    rw [jetKernelOneStepInputRole_external_count]
    exact h
  simp only [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro x _
  have hz : ExteriorAlgebra.ιMulti ℂ a.external (fun k => ψ (α k, x k)) = 0 := by
    apply (monomialBasis j).repr.injective
    ext U
    rw [map_zero, Finsupp.zero_apply]
    have hU : U.card ≤ 2 * j := by simpa using (Finset.card_le_univ (s := U))
    exact monomialBasis_repr_eq_zero_of_mem_exteriorPower _
      (ExteriorAlgebra.ιMulti_range ℂ a.external ⟨_, rfl⟩) U (by omega)
  rw [hz, smul_zero, smul_zero]

end TiltedIsing.Impl.RG
