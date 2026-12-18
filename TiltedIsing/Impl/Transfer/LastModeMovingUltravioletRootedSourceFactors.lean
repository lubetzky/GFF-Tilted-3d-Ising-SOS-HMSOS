-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
import TiltedIsing.Impl.RG.FirstSourcesMixedMultipliers
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import Mathlib.Tactic

/-! # Literal centred source factors on a regular ultraviolet lift -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Every lift of a free edge uses the same physical amplitude when it
meets the source set. This uses injectivity just on the source edge set.
A translated edge outside that set has zero free increment (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_freeFactor_eq_or_zero
    (T : RGTorusShape) (F : Finset TorusFirstTreesPlanarSourceEdge)
    (A : F → ℂ) (hF : Function.Injective (fun f : F => rgPlanarEdgeOrbit T f.val.val))
    (e : TorusFirstTreesPlanarSourceEdge) :
    torusFirstTreesPlanarSource F A e.val =
      if e ∈ F then torusFirstTreesProjectedSource T F A (rgPlanarEdgeOrbit T e.val) else 0 := by
  unfold torusFirstTreesPlanarSource
  by_cases he : e ∈ F
  · have hq (f : TorusFirstTreesPlanarSourceEdge) (hf : f ∈ F)
        (hq : rgPlanarEdgeOrbit T f.val = rgPlanarEdgeOrbit T e.val) : f = e :=
      congrArg Subtype.val (hF (show (fun g : F => rgPlanarEdgeOrbit T g.val.val) ⟨f, hf⟩ =
        (fun g : F => rgPlanarEdgeOrbit T g.val.val) ⟨e, he⟩ from hq))
    rw [ite_eq_left he, torusFirstTrees_projectedSource_apply_of_injective T F A e hq,
      dite_eq_left he]
    have heq (f : F) : f.val.val = e.val ↔ f = ⟨e, he⟩ :=
      ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩
    simp_rw [heq]
    convert Fintype.sum_ite_eq' (⟨e, he⟩ : F) A using 1
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f = ⟨e, he⟩ <;> simp [hf]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro f _
    have hne : f.val.val ≠ e.val := fun h => he ((Subtype.ext h : f.val = e) ▸ f.property)
    exact ite_eq_right hne

/-- A source-weighted free chart costs the actual free increment on its
orbit, uniformly over the relative lift. For interaction charts take the
positive profile tSource the disc radius, which also controls missing source
occurrences on longer lifts (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_centeredSource_le_of_injectiveSources
    {n : ℕ} (T : RGTorusShape) (F : Finset TorusFirstTreesPlanarSourceEdge)
    (A : F → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ∀ f, ‖A f‖ ≤ ρ)
    (hF : Function.Injective (fun f : F => rgPlanarEdgeOrbit T f.val.val))
    (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex)) :
    let q v := (p v).project T (hi v)
    let tSource (B : F → ℂ) := torusFirstTreesProjectedSource T F B
    let ap (B : F → ℂ) := torusFirstTreesPlanarSource F B
    let torus (B : F → ℂ) v := (q v).elim
      (fun P => rgTorusPatternSourceMultiplier P (tSource B)) (fun e => Complex.exp (tSource B e) - 1)
    let plane (B : F → ℂ) v := (p v).sourceFactor F B
    let cost v := (q v).elim (fun P => Real.exp (ρ * P.val.card))
      (fun e => ‖Complex.exp (tSource A e) - 1‖)
    ‖(∏ v, torus A v) - ∏ v, torus 0 v‖ ≤ ∏ v, cost v ∧
      ‖(∏ v, plane A v) - ∏ v, plane 0 v‖ ≤ ∏ v, cost v := by
  intro q tSource ap torus plane cost
  have ht (e : RGTorusEdgeOrbit T) : ‖tSource A e‖ ≤ ρ :=
    torusFirstTrees_projectedSource_norm_le T F A ρ hρ hA hF e
  have hp (e : TorusFirstTreesPlanarSourceEdge) : ‖ap A e.val‖ ≤ ρ := by
    change ‖torusFirstTreesPlanarSource F A e.val‖ ≤ ρ
    rw [lastMode_movingVacuum_freeFactor_eq_or_zero T F A hF e]
    split
    · exact ht _
    · simpa only [norm_zero] using hρ
  have ht₀ (e : RGTorusEdgeOrbit T) : tSource 0 e = 0 := by
    simp [tSource, torusFirstTreesProjectedSource]
  have hp₀ (e : HexVertex × HexVertex) : ap 0 e = 0 := by
    simp [ap, torusFirstTreesPlanarSource]
  let tExp (v : Fin n) : ℂ := (q v).elim (fun P => ∑ e ∈ P.val, tSource A e) (fun _ => 0)
  let pExp (v : Fin n) : ℂ :=
    (p v).elim (fun P => ∑ e ∈ rgPlanarPatternEdges P, ap A e) (fun _ => 0)
  have hpair (v : Fin n) :
      (‖torus A v‖ ≤ cost v ∧ ‖plane A v‖ ≤ cost v) ∧
      (torus 0 v = plane 0 v) ∧
      ((torus 0 v = 0) ∨
        (torus 0 v = 1 ∧ torus A v = Complex.exp (tExp v) ∧
          plane A v = Complex.exp (pExp v) ∧
          ‖tExp v‖ ≤ ρ * (p v).edges.card ∧ ‖pExp v‖ ≤ ρ * (p v).edges.card ∧
          cost v = Real.exp (ρ * (p v).edges.card))) := by
    generalize he : p v = P
    let h := hi v
    have hP : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex) :=
      he ▸ h
    have hq : q v = P.project T hP := by subst P; rfl
    simp only [torus, plane, cost, tExp, pExp, he, hq]
    cases P with
    | inl P =>
      simp only [TorusFirstTreesPlanarInput.project, Sum.elim_inl]
      have hiP : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset P : Set HexVertex) := hP
      let Q := torusFirstTrees_projectPlanarPattern T P hiP
      have hcard : Q.val.card = (rgPlanarPatternEdges P).card :=
        (congrArg Finset.card (torusFirstStep_projectPlanarPattern_edges T P hiP)).trans
          (Finset.card_image_of_injOn (torusFirstStep_planarEdgeOrbit_injOn T P hiP))
      have htor : ‖∑ e ∈ Q.val, tSource A e‖ ≤ ρ * Q.val.card := by
        refine (norm_sum_le _ _).trans ?_
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum (fun e
          (_ : e ∈ Q.val) => ht e)
      have hpla : ‖∑ e ∈ rgPlanarPatternEdges P, ap A e‖ ≤ ρ * (rgPlanarPatternEdges P).card := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _e ∈ rgPlanarPatternEdges P, ρ := Finset.sum_le_sum fun e he => by
            have h := TorusFirstTreesPlanarInput.edges_spec (.inl P) he
            exact hp ⟨e, h.1, h.2.1⟩
          _ = _ := by simp [nsmul_eq_mul, mul_comm]
      change (‖rgTorusPatternSourceMultiplier Q (tSource A)‖ ≤ Real.exp (ρ * Q.val.card) ∧
        ‖rgPlanarPatternSourceMultiplier P (ap A)‖ ≤ Real.exp (ρ * Q.val.card)) ∧
        (rgTorusPatternSourceMultiplier Q (tSource 0) = rgPlanarPatternSourceMultiplier P (ap 0)) ∧
        (rgTorusPatternSourceMultiplier Q (tSource 0) = 0 ∨
          (rgTorusPatternSourceMultiplier Q (tSource 0) = 1 ∧
            rgTorusPatternSourceMultiplier Q (tSource A) = Complex.exp (∑ e ∈ Q.val, tSource A e) ∧
            rgPlanarPatternSourceMultiplier P (ap A) = Complex.exp (∑ e ∈ rgPlanarPatternEdges P, ap A e) ∧
            ‖∑ e ∈ Q.val, tSource A e‖ ≤ ρ * (rgPlanarPatternEdges P).card ∧
            ‖∑ e ∈ rgPlanarPatternEdges P, ap A e‖ ≤ ρ * (rgPlanarPatternEdges P).card ∧
            Real.exp (ρ * Q.val.card) = Real.exp (ρ * (rgPlanarPatternEdges P).card)))
      have htOne : rgTorusPatternSourceMultiplier Q (tSource 0) = 1 := by
        simp [rgTorusPatternSourceMultiplier, ht₀]
      have hpOne : rgPlanarPatternSourceMultiplier P (ap 0) = 1 := by
        simp [rgPlanarPatternSourceMultiplier, hp₀]
      have htExp : rgTorusPatternSourceMultiplier Q (tSource A) =
          Complex.exp (∑ e ∈ Q.val, tSource A e) := (Complex.exp_sum _ _).symm
      have hpExp : rgPlanarPatternSourceMultiplier P (ap A) =
          Complex.exp (∑ e ∈ rgPlanarPatternEdges P, ap A e) := (Complex.exp_sum _ _).symm
      refine ⟨⟨?_, ?_⟩, htOne.trans hpOne.symm,
        Or.inr ⟨htOne, htExp, hpExp, hcard ▸ htor, hpla, congrArg (fun k : ℕ => Real.exp (ρ * k)) hcard⟩⟩
      · rw [htExp, Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans htor)
      · rw [hpExp, Complex.norm_exp, hcard]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hpla)
    | inr e =>
      simp only [TorusFirstTreesPlanarInput.project, Sum.elim_inr]
      change (‖Complex.exp (tSource A (rgPlanarEdgeOrbit T e.val)) - 1‖ ≤ _ ∧
        ‖Complex.exp (ap A e.val) - 1‖ ≤ _) ∧ _
      have htz : Complex.exp (tSource 0 (rgPlanarEdgeOrbit T e.val)) - 1 = 0 := by simp [ht₀]
      have hpz : TorusFirstTreesPlanarInput.sourceFactor F 0 (.inr e) = 0 := by
        change Complex.exp (ap 0 e.val) - 1 = 0
        simp [hp₀]
      refine ⟨⟨le_rfl, ?_⟩, htz.trans hpz.symm, Or.inl htz⟩
      change ‖Complex.exp (torusFirstTreesPlanarSource F A e.val) - 1‖ ≤ _
      rw [lastMode_movingVacuum_freeFactor_eq_or_zero T F A hF e]
      split
      · exact le_rfl
      · simpa only [Complex.exp_zero, sub_self, norm_zero] using norm_nonneg
          (Complex.exp (tSource A (rgPlanarEdgeOrbit T e.val)) - 1)
  by_cases hfree : ∃ v, torus 0 v = 0
  · obtain ⟨v, hv⟩ := hfree
    have hT : (∏ v, torus 0 v) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hv
    have hP : (∏ v, plane 0 v) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) ((hpair v).2.1.symm.trans hv)
    rw [hT, hP, sub_zero, sub_zero, norm_prod, norm_prod]
    exact ⟨Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => (hpair v).1.1),
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => (hpair v).1.2)⟩
  · have hs (v : Fin n) := (hpair v).2.2.resolve_left (fun h => hfree ⟨v, h⟩)
    have hT : (∏ v, torus 0 v) = 1 := by simp only [(hs _).1, Finset.prod_const_one]
    have hP : (∏ v, plane 0 v) = 1 := by
      simp only [← (hpair _).2.1, (hs _).1, Finset.prod_const_one]
    have hm : (∏ v, cost v) = Real.exp (∑ v, ρ * (p v).edges.card) := by
      simp only [(hs _).2.2.2.2.2, Real.exp_sum]
    rw [hT, hP, hm]
    simp only [(hs _).2.1, (hs _).2.2.1, ← Complex.exp_sum]
    constructor
    · exact (firstSource_norm_exp_sub_one_le ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun v _ => (hs v).2.2.2.1))).trans (sub_le_self _ zero_le_one)
    · exact (firstSource_norm_exp_sub_one_le ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun v _ => (hs v).2.2.2.2.1))).trans (sub_le_self _ zero_le_one)

end TiltedIsing.Impl.Transfer
