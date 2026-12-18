-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedSelection
import Mathlib.Tactic

/-! # Signed cumulant on the complete word and its lattice lifts -/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The bulk summand on a complete word in Wick occurrence order. -/
@[expose] noncomputable def finiteVolumeBBFLiftedWordBulk
    {L U : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) → (Fin (a.words i).length → U) → ℂ)
    (G : L × U → L × U → ℂ) (v : Fin (q + q + n) → L × U) : ℂ :=
  jetKernelOneStepInputProduct a K v *
    renormalizedVertexCumulant a
      (jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i)))

/-- The residual determinant difference on a pinned lift, with the
sign, external coefficient, full endpoint product and tree lines
from that same lift. -/
@[expose] noncomputable def finiteVolumeBBFWordDefectOfMatrices
    {L U : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → U) → ℂ)
    (v : Fin (q + q + n) → L × U) (Cq C : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  let F := jetKernelOneStepInputProduct a K v
  let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (M : Matrix (Fin q) (Fin q) ℂ) :=
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
  ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
    ((a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
      (monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n)) * F) *
      (contractionCovarianceProduct C h.2.val * (I h Cq - I h C))

/-- Evaluate the signed channel difference with the lattice covariance
and the quotient covariance at the projection of the same word. -/
@[expose] noncomputable def finiteVolumeBBFLiftedWordDefect
    {L U Q : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → U) → ℂ)
    (G : L × U → L × U → ℂ) (J : L × Q → L × Q → ℂ) (π : L × U → L × Q)
    (v : Fin (q + q + n) → L × U) : ℂ :=
  let u := fun i => v (Fin.castAdd n i)
  finiteVolumeBBFWordDefectOfMatrices a K v
    (jetKernelOneStepCovariance J (fun i => π (u i))) (jetKernelOneStepCovariance G u)

/-- Assemble the exact word identity once each compatible BBF
history has been transported. The finite history sum is independent
of the construction of the complete-word lift fibers. -/
theorem finiteVolumeBBF_assemble_word_defect
    {L U X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → U) → ℂ)
    (word : X → Fin (q + q + n) → L × U) (M : Matrix (Fin q) (Fin q) ℂ)
    (C : X → Matrix (Fin q) (Fin q) ℂ) (Uq : ℂ) :
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let F := fun v => jetKernelOneStepInputProduct a K (word v)
    let I (h : H) (J : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex J t h.2.val).det
    let sg := fun h : H => (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
      (monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
    let bulk (h : H) (v : X) := (sg h * F v) *
      (contractionCovarianceProduct (C v) h.2.val * I h (C v))
    let wind (h : H) (v : X) := (sg h * F v) *
      (contractionCovarianceProduct (C v) h.2.val * (I h M - I h (C v)))
    (∀ h : H, Summable (fun v => ‖bulk h v‖) ∧ Summable (fun v => ‖wind h v‖) ∧
      sg h * (Uq * (contractionCovarianceProduct M h.2.val * I h M)) -
        (∑' v, bulk h v) = ∑' v, wind h v) →
    let B := fun v => F v * renormalizedVertexCumulant a (C v)
    let W := fun v => finiteVolumeBBFWordDefectOfMatrices a K (word v) M (C v)
    Summable (fun v => ‖B v‖) ∧ Summable (fun v => ‖W v‖) ∧
      Uq * renormalizedVertexCumulant a M - (∑' v, B v) = ∑' v, W v := by
  intro H F I sg bulk wind ht B W
  have hc (J : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a J =
        ∑ h : H, sg h * (contractionCovarianceProduct J h.2.val * I h J) := by
    rw [renormalizedVertexCumulant_eq_bbf a heven]
    dsimp only [H]
    rw [Fintype.sum_sigma]
    apply (Finset.sum_coe_sort _ _).symm.trans
    apply Finset.sum_congr rfl
    intro S _
    apply (Finset.sum_coe_sort _ _).symm.trans
    apply Finset.sum_congr rfl
    intro h hh
    unfold renormalizedVertexBBFChannel sg I
    ring
  have hB (v : X) : B v = ∑ h : H, bulk h v := by
    rw [show B v = F v * renormalizedVertexCumulant a (C v) from rfl, hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [bulk]
    ring
  have hU : Uq * renormalizedVertexCumulant a M =
      ∑ h : H, sg h * (Uq * (contractionCovarianceProduct M h.2.val * I h M)) := by
    rw [hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring
  have hsB := summable_sum (s := (Finset.univ : Finset H)) (fun h _ => (ht h).1)
  have hsW := summable_sum (s := (Finset.univ : Finset H)) (fun h _ => (ht h).2.1)
  have hW : W = (fun v => ∑ h : H, wind h v) := rfl
  refine ⟨hsB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => (congrArg norm (hB v)).le.trans
    (norm_sum_le _ _)), ?_, ?_⟩
  · rw [hW]
    exact hsW.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => norm_sum_le _ _)
  · simp_rw [hU, hB, hW]
    rw [Summable.tsum_finsetSum (fun h _ => (ht h).1.of_norm),
      Summable.tsum_finsetSum (fun h _ => (ht h).2.1.of_norm), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun h _ => (ht h).2.2)

set_option backward.isDefEq.respectTransparency false in
/-- At a complete pinned quotient word the actual signed cumulant
minus the sum of its pinned bulk words is the winding sum. The finite
sum over compatible histories keeps the original BBF coefficient and
sign of every history. -/
theorem JetKernelOneStepColorDatum.quotientWord_sub_eq_liftSum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < infraredScale D.shell k)
    (hV : ∀ i, (V i).FiniteAt κ ρ (infraredScale D.shell k))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (z : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Q[Γ] //
      (z ((d.family.words root).get (pivot root))).2 = 0})
    (base : {base : Fin (r + 1) → ℤ × ℤ // base root = 0})
    (hbase : ∀ i, (base.val i : Q[Γ]) = (z.val ((d.family.words i).get (pivot i))).2) :
    let s := infraredScale D.shell k
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (k : ℕ) (α : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k α j γ, ‖phase k α j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let P := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
    let X := {v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
      (v ((a.words root).get (pivot root))).2 = 0} // P ∘ v.val = z.val}
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => z.val (Fin.castAdd d.external i))
    let C := fun v : X =>
      jetKernelOneStepCovariance (fun l m : JetLeg × (ℤ × ℤ) =>
        let Δ := l.2 - m.2
        τ (infraredLabelFlavor l.1.1) Δ *
          jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, Δ) (m.1, 0))
        (fun i => v.val.val (Fin.castAdd d.external i))
    let U := jetKernelOneStepInputProduct a (d.quotientInput Γ τ κ s u) z.val
    let F := fun v : X => jetKernelOneStepInputProduct a (d.liftedInput V τ ρ s) v.val.val
    let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (M : Matrix (Fin d.pairs) (Fin d.pairs) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let sg := fun h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex =>
      (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
        (monomialBasis d.external).coord (renormalizedExternalMonomial d.external)
          (ExteriorAlgebra.ιMulti ℂ d.external (renormalizedExternalVectors d.external))
    let B := fun v : X => F v * renormalizedVertexCumulant a (C v)
    let W := fun v : X => finiteVolumeBBFWordDefectOfMatrices (q := d.pairs) (n := d.external)
      a (d.liftedInput V τ ρ s)
      v.val.val J (C v)
    Summable (fun v => ‖B v‖) ∧ Summable (fun v => ‖W v‖) ∧
      U * renormalizedVertexCumulant a J - (∑' v, B v) = ∑' v, W v := by
  intro s a τ χ phase hphase u P X J C U F I sg B W
  let e := finiteVolumeBBFPinnedEndpointLiftEquiv Γ (N := d.pairs + d.pairs + d.external)
    a root pivot z base hbase
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let bulk (h : H) (v : X) := (sg h * F v) *
    (contractionCovarianceProduct (C v) h.2.val * I h (C v))
  let wind (h : H) (v : X) := (sg h * F v) *
    (contractionCovarianceProduct (C v) h.2.val * (I h J - I h (C v)))
  have ht (h : H) :
      Summable (fun v => ‖bulk h v‖) ∧ Summable (fun v => ‖wind h v‖) ∧
        sg h * (U * (contractionCovarianceProduct J h.2.val * I h J)) -
          (∑' v, bulk h v) = ∑' v, wind h v := by
    have hh := d.quotientTree_sub_eq_liftSum V Γ θ hθ D k κ ρ c₁ cΓ cGram g hm hg
      hcost hκ hρ hs hV h root pivot z base hbase (sg h) hphase
    dsimp only at hh
    have hb : Summable (fun v => ‖bulk h (e.symm v)‖) := hh.1
    have hw : Summable (fun v => ‖wind h (e.symm v)‖) := hh.2.1
    refine ⟨e.symm.summable_iff.mp hb, e.symm.summable_iff.mp hw, ?_⟩
    have he := hh.2.2
    change sg h * (U * (contractionCovarianceProduct J h.2.val * I h J)) -
      (∑' y, ∑' η, bulk h (e.symm (y, η))) = ∑' y, ∑' η, wind h (e.symm (y, η)) at he
    rw [← hb.of_norm.tsum_prod, ← hw.of_norm.tsum_prod,
      e.symm.tsum_eq (bulk h), e.symm.tsum_eq (wind h)] at he
    exact he
  have heven (i : Fin (r + 1)) : Even (a.words i).length := (d.length i).symm ▸ d.even i
  exact finiteVolumeBBF_assemble_word_defect (q := d.pairs) (n := d.external)
    a heven (d.liftedInput V τ ρ s) (fun v : X => v.val.val) J C U ht

/-- Sum signed complete-word defects over the finite contracted
occurrence tuples, retaining the normalized input/output factorial. -/
theorem jetKernelOneStepNormalizedContraction_sub_sum_of_wordDefect
    {X L : Type*} [Fintype X] [Fintype L] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : L × X → L × X → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X)
    (bulk wind : (Fin (q + q) → L × X) → ℂ)
    (hword : ∀ z, jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) - bulk z = wind z) :
    jetKernelOneStepNormalizedContraction a g K α x -
      jetKernelOneStepDatumNormalization a * (∑ z, bulk z) =
        jetKernelOneStepDatumNormalization a * (∑ z, wind z) := by
  rw [jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, tsum_fintype,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun z _ => hword z)

end TiltedIsing.Impl.RG
