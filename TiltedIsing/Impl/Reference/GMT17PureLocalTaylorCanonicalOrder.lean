-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalRoot
import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
import TiltedIsing.Impl.RG.JetKernelTrimScalar

/-! # Coupling order of canonical reference trees

For fixed absorbed shell ratios, each project tree contributes the
power of the prescribed quartic coupling given by its leaves. The
count includes the carry and keeps all ordered branching choices.
This is the coupling-order index for manuscript Lemma 5.23 [`lem:reference-localization-comparison`].
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Number of prescribed local leaves in a reduced reference tree.
The initial irrelevant input is zero and has weight zero. A quadratic
prescribed leaf is also zero on the histories used here. -/
@[expose] def canonicalReferenceTreeOrder
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) :
    (j : ℕ) → JetKernelTreePositiveIndex G Unit j → ℕ
  | 0, _ => 0
  | j+1, .inl i => canonicalReferenceTreeOrder G j i
  | j+1, .inr (.inl (_,i)) => canonicalReferenceTreeOrder G j i
  | j+1, .inr (.inr ⟨_, _, children⟩) =>
    ∑ l, (children l).elim (fun _ => 1) (canonicalReferenceTreeOrder G j)

private theorem normalize_smul_tree {p : Fin 2 → ℝ × ℝ} (X : JetKernel p) (c z : ℂ) :
    (X.smul c).normalize z = (X.normalize z).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.smul, JetKernel.normalize]
  ring

private theorem canonicalSelf_smul_tree {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (i : JetKernelOneStepCanonicalSelfIndex)
    (X : JetKernel p) (c : ℂ) :
    JetKernel.oneStepCanonicalSelf g i (X.smul c) =
      (JetKernel.oneStepCanonicalSelf g i X).smul c := by
  simpa only [JetKernel.oneStepCanonicalSelf, Fin.prod_univ_one] using
    JetKernel.oneStepColorContraction_smul_inputs g i.datum (fun _ => X) (fun _ => c)

private theorem localLeaf_smul_tree {p : Fin 2 → ℝ × ℝ}
    (s : ℝ) (t : ℂ) (i : JetKernelTreeLocalIndex) :
    jetKernelTreeLocalLeaf p s ⟨0,0,t⟩ i = (jetKernelTreeLocalLeaf p s ⟨0,0,1⟩ i).smul t := by
  rcases i with w | (wa | i)
  · change jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * 0) =
      (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * 0)).smul t
    simp only [mul_zero, jetLocalQuadratic, ← jetOnsite_smul_coefficient]
  · change jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2) (Complex.I * 0) =
      (jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2) (Complex.I * 0)).smul t
    simp only [mul_zero, jetLocalQuadratic, ← jetOnsite_smul_coefficient]
  · simpa only [jetKernelTreeLocalLeaf, Sum.elim_inr, jetLocalQuartic, mul_one] using
      jetOnsite_smul_coefficient p 4 (by decide) (by decide) jetQuarticWord
        jetQuarticWord_balanced (jetQuarticWord_momentum p) 1 t

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalBranch_smul_tree {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ)
    {I : Type*} (X : I → JetKernel p) (c : I → ℂ) (ζ : ℂ)
    (i : JetKernelTreeBranchingIndex (jetKernelCanonicalIntegration g) j I) :
    jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) j
      (fun l => (X l).smul (c l)) ζ i =
      (jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) j X ζ i).smul
        (∏ l, c (i.2.2 l)) := by
  unfold jetKernelTreeBranchingTerm
  change (((JetKernel.oneStepColorContraction (g j) (i.1+2) i.2.1
    (fun l => (X (i.2.2 l)).smul (c (i.2.2 l)))).smul _).normalize ζ) = _
  rw [JetKernel.oneStepColorContraction_smul_inputs]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.normalize, JetKernel.smul, jetKernelCanonicalIntegration]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual recursive signed irrelevant term is homogeneous in the
constant prescribed coupling, with the same scalar ratios and shell
cutoffs as its unit-coupling term. -/
theorem canonicalReferenceTreeTerm_eq_pow_smul
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (t : ℝ) (J : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H (u : ℝ) := criticalCanonicalReadoutHistory (fun _ => u) z J
    let K u j := canonicalReferenceIrrelevantFamily g D.shell (H u) (JetKernel.zero D.shell.p) j
    ∀ j i, K t j i = (K 1 j i).smul ((t : ℂ) ^ canonicalReferenceTreeOrder G j i) := by
  intro g G H K j
  let : JetSamplingKernel := jetF54SamplingKernel D
  induction j with
  | zero =>
    intro i
    exact (JetKernel.oneStep_smul_one _).symm
  | succ j ih =>
    intro i
    let ζ := (H t).normalization j
    have hl (u : ℝ) : (H u).localCoefficients j = ⟨0,0,(u : ℂ)⟩ := rfl
    let s := infraredScale D.shell j
    let X u := jetKernelTreeInputFamily s ((H u).localCoefficients j) (K u j)
    let d : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j → ℕ :=
      Sum.elim (fun _ => 1) (canonicalReferenceTreeOrder G j)
    have hX : X t = fun l => (X 1 l).smul ((t : ℂ) ^ d l) := by
      funext l
      cases l with
      | inl u =>
        change jetKernelTreeLocalLeaf D.shell.p s ((H t).localCoefficients j) u =
          (jetKernelTreeLocalLeaf D.shell.p s ((H 1).localCoefficients j) u).smul ((t : ℂ)^1)
        rw [hl, hl, Complex.ofReal_one, pow_one]
        exact localLeaf_smul_tree s t u
      | inr u => exact ih u
    rcases i with i | (⟨a,i⟩ | i)
    · change (K t j i).normalize ζ = ((K 1 j i).normalize ζ).smul _
      rw [ih, normalize_smul_tree]
      rfl
    · change ((JetKernel.oneStepCanonicalSelf (g j) a (K t j i)).normalize ζ).trim D.shell (j+1) =
        (((JetKernel.oneStepCanonicalSelf (g j) a (K 1 j i)).normalize ζ).trim D.shell (j+1)).smul _
      rw [ih, canonicalSelf_smul_tree, normalize_smul_tree, JetKernel.trim_smul]
      rfl
    · change (jetKernelTreeBranchingTerm G j (X t) ζ i).trim D.shell (j+1) =
        ((jetKernelTreeBranchingTerm G j (X 1) ζ i).trim D.shell (j+1)).smul _
      rw [hX, canonicalBranch_smul_tree, JetKernel.trim_smul, Finset.prod_pow_eq_pow_sum]
      rfl

/-- The leaf count at the untrimmed terminal jet: one input for the
carry and for a self-contraction, all ordered inputs for a branch. -/
@[expose] def canonicalReferenceRootOrder
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (j : ℕ) :
    let I := JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j
    I ⊕ JetKernelTreeContractedRootIndex G j I → ℕ :=
  let d : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j → ℕ :=
    Sum.elim (fun _ => 1) (canonicalReferenceTreeOrder G j)
  Sum.elim d (Sum.elim (fun i => d i.2) (fun i => ∑ l, d (i.2.2 l)))

set_option backward.isDefEq.respectTransparency false in
/-- The signed terminal family of the actual canonical readout has the
same homogeneous coupling powers as the recursively trimmed child
families, including the untrimmed one-vertex terms. -/
theorem canonicalReferenceRootTerm_eq_pow_smul
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H u := criticalCanonicalReadoutHistory (fun _ => u) z j
    let K u := canonicalReferenceIrrelevantFamily g D.shell (H u) (JetKernel.zero D.shell.p) j
    let V u := jetKernelTreeInputFamily (infraredScale D.shell j) ((H u).localCoefficients j) (K u)
    let T u := Sum.elim (V u) (jetKernelTreeContractedRootTerm G j (V u) 1)
    ∀ i, T t i = (T 1 i).smul ((t : ℂ)^canonicalReferenceRootOrder G j i) := by
  intro g G H K V T i
  let d : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j → ℕ :=
    Sum.elim (fun _ => 1) (canonicalReferenceTreeOrder G j)
  have hV : ∀ l, V t l = (V 1 l).smul ((t : ℂ)^d l) := by
    rintro (l | l)
    · change jetKernelTreeLocalLeaf D.shell.p (infraredScale D.shell j) ⟨0,0,(t : ℂ)⟩ l =
        (jetKernelTreeLocalLeaf D.shell.p (infraredScale D.shell j) ⟨0,0,(1 : ℝ)⟩ l).smul ((t : ℂ)^1)
      rw [pow_one, Complex.ofReal_one]
      exact localLeaf_smul_tree _ t l
    · exact canonicalReferenceTreeTerm_eq_pow_smul D z t j j l
  rcases i with i | (⟨a,i⟩ | i)
  · exact hV i
  · change (JetKernel.oneStepCanonicalSelf (g j) a (V t i)).normalize 1 =
      ((JetKernel.oneStepCanonicalSelf (g j) a (V 1 i)).normalize 1).smul ((t : ℂ)^d i)
    rw [hV, canonicalSelf_smul_tree, normalize_smul_tree]
  · change jetKernelTreeBranchingTerm G j (V t) 1 i =
      (jetKernelTreeBranchingTerm G j (V 1) 1 i).smul ((t : ℂ)^(∑ l, d (i.2.2 l)))
    rw [funext hV, canonicalBranch_smul_tree, Finset.prod_pow_eq_pow_sum]

end TiltedIsing.Impl.Reference
