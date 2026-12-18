-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DifferentialSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4GroupedChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointLinear

import TiltedIsing.Impl.RG.CommonSignedTreeMarksFreshCovarianceSum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InitialPaths
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Signed reassembly of the three shell-zero birth channels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal BigOperators

private def item4FirstBirthEquiv (D : KernelChart) :
    Item4SeedIx D.loc 0 .endpoint ⊕
      Item4SeedIx D.loc 0 .unary ⊕ Item4SeedIx D.loc 0 .branch ≃ Item4MarkedIx D 0 where
  toFun
    | .inl a => ⟨0, .endpoint, a⟩
    | .inr (.inl a) => ⟨0, .unary, a⟩
    | .inr (.inr a) => ⟨0, .branch, a⟩
  invFun
    | ⟨k, c, a⟩ => by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      cases c
      · exact .inl a
      · exact .inr (.inl a)
      · exact .inr (.inr a)
  left_inv w := by rcases w with a | (a | a) <;> rfl
  right_inv w := by
    rcases w with ⟨k, c, a⟩
    have hk : k = 0 := Fin.eq_zero k
    subst k
    cases c <;> rfl

private theorem item4_hasSum_three {I M N : Type}
    {A : I → ℂ} {B : M → ℂ} {C : N → ℂ} {a b c : ℂ}
    (hA : HasSum A a) (hB : HasSum B b) (hC : HasSum C c) :
    HasSum (Sum.elim A (Sum.elim B C)) (a + (b + c)) :=
  HasSum.sum (f := Sum.elim A (Sum.elim B C)) hA (HasSum.sum (f := Sum.elim B C) hB hC)

/-- At the initial shell, the grouped derivative sums to exactly the three
canonical birth families. The child replacements use the split endpoint
direction, and the covariance channels retain the individual signed marks. -/
theorem Item4Pencil.first_signedBirthCoefficient_of_grouped
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (L : Item4Lift D Qin Qout 0) {R r : ℝ}
    (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin 0) (hx : x ∈ ball 0 r)
    (hzero : (P.history 0).2 = 0) (hs : Qin.s = infraredScale D.shell 0)
    (hκ : 0 < Qin.κ) (hb : 1 ≤ Qin.ρ)
    (hV : P.V.FiniteAt Qin.κ Qin.ρ Qin.s)
    {c₁ cΓ d : ℝ} (hd : 0 < d) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance 0
    let dg := rescalePairing (P.covarianceDirection 0)
      ((v.pencil P.activity P.relativeActivity P.ratio).1.covariance 0)
    ∀ (S : JetKernelTreeShellControl g Qin.κ Qin.s c₁ cΓ),
    JetKernelTreeShellControl dg Qin.κ Qin.s (d * c₁) (d * cΓ) →
    let V₀ : JetKernelFiniteInputSpace D.p Qin := ⟨P.V, hV⟩
    let A := (P.activity : ℂ) • Item4EndpointCoordinates.endpointCLM Qin 0 hκ.le
    ∀ (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt),
      HasSum (groupedShellDifferentialCoefficient Qin S dg (V₀ + A x) (A v) 1 n α z)
        ((fderiv ℂ L.action x v).val.value (n + 2) α z) →
      HasSum (fun i => (L.marked i x v).val.value (n + 2) α z)
        ((fderiv ℂ L.action x v).val.value (n + 2) α z) := by
  intro a u g dg S T V₀ A n α z hDiff
  let H : Hist 0 := fun i => u i.val
  let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let W := v.endpoint.smul (P.activity : ℂ)
  let U := D.rootInput H (D.initialRoots V)
  let K : Bool → JetKernel D.p := (D.initialRoots W).term
  have hVeq : (V₀ + A x).val = V := (P.endpoint_hasFDerivAt hκ.le hV x).2 x
  have hWeq : (A v).val = W := rfl
  have hz : KernelChart.z H = 0 := by
    change (P.history 0).2 + 0 = 0
    rw [hzero, add_zero]
  obtain ⟨F, hF⟩ := D.item4InitialRoots_exists_clm Qin hκ hb hs
  have hInput (i : Bool) : ((D.initialRoots V).term i).FiniteAt Qin.κ Qin.ρ Qin.s := by
    rw [← hVeq, ← hF (V₀ + A x) i]
    exact (F i (V₀ + A x)).property
  have hU : (∑' i, (U.term i).normAt Qin.κ Qin.ρ Qin.s) < ⊤ := by
    dsimp only [U]
    rw [D.rootInput_zero_eq_insert H hz, KernelRoots.insert_mass, JetKernel.zero_normAt, zero_add]
    change (∑' i : Bool, ((D.initialRoots V).term i).normAt Qin.κ Qin.ρ Qin.s) < ⊤
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun i _ => hInput i)
  have hK : (∑' i, (K i).normAt Qin.κ Qin.ρ Qin.s) < ⊤ := by
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    change ((D.initialRoots W).term i).FiniteAt Qin.κ Qin.ρ Qin.s
    rw [← hWeq, ← hF (A v) i]
    exact (F i (A v)).property
  let term (c : Item4BirthChannel) (i : Item4SeedIx D.loc 0 c) :=
    ((P.seed x v 0 c).term i).value (n + 2) α z
  let endpoint (i : EndpointMarkStepIx U.Ix Bool) :=
    (U.endpointMarkedContract g K i).value (n + 2) α z
  let unary (i : FreshSelfMarkIndex U.Ix) :=
    (wickFreshSelfRoot g dg Qin.s 1 U.term i).value (n + 2) α z
  let branch (i : PlainBranchMarkIndex U.Ix) :=
    (wickMarkedRoot g dg Qin.s 1 i.1.2.1.family i.1.2.1.mask
      (fun j => U.term (i.1.2.2 j)) i.2).value (n + 2) α z
  have hEterm : term .endpoint = endpoint := rfl
  have hSterm : term .unary = unary := by dsimp only [unary]; rw [hs]; rfl
  have hBterm : term .branch = branch := by dsimp only [branch]; rw [hs]; rfl
  obtain ⟨_, _, e, he, hE⟩ := hL
  have hm (i : Item4MarkedIx D 0) := (hE x hx).2.2.2 i
  have hOp : Summable (fun i => ‖L.marked i x v‖) := by
    have he₁ : Summable (fun i : Item4MarkedIx D 0 => e (.inr i) * ‖v‖) :=
      (he.comp_injective (i := Sum.inr) Sum.inr_injective).mul_right _
    exact he₁.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (norm_nonneg (L.trimMarked i x))).trans (hm i).2) (norm_nonneg _)))
  let ev := jetKernelTreeFullCoefficientCLM (p := D.p) Qout n α z
  have hMarked : Summable (fun i : Item4MarkedIx D 0 => (L.marked i x v).val.value (n + 2) α z) :=
    (ev.hasSum hOp.of_norm.hasSum).summable
  have hTerm (c : Item4BirthChannel) : Summable (term c) := by
    let f (i : Item4SeedIx D.loc 0 c) : Item4MarkedIx D 0 := ⟨0, c, i⟩
    have hf : Function.Injective f := by
      intro i j hij
      cases c <;>
        first
        | exact Sum.inl_injective ((item4FirstBirthEquiv D).injective hij)
        | exact Sum.inl_injective (Sum.inr_injective ((item4FirstBirthEquiv D).injective hij))
        | exact Sum.inr_injective (Sum.inr_injective ((item4FirstBirthEquiv D).injective hij))
    have hh := hMarked.comp_injective hf
    have hfg : (fun i => (L.marked (f i) x v).val.value (n + 2) α z) = term c := by
      funext i
      exact congrArg (fun B : JetKernel D.p => B.value (n + 2) α z) ((hm (f i)).1 v).1
    exact hfg ▸ hh
  have hUval : JetKernel.tsum U.term = (V₀ + A x).val :=
    ((D.initialRootInput_tsum V H).trans (D.first_input_eq_endpoint H hz V)).trans hVeq.symm
  have hKval : JetKernel.tsum K = (A v).val :=
    (D.initialRoots_tsum W).trans hWeq.symm
  have hEs : Summable endpoint := hEterm ▸ hTerm .endpoint
  have hSs : Summable unary := hSterm ▸ hTerm .unary
  have hBs : Summable branch := hBterm ▸ hTerm .branch
  have hLin := U.hasSum_groupedChildVariationCoefficient_of_finiteMass K Qin S hU hK dg n α z hEs
  let hUL (i : PreparedShellGroup) :=
    groupedShellDifferentialCoefficient Qin S dg (V₀ + A x) (A v) 0 n α z i
  have hEt : (∑' i, term .endpoint i) = (∑' i, endpoint i) :=
    congrArg (fun F : Item4SeedIx D.loc 0 .endpoint → ℂ => ∑' i, F i) hEterm
  have hSt : (∑' i, term .unary i) = (∑' i, unary i) :=
    congrArg (fun F : Item4SeedIx D.loc 0 .unary → ℂ => ∑' i, F i) hSterm
  have hBt : (∑' i, term .branch i) = (∑' i, branch i) :=
    congrArg (fun F : Item4SeedIx D.loc 0 .branch → ℂ => ∑' i, F i) hBterm
  have hLins : HasSum hUL (∑' i, term .endpoint i) := by
    rw [hEt]
    have hve : (⟨JetKernel.tsum U.term, (JetKernel.tsum_normAt_le _ _ _ _).trans_lt hU⟩ :
        JetKernelFiniteInputSpace D.p Qin) = V₀ + A x := Subtype.ext hUval
    have hwe : (⟨JetKernel.tsum K, (JetKernel.tsum_normAt_le _ _ _ _).trans_lt hK⟩ :
        JetKernelFiniteInputSpace D.p Qin) = A v := Subtype.ext hKval
    simpa only [hve, hwe] using hLin
  have hSelf := wickFreshSelf_hasSum_signedCovariance_of_finiteMass Qin S T hd U.term hU 1 n α z hSs
  have hBranch := wickMarkedPlainBranch_hasSum_signedCovariance_of_finiteMass Qin S T hd U.term hU 1 n α z hBs
  let C₁ (a : JetKernelOneStepCanonicalSelfIndex) :=
    signedCovarianceDatumCoefficient a.datum g dg Qin.s cΓ (fun _ => (V₀ + A x).val) (n + 2) α z
  let C₂ (a : (r : ℕ) × JetKernelOneStepColorDatum (r + 2)) :=
    signedCovarianceDatumCoefficient a.2 g dg Qin.s cΓ (fun _ => (V₀ + A x).val) (n + 2) α z
  have hS : HasSum C₁ (∑' i, unary i) := by
    simpa only [C₁, inv_one, one_pow, one_mul, hUval] using hSelf
  have hB : HasSum C₂ (∑' i, branch i) := by
    simpa only [C₂, inv_one, one_pow, one_mul, hUval] using hBranch
  let cov : PreparedShellGroup → ℂ := Sum.elim (fun _ => 0) (Sum.elim C₁ C₂)
  have hcov : HasSum cov ((∑' i, term .unary i) + ∑' i, term .branch i) := by
    rw [hSt, hBt]
    have hZero : HasSum (fun _ : Unit => (0 : ℂ)) 0 := hasSum_zero
    have h := item4_hasSum_three hZero hS hB
    rw [zero_add] at h
    exact h
  have hpoint (i : PreparedShellGroup) :
      hUL i + cov i = groupedShellDifferentialCoefficient Qin S dg (V₀ + A x) (A v) 1 n α z i := by
    rcases i with _ | (a | ⟨r, a⟩)
    · exact add_zero _
    · simp only [hUL, cov, Sum.elim_inr, Sum.elim_inl, groupedShellDifferentialCoefficient_self,
        one_mul, zero_mul, zero_add, C₁]
      exact add_comm _ _
    · simp only [hUL, cov, Sum.elim_inr, groupedShellDifferentialCoefficient_branch,
        one_mul, zero_mul, zero_add, C₂]
      exact add_comm _ _
  have hts := (hLins.add hcov).congr_fun (fun i => (hpoint i).symm)
  have hcoef := hDiff.unique hts
  let A₀ := Sum.elim (term .endpoint) (Sum.elim (term .unary) (term .branch))
  have hA₀ : (∑' i, A₀ i) = ((fderiv ℂ L.action x) v).val.value (n + 2) α z := by
    exact (item4_hasSum_three (hTerm .endpoint).hasSum (hTerm .unary).hasSum
      (hTerm .branch).hasSum).tsum_eq.trans hcoef.symm
  let eb := item4FirstBirthEquiv D
  have heq (i) : A₀ i = (L.marked (eb i) x v).val.value (n + 2) α z := by
    have hi := congrArg (fun B : JetKernel D.p => B.value (n + 2) α z) ((hm (eb i)).1 v).1
    rcases i with i | (i | i) <;> exact hi.symm
  have hval : (∑' i : Item4MarkedIx D 0, (L.marked i x v).val.value (n + 2) α z) =
      ((fderiv ℂ L.action x) v).val.value (n + 2) α z :=
    (eb.tsum_eq _).symm.trans ((tsum_congr (fun i => (heq i).symm)).trans hA₀)
  exact hval ▸ hMarked.hasSum

end TiltedIsing.Impl.RG.Packet3
