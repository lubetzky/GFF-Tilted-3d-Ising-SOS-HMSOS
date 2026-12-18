-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstSigned
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressPrefix
import Mathlib.Tactic

/-! # The addressed action differential at shell zero -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter
open scoped ENNReal Topology

private theorem item4_firstPair_line {D : KernelChart} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q 0) (t : ℂ) :
    let a (y : Item4EndpointCoordinates D.p Q 0) := y.pencil P.activity P.relativeActivity P.ratio
    let g (y : Item4EndpointCoordinates D.p Q 0) :=
      D.item4Pair P.history (P.history + (a y).history) P.covarianceDirection (a y).1.covariance 0
    g (x + t • v) = (g x).perturb (rescalePairing (P.covarianceDirection 0) ((a v).1.covariance 0)) t := by
  intro a g
  change g (x + t • v) = (g x).perturb
    (rescalePairing (P.covarianceDirection 0) ((a v).1.covariance 0)) t
  suffices (g (x + t • v)).value = ((g x).perturb
      (rescalePairing (P.covarianceDirection 0) ((a v).1.covariance 0)) t).value by
    generalize g (x + t • v) = G at this ⊢
    generalize (g x).perturb (rescalePairing (P.covarianceDirection 0) ((a v).1.covariance 0)) t =
      T at this ⊢
    cases G
    cases T
    cases this
    rfl
  funext l m
  have hcoord (i : Fin (0 + 1)) : (t • v).2.1 i = t * v.2.1 i := rfl
  simp only [g, KernelChart.item4Pair, JetKernelOneStepPairingData.perturb, rescalePairing, a,
    Item4EndpointCoordinates.pencil, PrimitivePencilCoordinates.covariance,
    dite_eq_left (Nat.zero_lt_succ 0), Prod.fst_add, Prod.snd_add, Pi.add_apply, hcoord, div_eq_mul_inv]
  ring

private theorem item4_firstUnaryDatum {p : Fin 2 → ℝ × ℝ}
    (a : JetKernelOneStepCanonicalSelfIndex) (g d : JetKernelOneStepPairingData p)
    (t : ℂ) (K : JetKernel p) :
    jetPropagatorMarkNormalizedDatum a.datum g d (fun _ => K) 1 t =
      JetKernel.oneStepColorContraction (g.perturb d t) 1 a.datum (fun _ => K) := by
  unfold jetPropagatorMarkNormalizedDatum
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, JetKernel.oneStep_smul_one]
  apply JetKernel.ext_value
  funext m a y
  simp [JetKernel.normalize]

/-- The shell-zero derivative is the signed sum of the canonical endpoint
replacements, tree-line terms and determinant cofactors. The input and
output chart inequalities are the ones used by the common normal reserve. -/
theorem Item4Pencil.first_hasSum_markedAction_of_normalReserve
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters}
    (P : Item4Pencil D) {R r : ℝ} (hr : r ≤ R)
    (hL : P.NormalReserve (P.canonicalLift (Qin := Qin) (Qout := Qout) (J := 0)) R r)
    (hzero : (P.history 0).2 = 0) (hs : Qin.s = infraredScale D.shell 0)
    (hκ : 0 < Qin.κ) (hb : 1 ≤ Qin.ρ) (hV : P.V.FiniteAt Qin.κ Qin.ρ Qin.s)
    (ht : Qout.s = infraredScale D.shell 1)
    (hkout : Qout.κ ≤ Real.sqrt 2 * Qin.κ) (hbout : Qout.ρ ≤ Qin.ρ)
    {c₁ cΓ η c₁' cΓ' d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (S₀ : JetKernelTreeShellControl (P.basePair 0) Qin.κ Qin.s c₁ cΓ)
    (T₀ : JetKernelTreeShellControl (P.covarianceDirection 0) Qin.κ Qin.s (η * c₁) (η * cΓ))
    (x v : Item4EndpointCoordinates D.p Qin 0) (hx : x ∈ ball 0 r) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let g := D.item4Pair P.history (P.history + a.history) P.covarianceDirection a.1.covariance 0
    let dg := rescalePairing (P.covarianceDirection 0)
      ((v.pencil P.activity P.relativeActivity P.ratio).1.covariance 0)
    JetKernelTreeShellControl g Qin.κ Qin.s c₁' cΓ' →
    JetKernelTreeShellControl dg Qin.κ Qin.s (d * c₁') (d * cΓ') →
    let L := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := 0)
    HasSum (fun i => L.marked i x v) (fderiv ℂ L.action x v) := by
  intro a g dg S T L
  let E := Item4EndpointCoordinates D.p Qin 0
  let ψ (t : ℂ) : E := x + t • v
  let a' (y : E) := y.pencil P.activity P.relativeActivity P.ratio
  let H (y : E) : Hist 0 := fun i => (P.history + (a' y).history) i.val
  let G (y : E) := D.item4Pair P.history (P.history + (a' y).history) P.covarianceDirection
    (a' y).1.covariance 0
  let A : E →L[ℂ] JetKernelFiniteInputSpace D.p Qin :=
    (P.activity : ℂ) • Item4EndpointCoordinates.endpointCLM Qin 0 hκ.le
  let V₀ : JetKernelFiniteInputSpace D.p Qin := ⟨P.V, hV⟩
  let V (y : E) := V₀ + A y
  let U (y : E) := D.rootInput (H y) (D.initialRoots (V y).val)
  let K (i : Unit ⊕ Bool) (t : ℂ) := (U (ψ t)).term i
  let F (i : Item4RootIx 0) (t : ℂ) := L.value i (ψ t)
  have hz (y : E) : KernelChart.z (H y) = 0 := by
    change (P.history 0).2 + 0 = 0
    rw [hzero, add_zero]
  have hψ₀ : ψ 0 = x := by simp [ψ]
  have hψ : HasDerivAt ψ v 0 := by
    simpa only [ψ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hPair (t : ℂ) : G (ψ t) = g.perturb dg t := item4_firstPair_line P x v t
  obtain ⟨Fpre, _, hFpre⟩ := P.firstAddresses_hasDifferentiablePaths Qin 0 hκ hb hs hV hzero hη S₀ T₀
  have hs' : (coefficientRgPretrimParameters
      { Qin with ρ := Qin.ρ * 1, rho_pos := mul_pos Qin.rho_pos zero_lt_one }).s = Qout.s := by
    simp only [coefficientRgPretrimParameters, jetKernelHalfNormParameters, ht, hs, infraredScale_succ]
  have hVal (i : Item4RootIx 0) (y : E) : (L.value i y).val = ((U y).contract (G y)).term i := by
    have hRoot : (P.roots y).term i = ((U y).contract (G y)).term i := by
      change (((U y).contract (G y)).term _) = _
      rfl
    refine (P.canonicalLift_value_val_of_finite i y ?_).trans hRoot
    have hm := item4_normAt_le_of_weights ((P.roots y).term i) hkout Qout.rho_pos.le
      (show Qout.ρ ≤ Qin.ρ * 1 from by rw [mul_one]; exact hbout) Qout.scale_pos
    have hfin := (Fpre i y).property
    change ((Fpre i y).val.normAt (Real.sqrt 2 * Qin.κ) (Qin.ρ * 1) _) < ⊤ at hfin
    rw [hs', hFpre] at hfin
    exact hm.trans_lt hfin
  let ρ := min ((r - ‖x‖) / (1 + ‖v‖)) d⁻¹
  have hρ : 0 < ρ := lt_min (div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx)) (by positivity))
    (inv_pos.mpr hd)
  have hψball : Set.MapsTo ψ (ball 0 ρ) (ball 0 r) := by
    intro t ht'
    have ht₁ := (mem_ball_zero_iff.mp ht').trans_le (min_le_left _ _)
    have ht₂ := (lt_div_iff₀ (by positivity : 0 < 1 + ‖v‖)).mp ht₁
    apply mem_ball_zero_iff.mpr
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    nlinarith only [ht₂, norm_nonneg t]
  have hdAction := (hL.hasFDerivAt_ordinary hr hx).1
  have hA : HasFDerivAt L.action (fderiv ℂ L.action x) (ψ 0) := by
    rw [hψ₀, hdAction.fderiv]
    exact hdAction
  have hdf := (hA.comp_hasDerivAt 0 hψ).hasFDerivAt
  have hdV : HasDerivAt (fun t => V (ψ t)) (A v) 0 := by
    exact (A.hasFDerivAt.comp_hasDerivAt 0 hψ).const_add _
  obtain ⟨C, hC⟩ := D.item4InitialRoots_exists_clm Qin hκ hb hs
  have hMassU (t : ℂ) : (∑' i, (K i t).normAt Qin.κ Qin.ρ Qin.s) < ⊤ := by
    change (∑' i, ((U (ψ t)).term i).normAt Qin.κ Qin.ρ Qin.s) < ⊤
    dsimp only [U]
    rw [D.rootInput_zero_eq_insert _ (hz _), KernelRoots.insert_mass, JetKernel.zero_normAt, zero_add]
    change (∑' i : Bool, ((D.initialRoots (V (ψ t)).val).term i).normAt Qin.κ Qin.ρ Qin.s) < ⊤
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    rw [← hC]
    exact (C i (V (ψ t))).property
  have hSumU (t : ℂ) : (V (ψ t)).val = JetKernel.tsum (fun i => K i t) :=
    ((D.initialRootInput_tsum (V (ψ t)).val (H (ψ t))).trans
      (D.first_input_eq_endpoint _ (hz _) _)).symm
  have hLcopy := hL
  obtain ⟨hDiff, _, e, he, hE⟩ := hLcopy
  have hEnv : Summable (fun i : Item4RootIx 0 => e (.inl i)) :=
    he.comp_injective (i := Sum.inl) Sum.inl_injective
  have hBound (s : Finset (Item4RootIx 0)) (t : ℂ) (ht' : t ∈ ball 0 ρ) :
      ∑ i ∈ s, ‖F i t‖ ≤ ∑' i : Item4RootIx 0, e (.inl i) := by
    have hle (i : Item4RootIx 0) (y : E) (hy : y ∈ ball 0 r) :
        ‖L.value i y‖ ≤ e (.inl i) := by
      have h := (hE y hy).2.2.1 i
      linarith only [h, norm_nonneg (L.trim i y), norm_nonneg (fderiv ℂ (L.value i) y),
        norm_nonneg (fderiv ℂ (L.trim i) y)]
    exact (Finset.sum_le_sum (fun i _ => hle i _ (hψball ht'))).trans
      (hEnv.sum_le_tsum s (fun i _ => (norm_nonneg _).trans (hle i x hx)))
  have hGrouped (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt) :
      HasSum (groupedShellDifferentialCoefficient Qin S dg (V x) (A v) 1 n α z)
        ((fderiv ℂ L.action x v).val.value (n + 2) α z) := by
    have hψDiff : Differentiable ℂ ψ :=
      (differentiable_id.smul_const v).const_add x
    have hF (i : Item4RootIx 0) : DifferentiableOn ℂ (F i) (ball 0 ρ) :=
      (hDiff i).1.comp hψDiff.differentiableOn
        (fun t h => ball_subset_ball hr (hψball h))
    have hN (B : JetKernel D.p) : B.normalize 1 = B := by
      apply JetKernel.ext_value
      funext m a y
      simp [JetKernel.normalize]
    have h1 (t : ℂ) (ht' : t ∈ ball 0 ρ) : ‖t‖ ≤ d⁻¹ :=
      (mem_ball_zero_iff.mp ht').le.trans (min_le_right _ _)
    have hGrouped := hasSum_groupedShellDifferentialCoefficient_of_ball_mass Qin Qout S T hd
      id (ContinuousLinearMap.id ℂ ℂ) (hasFDerivAt_id 0) rfl K
      (fun t => V (ψ t)) _ hdV.hasFDerivAt F _ hdf
      (fun i t => hVal _ _)
      (fun i j t => by
        change (L.value (.inr (.inl (i, j))) (ψ t)).val = _
        rw [hVal, hPair, item4_firstUnaryDatum]
        rfl)
      (fun r a i t => by
        change (L.value (.inr (.inr ⟨r, a, i⟩)) (ψ t)).val = _
        rw [hVal, hPair, jetPropagatorMarkNormalizedDatum, hN]
        rfl)
      ρ _ hρ hF (fun t ht' => ⟨h1 t ht', hMassU t, hSumU t⟩) hBound 1 n α z
    simpa only [ContinuousLinearMap.coe_id', id_eq, hψ₀, ContinuousLinearMap.toSpanSingleton_apply_one] using hGrouped
  have hcoef (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt) :=
    (P.first_signedBirthCoefficient_of_grouped L hL x v hx hzero hs hκ hb hV hd S T n α z
      (hGrouped n α z)).tsum_eq
  apply hL.hasSum_markedAction_of_signed hx v
  apply JetKernel.ext_value
  funext m α z
  cases m with
  | zero =>
    rw [JetKernel.support _ 0 α (by norm_num), JetKernel.support _ 0 α (by norm_num)]
  | succ m =>
    cases m with
    | zero =>
      rw [JetKernel.support _ 1 α (by norm_num), JetKernel.support _ 1 α (by norm_num)]
    | succ m =>
      rw [jetKernelTree_tsum_value]
      refine (hcoef m α z).symm.trans (tsum_congr fun i => ?_)
      exact congrArg (fun K : JetKernel D.p => K.value (m + 2) α z) (((hE x hx).2.2.2 i).1 v).1

end TiltedIsing.Impl.RG.Packet3
