-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PreparedDifferential

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PrefixCoordinates
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Reassembling the inherited signed derivative in a positive shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter
open scoped ENNReal Topology

private theorem item4_pairedRootOut_congr_prefix (D : KernelChart) (V : JetKernel D.p)
    (u u' : ℕ → JetFlowLocalVector × ℂ) (g g' : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ)
    (hu : ∀ k ≤ j, u k = u' k) (hg : ∀ k ≤ j, g k = g' k) :
    D.pairedRootOut V u g j = D.pairedRootOut V u' g' j := by
  have hH : (fun i : Fin (j + 1) => u i.val) = fun i => u' i.val := by
    funext i
    exact hu _ (Nat.le_of_lt_succ i.isLt)
  induction j with
  | zero =>
    simp only [KernelChart.pairedRootOut, KernelChart.pairedRootFull, hH, hg 0 le_rfl]
  | succ j ih =>
    have hPrev := ih (fun k hk => hu k (hk.trans (Nat.le_succ j)))
      (fun k hk => hg k (hk.trans (Nat.le_succ j)))
      (funext fun (i : Fin (j + 1)) => hu i.val (Nat.le_of_lt_succ i.isLt |>.trans (Nat.le_succ j)))
    rw [D.pairedRootOut_succ, D.pairedRootOut_succ, hPrev, hH, hg (j + 1) le_rfl]

/-- The shorter pencil has the same literal ordinary roots when evaluated
at the restricted coordinate. The equality includes the canonical tags. -/
theorem Item4Pencil.roots_prefixCLM_eq
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {k J : ℕ}
    (P : Item4Pencil D) (hk : k ≤ J) (x : Item4EndpointCoordinates D.p Q J) :
    let y := Item4EndpointCoordinates.prefixCLM hk x
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    P.roots y = D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k := by
  intro y a u g
  let a' := y.pencil P.activity P.relativeActivity P.ratio
  let u' := P.history + a'.history
  let g' := D.item4Pair P.history u' P.covarianceDirection a'.1.covariance
  let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
  have hCov j (hj : j ≤ k) : a'.1.covariance j = a.1.covariance j :=
    Item4EndpointCoordinates.prefixCLM_covariance hk x P.activity P.relativeActivity P.ratio j hj
  have hHist j (hj : j ≤ k) : u' j = u j :=
    congrArg (P.history j + ·) (Item4EndpointCoordinates.prefixCLM_history hk x
      P.activity P.relativeActivity P.ratio j hj)
  have hPair j (hj : j ≤ k) : g' j = g j := by
    cases j with
    | zero => simp only [g', g, KernelChart.item4Pair, hCov 0 hj]
    | succ j => simp only [g', g, KernelChart.item4Pair, hCov (j + 1) hj, hHist (j + 1) hj]
  have hRoot := item4_pairedRootOut_congr_prefix D V u' u g' g k hHist hPair
  let address (B : KernelRoots D.p) (hB : B.Ix = Item4RootIx k) : KernelRoots D.p :=
    ⟨Item4RootIx k, B.term ∘ (Equiv.cast hB).symm, B.initialR ∘ (Equiv.cast hB).symm⟩
  have hAddress (B C : KernelRoots D.p) (h : B = C)
      (hB : B.Ix = Item4RootIx k) (hC : C.Ix = Item4RootIx k) :
      address B hB = address C hC := by cases h; rfl
  have hEndpoint : y.endpoint = x.endpoint := rfl
  change D.item4AddressedOut (P.V.add (y.endpoint.smul (P.activity : ℂ))) u' g' k = _
  rw [hEndpoint]
  exact hAddress _ _ hRoot (D.pairedRootOut_ix V u' g' k) (D.pairedRootOut_ix V u g k)

/-- The derivative entering the old-unit contraction is the signed sum
of earlier trims plus the two prescribed local derivatives. Its incoming
path sums the actual old-unit roots at nearby points of the same ball. -/
theorem Item4Pencil.item4_oldUnitInput_hasDerivAt_of_signedTrim
    {D : KernelChart} {Qin Q : JetKernelTreeNormParameters} {J k : ℕ}
    (P : Item4Pencil D) (hk : k < J) (hs : Q.s = infraredScale D.shell (k + 1))
    {L : Item4Lift D Qin Q k} {R r : ℝ} (hr : r ≤ R) (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin J) (hx : x ∈ ball 0 r) :
    let E := Item4EndpointCoordinates D.p Qin J
    let f := Item4EndpointCoordinates.prefixCLM (Q := Qin) hk.le
    let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
    let u (y : E) := P.history + (a y).history
    let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
    let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
    let H (y : E) : Hist (k + 1) := fun i => u y i.val
    let K (y : E) := (D.item4AddressedOut (V y) (u y) (g y) k).map (D.rem (k + 1))
    let B (y : E) := D.oldUnitRootInput (H y) ((K y).insert (D.oldLocal (H y)))
    HasSum (fun i => L.trimMarked i (f x) (f v)) (fderiv ℂ L.remainder (f x) (f v)) →
    ∃ U : ℂ → JetKernelFiniteInputSpace D.p Q, ∃ dU : JetKernelFiniteInputSpace D.p Q,
      HasDerivAt U dU 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ),
        (U t).val = JetKernel.tsum (B (x + t • v)).term ∧
        (∑' i, ((B (x + t • v)).term i).normAt Q.κ Q.ρ Q.s) < ⊤) ∧
      dU.val =
        ((JetKernel.tsum fun i => D.rem (k + 1) (P.mark (f x) (f v) i)).add
          (P.localInputVariation k x v false)).add (P.localInputVariation k x v true) := by
  intro E f a u g V H K B hSigned
  let ψ (t : ℂ) : E := x + t • v
  have hψ : HasDerivAt ψ v 0 := by
    simpa only [ψ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hψ₀ : ψ 0 = x := by simp [ψ]
  have hfx : f x ∈ ball 0 r := Item4EndpointCoordinates.prefixCLM_mem_ball hk.le hx
  have hR := (hL.hasFDerivAt_ordinary hr hfx).2
  have hR' : HasFDerivAt L.remainder (fderiv ℂ L.remainder (f x)) (f (ψ 0)) := by
    rw [hψ₀, hR.fderiv]
    exact hR
  let F (t : ℂ) := L.remainder (f (ψ t))
  let dF := fderiv ℂ L.remainder (f x) (f v)
  have hInner : HasDerivAt (fun t => f (ψ t)) (f v) 0 :=
    f.hasFDerivAt.comp_hasDerivAt 0 hψ
  have hComp := hR'.comp_hasDerivAt 0 hInner
  have hF : HasDerivAt F dF 0 := hComp
  obtain ⟨U, dU, hdU, hU, hD⟩ := P.item4_oldUnitInput_hasDerivAt hk hs x v F dF hF
  obtain ⟨_, hVal, e, he, hE⟩ := hL
  have he₀ := he.comp_injective (i := Sum.inl) Sum.inl_injective
  have he₁ := he.comp_injective (i := Sum.inr) Sum.inr_injective
  have hM (i : Item4MarkedIx D k) := (hE (f x) hfx).2.2.2 i
  have hNorm : Summable (fun i => ‖L.trimMarked i (f x) (f v)‖) :=
    (he₁.mul_right ‖f v‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (norm_nonneg (L.marked i (f x)))).trans (hM i).2) (norm_nonneg _)))
  have hdF : dF.val = JetKernel.tsum fun i => D.rem (k + 1) (P.mark (f x) (f v) i) := by
    dsimp only [dF]
    rw [← hSigned.tsum_eq, jetKernelTreeFullSpace_tsum_val Q _ hNorm]
    exact congrArg JetKernel.tsum (funext fun i => ((hM i).1 (f v)).2)
  refine ⟨U, dU, hdU, ?_, hD.trans (by rw [hdF])⟩
  have hNear : ∀ᶠ t in 𝓝 (0 : ℂ), ψ t ∈ ball (0 : E) r :=
    hψ.continuousAt (by rw [hψ₀]; exact isOpen_ball.mem_nhds hx)
  filter_upwards [hNear] with t ht
  have hfy : f (ψ t) ∈ ball 0 r := Item4EndpointCoordinates.prefixCLM_mem_ball hk.le ht
  have hRoot (i : Item4RootIx k) : (K (ψ t)).term i = (L.trim i (f (ψ t))).val := by
    let get (A : KernelRoots D.p) (hA : A.Ix = Item4RootIx k) : JetKernel D.p :=
      A.term ((Equiv.cast hA).symm i)
    have hGet (A B : KernelRoots D.p) (h : A = B)
        (hA : A.Ix = Item4RootIx k) (hB : B.Ix = Item4RootIx k) : get A hA = get B hB := by
      cases h
      rfl
    have h := hGet _ _ (P.roots_prefixCLM_eq hk.le (ψ t)) rfl rfl
    exact (congrArg (D.rem (k + 1)) h.symm).trans ((hVal _ (ball_subset_ball hr hfy) i).2).symm
  have hNorm' : Summable (fun i => ‖L.trim i (f (ψ t))‖) :=
    he₀.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
      have h := (hE _ hfy).2.2.1 i
      change _ ≤ e (.inl i)
      linarith only [h, norm_nonneg (L.value i (f (ψ t))),
        norm_nonneg (fderiv ℂ (L.value i) (f (ψ t))), norm_nonneg (fderiv ℂ (L.trim i) (f (ψ t)))])
  have hK : ∀ n l z, Summable fun i => ((K (ψ t)).term i).value n l z := by
    intro n l z
    cases n with
    | zero =>
      simp only [JetKernel.support _ 0 l (by omega), summable_zero]
    | succ n =>
      cases n with
      | zero => simp only [JetKernel.support _ 1 l (by omega), summable_zero]
      | succ n =>
        exact ((jetKernelTreeFullCoefficientCLM (p := D.p) Q n l z).hasSum
          hNorm'.of_norm.hasSum).summable.congr (fun i =>
            congrArg (fun W : JetKernel D.p => W.value (n + 2) l z) (hRoot i).symm)
  have hSum : (F t).val = JetKernel.tsum (K (ψ t)).term := by
    rw [show F t = ∑' i, L.trim i (f (ψ t)) from rfl,
      jetKernelTreeFullSpace_tsum_val Q _ hNorm']
    exact congrArg JetKernel.tsum (funext fun i => (hRoot i).symm)
  constructor
  · rw [hU, hSum, D.item4_oldUnitInput_tsum_of_summable k (H (ψ t)) (K (ψ t)) hK]
    rfl
  · have hMass : (∑' i, ((K (ψ t)).term i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
      change (∑' i : Item4RootIx k, ((K (ψ t)).term i).normAt Q.κ Q.ρ Q.s) < ⊤
      have heq : (∑' i : Item4RootIx k, ((K (ψ t)).term i).normAt Q.κ Q.ρ Q.s) =
          ∑' i, (L.trim i (f (ψ t))).val.normAt Q.κ Q.ρ Q.s :=
        tsum_congr (fun i => congrArg (fun K : JetKernel D.p => K.normAt Q.κ Q.ρ Q.s) (hRoot i))
      rw [heq, jetKernelTreeFullSpace_sum_normAt Q _ hNorm']
      exact ENNReal.ofReal_lt_top
    obtain ⟨A, B', C, _, _, _, hLocal⟩ :=
      KernelChart.item4LocalPaths_of_history Q k hs H (Set.univ : Set E)
        ((P.positiveHistory_differentiable (Q := Qin) hk).differentiableOn)
    let Ht := H (ψ t)
    let a := D.oldLocal Ht
    let b := (D.kin (k + 1) (KernelChart.z Ht)).smul (-1)
    let c := (jetLocalQuartic D.p (Ht (Fin.last (k + 1))).1.2.2).normalize
      (1 + KernelChart.z Ht)⁻¹
    have ha := (A (ψ t)).property
    have hb := (B' (ψ t)).property
    have hc := (C (ψ t)).property
    rw [(hLocal _).1] at ha
    rw [(hLocal _).2.1] at hb
    rw [(hLocal _).2.2] at hc
    change (∑' i, (((K (ψ t)).insert a |>.insert b |>.insert c).term i).normAt Q.κ Q.ρ Q.s) < ⊤
    simp only [KernelRoots.insert_mass]
    exact ENNReal.add_lt_top.mpr ⟨hc, ENNReal.add_lt_top.mpr
      ⟨hb, ENNReal.add_lt_top.mpr ⟨ha, hMass⟩⟩⟩

end TiltedIsing.Impl.RG.Packet3
