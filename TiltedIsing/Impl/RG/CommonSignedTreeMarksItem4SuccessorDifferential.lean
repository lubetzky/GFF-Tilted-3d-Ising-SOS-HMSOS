-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuccessorChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveCovarianceSigned
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineFiniteSigned
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RatioSigned
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TrimDifferential

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BranchBirthAddress
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstSigned
import Mathlib.Tactic

/-! # Signed birth induction at a successor shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- At the observation shell, the two grouped covariance series sum to
the unary and branching parts of the canonical birth family. -/
theorem Item4Pencil.item4_positiveCovarianceHasSum_of_oldUnitMass
    {D : KernelChart} {Qin Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (hs : Q.s = infraredScale D.shell (J + 1))
    (x v : Item4EndpointCoordinates D.p Qin (J + 1))
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let b := v.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let H : Hist (J + 1) := fun i => u i.val
    let ζ := 1 + KernelChart.z H
    let G := (P.basePair (J + 1)).perturb (P.covarianceDirection (J + 1)) (a.1.covariance (J + 1))
    let dG := rescalePairing (P.covarianceDirection (J + 1)) (b.1.covariance (J + 1))
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let W := (D.item4AddressedOut V u g J).map (D.rem (J + 1))
    let W₀ := D.oldUnitRootInput H (W.insert (D.oldLocal H))
    let s := ζ⁻¹ ^ ((n + 2) / 2)
    let F (c : Item4BirthChannel) (i : Item4SeedIx D.loc (J + 1) c) :=
      ((P.seed x v (J + 1) c).term i).value (n + 2) α z
    ζ ≠ 0 →
    ∀ {c₁ cΓ d : ℝ}, 0 < d →
    (S : JetKernelTreeShellControl G Q.κ Q.s c₁ cΓ) →
    JetKernelTreeShellControl dG Q.κ Q.s (d * c₁) (d * cΓ) →
    ∀ U : JetKernelFiniteInputSpace D.p Q,
      U.val = JetKernel.tsum W₀.term →
      (∑' i, (W₀.term i).normAt Q.κ Q.ρ Q.s) < ⊤ →
      Summable (F .unary) → Summable (F .branch) →
      HasSum (fun i : JetKernelOneStepCanonicalSelfIndex =>
        s * signedCovarianceDatumCoefficient i.datum G dG Q.s cΓ (fun _ => U.val) (n + 2) α z)
        (∑' i, F .unary i) ∧
      HasSum (fun i : (q : ℕ) × JetKernelOneStepColorDatum (q + 2) =>
        s * signedCovarianceDatumCoefficient i.2 G dG Q.s cΓ (fun _ => U.val) (n + 2) α z)
        (∑' i, F .branch i) := by
  intro a b u H ζ G dG V g W W₀ s F hζ c₁ cΓ d hd S T U hU hMass hFU hFB
  let F₁ (i : FreshSelfMarkIndex (Item4PositiveInputIx J)) :=
    (wickFreshSelfRoot G dG Q.s ζ (D.sineFreshSelfInput H W).term i).value (n + 2) α z
  have hF₁ (i : FreshSelfMarkIndex (Item4PositiveInputIx J)) : F .unary i = F₁ i := by
    have hG : rescalePairing (g (J + 1)) ζ⁻¹ = G := item4_rescalePairing_cancel G ζ hζ
    change (wickFreshSelfRoot (rescalePairing (g (J + 1)) ζ⁻¹) dG (infraredScale D.shell (J + 1))
      ζ (D.sineFreshSelfInput H W).term i).value (n + 2) α z = F₁ i
    unfold F₁
    rw [hG, hs]
  have hUnary := D.item4_positiveUnary_hasSum_of_oldUnitMass H W Q S T hd n α z hMass
    (hFU.congr hF₁)
  have hUnary' : HasSum (fun i : JetKernelOneStepCanonicalSelfIndex =>
      s * signedCovarianceDatumCoefficient i.datum G dG Q.s cΓ (fun _ => U.val) (n + 2) α z)
      (∑' i, F .unary i) := by
    have hSum : (∑' i : FreshSelfMarkIndex (Item4PositiveInputIx J), F .unary i) = ∑' i, F₁ i :=
      tsum_congr hF₁
    change HasSum _ (∑' i : FreshSelfMarkIndex (Item4PositiveInputIx J), F .unary i)
    rw [hU, hSum]
    exact hUnary
  have hBranch : HasSum (fun i : (q : ℕ) × JetKernelOneStepColorDatum (q + 2) =>
      s * signedCovarianceDatumCoefficient i.2 G dG Q.s cΓ (fun _ => U.val) (n + 2) α z)
      (∑' i, F .branch i) := by
    rw [hU]
    by_cases hLoc : D.loc = .taylor
    · let eT := item4TaylorBranchBirthEquiv D J hLoc
      let FT (i : PlainBranchMarkIndex (Item4PositiveInputIx J)) :=
        (wickMarkedRoot G dG Q.s ζ i.1.2.1.family i.1.2.1.mask
          (fun l => (D.taylorMarkInput H W).term (i.1.2.2 l)) i.2).value (n + 2) α z
      have he (i : PlainBranchMarkIndex (Item4PositiveInputIx J)) : F .branch (eT.symm i) = FT i := by
        dsimp only [FT]
        rw [hs]
        exact congrArg (fun K : JetKernel D.p => K.value (n + 2) α z)
          (P.item4_taylorBranchBirth_eq_of_oldUnits hLoc x v J i hζ)
      rw [← eT.symm.tsum_eq (F .branch), tsum_congr he]
      exact D.item4_positiveTaylorBranch_hasSum_of_oldUnitMass H W Q S T hd n α z hMass
        ((hFB.comp_injective eT.symm.injective).congr he)
    · have hSine : D.loc = .sine := by
        cases hD : D.loc
        · exact (hLoc hD).elim
        · rfl
      let eS := item4SineBranchBirthEquiv D J hSine
      let FS (i : FreshBranchMarkIndex (Item4RootIx J)) :=
        (wickMarkedRoot G dG Q.s ζ i.1.2.1.family i.1.2.1.mask
          (fun l => D.sineInputComponent H W (i.1.2.2 l) (i.2.1 l)) i.2.2).value (n + 2) α z
      have he (i : FreshBranchMarkIndex (Item4RootIx J)) : F .branch (eS.symm i) = FS i := by
        have hk := P.item4_sineBranchBirth_eq_smul_of_oldUnits hSine x v J i hζ
        have hk' := wickMarkedRoot_smul_direction G (P.covarianceDirection (J + 1))
          (infraredScale D.shell (J + 1)) ζ (b.1.covariance (J + 1)) i.1.2.1.family i.1.2.1.mask
          (fun l => D.sineInputComponent H W (i.1.2.2 l) (i.2.1 l)) i.2.2
        dsimp only [FS]
        rw [hs]
        exact congrArg (fun K : JetKernel D.p => K.value (n + 2) α z) (hk.trans hk'.symm)
      rw [← eS.symm.tsum_eq (F .branch), tsum_congr he]
      exact D.item4_sineBranch_hasSum_of_finiteOldUnitMass hSine H W Q S T hd n α z hMass
        ((hFB.comp_injective eS.symm.injective).congr he)
  exact ⟨hUnary', hBranch⟩

private theorem item4_groupedCoefficient_split {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) {G : JetKernelOneStepPairingData p}
    {c₁ cΓ : ℝ} (S : JetKernelTreeShellControl G Q.κ Q.s c₁ cΓ)
    (dG : JetKernelOneStepPairingData p) (U dU : JetKernelFiniteInputSpace p Q)
    (s : ℂ) (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt)
    (i : PreparedShellGroup) :
      s * groupedShellDifferentialCoefficient Q S dG U dU 0 n α z i +
          Sum.elim (fun _ : Unit => (0 : ℂ)) (Sum.elim
            (fun j : JetKernelOneStepCanonicalSelfIndex =>
              s * signedCovarianceDatumCoefficient j.datum G dG Q.s cΓ (fun _ => U.val) _ α z)
            (fun j : (q : ℕ) × JetKernelOneStepColorDatum (q + 2) =>
              s * signedCovarianceDatumCoefficient j.2 G dG Q.s cΓ (fun _ => U.val) _ α z)) i =
        s * groupedShellDifferentialCoefficient Q S dG U dU 1 n α z i := by
  rcases i with _ | (i | ⟨q, i⟩)
  · exact add_zero _
  · simp only [Sum.elim_inr, Sum.elim_inl, groupedShellDifferentialCoefficient_self,
      zero_mul, zero_add, one_mul]
    rw [mul_add]
    exact add_comm _ _
  · simp only [Sum.elim_inr, groupedShellDifferentialCoefficient_branch,
      zero_mul, zero_add, one_mul]
    rw [mul_add]
    exact add_comm _ _

private theorem item4_grouped_birthSums
    (child differential ratio : PreparedShellGroup → ℂ)
    (unary : JetKernelOneStepCanonicalSelfIndex → ℂ)
    (branch : ((j : ℕ) × JetKernelOneStepColorDatum (j + 2)) → ℂ)
    {a b c q w : ℂ}
    (hChild : HasSum child a) (hUnary : HasSum unary b) (hBranch : HasSum branch c)
    (hRatio : HasSum ratio q) (hDiff : HasSum (fun i => differential i + ratio i) w)
    (hPoint : ∀ i, child i + Sum.elim (fun _ : Unit => (0 : ℂ)) (Sum.elim unary branch) i =
      differential i) :
    w = a + (b + c) + q := by
  have hZero : HasSum (fun _ : Unit => (0 : ℂ)) 0 := hasSum_zero
  have hCov := HasSum.sum (f := Sum.elim (fun _ : Unit => (0 : ℂ)) (Sum.elim unary branch))
    hZero (HasSum.sum (f := Sum.elim unary branch) hUnary hBranch)
  rw [zero_add] at hCov
  have hBoth := HasSum.add (HasSum.add hChild hCov) hRatio
  exact hDiff.unique (hBoth.congr_fun (fun i => congrArg (· + ratio i) (hPoint i).symm))

/-- The positive-shell signed derivative is the canonical successor
series if the previous fixed-trim series represents its derivative.
The shell hypotheses concern the moving old-unit pairing and the
primitive covariance direction. Finite old-unit input mass justifies recombining the signed sine components.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem Item4Pencil.item4_positiveBirthHasSum_of_signedTrim
    {D : KernelChart} {Qin Q Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (hs : Q.s = infraredScale D.shell (J + 1))
    {Lprev : Item4Lift D Qin Q J} {L : Item4Lift D Qin Qout (J + 1)}
    {R r : ℝ} (hr : r ≤ R) (hPrev : P.NormalReserve Lprev R r) (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin (J + 1)) (hx : x ∈ ball 0 r) :
    let f := Item4EndpointCoordinates.prefixCLM (p := D.p) (Q := Qin) (Nat.le_succ J)
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let b := v.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let H : Hist (J + 1) := fun i => u i.val
    let ζ := 1 + KernelChart.z H
    let G := (P.basePair (J + 1)).perturb (P.covarianceDirection (J + 1)) (a.1.covariance (J + 1))
    let dG := rescalePairing (P.covarianceDirection (J + 1)) (b.1.covariance (J + 1))
    ζ ≠ 0 →
    ∀ {c₁ cΓ d : ℝ}, 0 < d →
    (S : JetKernelTreeShellControl G Q.κ Q.s c₁ cΓ) →
    JetKernelTreeShellControl dG Q.κ Q.s (d * c₁) (d * cΓ) →
    HasSum (fun i => Lprev.trimMarked i (f x) (f v)) (fderiv ℂ Lprev.remainder (f x) (f v)) →
    HasSum (fun i => L.marked i x v) (fderiv ℂ L.action x v) := by
  intro f a b u H ζ G dG hζ c₁ cΓ d hd S T hPrevSum
  obtain ⟨U, dU, hU, hMass, hD, hDiff⟩ :=
    P.item4_positiveGroupedDifferential_of_signedTrim hs hr hPrev hL x v hx hζ hd S T hPrevSum
  apply hL.hasSum_markedAction_of_signed hx v
  apply JetKernel.ext_value
  funext m α z
  obtain _ | _ | n := m
  · rw [JetKernel.support _ 0 α (by norm_num), JetKernel.support _ 0 α (by norm_num)]
  · rw [JetKernel.support _ 1 α (by norm_num), JetKernel.support _ 1 α (by norm_num)]
  rw [jetKernelTree_tsum_value]
  let s := ζ⁻¹ ^ ((n + 2) / 2)
  let F (c : Item4BirthChannel) (i : Item4SeedIx D.loc (J + 1) c) :=
    ((P.seed x v (J + 1) c).term i).value (n + 2) α z
  obtain ⟨_, hF, hEq⟩ := hL.markCoefficient_tsum_succ x v hx n α z
  have hChild := P.item4_positiveChildren_hasSum_of_normalReserve hs hPrev hL x v hx n α z
    hζ S dG U dU hU hMass hD
  obtain ⟨hUnary', hBranch⟩ := P.item4_positiveCovarianceHasSum_of_oldUnitMass hs x v n α z
    hζ hd S T U hU hMass (hF .unary) (hF .branch)
  have hRatio := P.item4_ratioBirth_hasSum_of_normalReserve L hr hL x v hx n α z
  have hPoint := item4_groupedCoefficient_split Q S dG U dU s n α z
  have hDeriv := item4_grouped_birthSums _ _ _ _ _ hChild hUnary' hBranch hRatio (hDiff n α z) hPoint
  let A := ∑' i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J),
    (P.mark x v ((item4MarkedSuccessorEquiv D J).symm (.inl i))).value (n + 2) α z
  let B := ∑' i : EndpointMarkStepIx (Item4PositiveInputIx J) Bool, F .endpoint (.inl i)
  let C := ∑' i, F .unary i
  let E := ∑' i, F .branch i
  let Tsum := ∑' i : Item4RootIx (J + 1), F .endpoint (.inr i)
  have hEnds : (∑' i, F .endpoint i) = B + Tsum :=
    Summable.tsum_sum ((hF .endpoint).comp_injective Sum.inl_injective)
      ((hF .endpoint).comp_injective Sum.inr_injective)
  have hEndsOrder (a b c d e : ℂ) : a + b + (c + d) + e = a + (b + e) + c + d := by abel
  change ((fderiv ℂ L.action x) v).val.value (n + 2) α z = A + B + (C + E) + Tsum at hDeriv
  change (∑' i, (P.mark x v i).value (n + 2) α z) = A + (∑' i, F .endpoint i) + C + E at hEq
  rw [hEnds] at hEq
  exact hDeriv.trans ((hEndsOrder A B C E Tsum).trans hEq.symm)

end TiltedIsing.Impl.RG.Packet3
