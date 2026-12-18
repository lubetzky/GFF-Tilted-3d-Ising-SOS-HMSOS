-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ShellDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveAddressEnvelope
import Mathlib.Tactic

/-! # The grouped derivative at the actual successor observation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter
open scoped ENNReal Topology

private theorem item4_positivePair_line {D : KernelChart}
    {Qin : JetKernelTreeNormParameters} {k : ℕ} (P : Item4Pencil D)
    (x v : Item4EndpointCoordinates D.p Qin (k + 1)) (t : ℂ) :
    let a (y : Item4EndpointCoordinates D.p Qin (k + 1)) :=
      (y.pencil P.activity P.relativeActivity P.ratio).1.covariance (k + 1)
    let g := P.basePair (k + 1)
    let dg := P.covarianceDirection (k + 1)
    g.perturb dg (a (x + t • v)) = (g.perturb dg (a x)).perturb (rescalePairing dg (a v)) t := by
  intro a g dg
  have ha : a (x + t • v) = a x + t * a v := by
    let i : Fin (k + 1 + 1) := Fin.last (k + 1)
    have ht : (t • v).2.1 i = t * v.2.1 i := rfl
    simp only [a, Item4EndpointCoordinates.pencil, PrimitivePencilCoordinates.covariance,
      dite_eq_left (Nat.lt_succ_self (k + 1))]
    change (x.2.1 i + (t • v).2.1 i) / (P.relativeActivity (k + 1) : ℂ) =
      x.2.1 i / (P.relativeActivity (k + 1) : ℂ) + t * (v.2.1 i / (P.relativeActivity (k + 1) : ℂ))
    rw [ht]
    ring
  rw [ha]
  suffices (g.perturb dg (a x + t * a v)).value =
      ((g.perturb dg (a x)).perturb (rescalePairing dg (a v)) t).value by
    generalize g.perturb dg (a x + t * a v) = G at this ⊢
    generalize (g.perturb dg (a x)).perturb (rescalePairing dg (a v)) t = T at this ⊢
    cases G
    cases T
    cases this
    rfl
  funext l m
  simp only [JetKernelOneStepPairingData.perturb, rescalePairing]
  ring

private theorem item4_positiveTerm_normalize {D : KernelChart}
    (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (G : ℕ → JetKernelOneStepPairingData D.p) (k : ℕ)
    (g : JetKernelOneStepPairingData D.p) (i : Item4RootIx (k + 1)) :
    let H : Hist (k + 1) := fun i => u i.val
    let ζ := 1 + KernelChart.z H
    let W := (D.item4AddressedOut V u G k).map (D.rem (k + 1))
    let B := D.oldUnitRootInput H (W.insert (D.oldLocal H))
    ζ ≠ 0 → G (k + 1) = rescalePairing g ζ →
    (D.item4AddressedOut V u G (k + 1)).term i = ((B.contract g).term i).normalize ζ := by
  intro H ζ W B hζ hg
  rw [D.item4AddressedOut_succ_term V u G k (D.item4AddressedOut V u G k).initialR]
  change ((D.rootInput H (W.insert (D.oldLocal H))).contract (G (k + 1))).term i = _
  let T := D.rootInput H (W.insert (D.oldLocal H))
  have he : T = B.map (JetKernel.normalize ζ) :=
    D.rootInput_eq_oldUnitMap H (W.insert (D.oldLocal H)) hζ
  rw [hg]
  have he' : T.contract (rescalePairing g ζ) = (B.contract g).map (JetKernel.normalize ζ) :=
    (congrArg (fun U : KernelRoots D.p => U.contract (rescalePairing g ζ)) he).trans
      (B.contract_map_rescalePairing g ζ hζ)
  let eval (A : KernelRoots D.p) (hA : A.Ix = Item4RootIx (k + 1)) : JetKernel D.p :=
    A.term ((Equiv.cast hA).symm i)
  have hEval (A C : KernelRoots D.p) (h : A = C)
      (hA : A.Ix = Item4RootIx (k + 1)) (hC : C.Ix = Item4RootIx (k + 1)) :
      eval A hA = eval C hC := by cases h; rfl
  exact hEval _ _ he' rfl rfl

/-- At positive depth, the ordinary action derivative groups on precisely
the canonical carry, unary and branching data. The inherited derivative
is the previous signed trim; the fresh local and ratio directions enter
in the old-unit input and the outgoing field conversion, respectively.
The same normal reserves are used for both observations. -/
theorem Item4Pencil.item4_positiveGroupedDifferential_of_signedTrim
    {D : KernelChart} {Qin Q Qout : JetKernelTreeNormParameters} {k : ℕ}
    (P : Item4Pencil D) (hs : Q.s = infraredScale D.shell (k + 1))
    {Lprev : Item4Lift D Qin Q k} {L : Item4Lift D Qin Qout (k + 1)}
    {R r : ℝ} (hr : r ≤ R) (hPrev : P.NormalReserve Lprev R r) (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin (k + 1)) (hx : x ∈ ball 0 r) :
    let E := Item4EndpointCoordinates D.p Qin (k + 1)
    let f := Item4EndpointCoordinates.prefixCLM (Q := Qin) (Nat.le_succ k)
    let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
    let u (y : E) := P.history + (a y).history
    let ζ := 1 + (u x (k + 1)).2
    let dζ := ((a v).history (k + 1)).2
    let g := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) ((a x).1.covariance (k + 1))
    let dg := rescalePairing (P.covarianceDirection (k + 1)) ((a v).1.covariance (k + 1))
    ζ ≠ 0 →
    ∀ {c₁ cΓ d : ℝ}, 0 < d →
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ) →
    JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ) →
    HasSum (fun i => Lprev.trimMarked i (f x) (f v)) (fderiv ℂ Lprev.remainder (f x) (f v)) →
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let G := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
    let H : Hist (k + 1) := fun i => u x i.val
    let W := (D.item4AddressedOut V (u x) G k).map (D.rem (k + 1))
    let B := D.oldUnitRootInput H (W.insert (D.oldLocal H))
    ∃ U dU : JetKernelFiniteInputSpace D.p Q,
      U.val = JetKernel.tsum B.term ∧
      (∑' i, (B.term i).normAt Q.κ Q.ρ Q.s) < ⊤ ∧
      dU.val =
        ((JetKernel.tsum fun i => D.rem (k + 1) (P.mark (f x) (f v) i)).add
          (P.localInputVariation k x v false)).add (P.localInputVariation k x v true) ∧
      ∀ n (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt),
        let m := (n + 2) / 2
        let e := preparedShellGroupEquiv (Item4PositiveInputIx k)
        HasSum
          (fun b => ζ⁻¹ ^ m * groupedShellDifferentialCoefficient Q S dg U dU 1 n α z b +
            (-(m : ℂ) * dζ / ζ) * (∑' i, L.value (e ⟨b, i⟩) x).val.value (n + 2) α z)
          ((fderiv ℂ L.action x v).val.value (n + 2) α z) := by
  intro E f a u ζ dζ g dg hne c₁ cΓ d hd S T hSigned V₀ G₀ H₀ W₀ B₀
  let ψ (t : ℂ) : E := x + t • v
  let H (y : E) : Hist (k + 1) := fun i => u y i.val
  let θ (y : E) := (a y).1.covariance
  let G (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (θ y)
  let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
  let W (y : E) := (D.item4AddressedOut (V y) (u y) (G y) k).map (D.rem (k + 1))
  let B (y : E) := D.oldUnitRootInput (H y) ((W y).insert (D.oldLocal (H y)))
  let Z (t : ℂ) := 1 + (u (ψ t) (k + 1)).2
  let F (i : ContractIx (Item4PositiveInputIx k)) (t : ℂ) := L.value i (ψ t)
  have hψ : HasDerivAt ψ v 0 := by
    simpa only [ψ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hψ₀ : ψ 0 = x := by simp [ψ]
  have hZ : HasDerivAt Z dζ 0 :=
    (P.positiveHistory_hasDerivAt_line (Nat.lt_succ_self k) x v).snd.const_add _
  have hZ₀ : Z 0 = ζ := by simp only [Z, hψ₀, ζ]
  obtain ⟨U, dU, hU, hUval, hD⟩ := P.item4_oldUnitInput_hasDerivAt_of_signedTrim
    (Nat.lt_succ_self k) hs hr hPrev x v hx hSigned
  have hNear : ∀ᶠ t in 𝓝 (0 : ℂ), ψ t ∈ ball (0 : E) r ∧ Z t ≠ 0 ∧ ‖t‖ ≤ d⁻¹ ∧
      (U t).val = JetKernel.tsum (B (ψ t)).term ∧
      (∑' i, ((B (ψ t)).term i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    have hψn : ∀ᶠ t in 𝓝 (0 : ℂ), ψ t ∈ ball (0 : E) r :=
      hψ.continuousAt (by rw [hψ₀]; exact isOpen_ball.mem_nhds hx)
    have hZn := hZ.continuousAt.eventually_ne (hZ₀.symm ▸ hne)
    filter_upwards [hψn, hZn, ball_mem_nhds (0 : ℂ) (inv_pos.mpr hd), hUval]
      with y hy hzy hy' hUy
    exact ⟨hy, hzy, (mem_ball_zero_iff.mp hy').le, hUy⟩
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨hPaths, hVal, e, he, hEnvelope⟩ := hL
  have hF (i : ContractIx (Item4PositiveInputIx k)) : DifferentiableOn ℂ (F i) (ball 0 ρ) :=
    (hPaths i).1.comp ((differentiable_id.smul_const v).const_add x).differentiableOn
      (fun _ ht => ball_subset_ball hr (hBall ht).1)
  have hMass (s : Finset (ContractIx (Item4PositiveInputIx k))) t (ht : t ∈ ball 0 ρ) :
      ∑ i ∈ s, ‖F i t‖ ≤ ∑' i, e (.inl i) := by
    let s' : Finset (Item4RootIx (k + 1)) := s
    have he' : Summable (fun i : Item4RootIx (k + 1) => e (.inl i)) :=
      he.comp_injective (i := Sum.inl) Sum.inl_injective
    have hi (y : E) (hy : y ∈ ball 0 r) (i : Item4RootIx (k + 1)) :
        ‖L.value i y‖ ≤ e (.inl i) := by
      have h := (hEnvelope y hy).2.2.1 i
      linarith only [h, norm_nonneg (L.trim i y), norm_nonneg (fderiv ℂ (L.value i) y),
        norm_nonneg (fderiv ℂ (L.trim i) y)]
    exact (Finset.sum_le_sum (fun i _ => hi _ (hBall ht).1 i)).trans
      (he'.sum_le_tsum s' (fun i _ => (norm_nonneg _).trans (hi x hx i)))
  have hTerm (i : ContractIx (Item4PositiveInputIx k)) t (ht : t ∈ ball 0 ρ) :
      (F i t).val = (((B (ψ t)).contract (g.perturb dg t)).term i).normalize (Z t) := by
    have hz := (hBall ht).2.1
    have hVal' : (F i t).val =
        (D.item4AddressedOut (V (ψ t)) (u (ψ t)) (G (ψ t)) (k + 1)).term i :=
      (hVal _ (ball_subset_ball hr (hBall ht).1) i).1
    have hg : G (ψ t) (k + 1) = rescalePairing (g.perturb dg t) (Z t) :=
      congrArg (fun G => rescalePairing G (Z t)) (item4_positivePair_line P x v t)
    exact hVal'.trans (item4_positiveTerm_normalize (V (ψ t)) (u (ψ t))
      (G (ψ t)) k (g.perturb dg t) i hz hg)
  have hReserve : P.NormalReserve L R r := ⟨hPaths, hVal, e, he, hEnvelope⟩
  have hA : HasFDerivAt L.action (fderiv ℂ L.action x) (ψ 0) := by
    rw [hψ₀]
    exact (hReserve.hasFDerivAt_ordinary hr hx).1.differentiableAt.hasFDerivAt
  have hFderiv := (hA.comp_hasDerivAt 0 hψ).deriv
  let AtBase (y : E) : Prop := (U 0).val = JetKernel.tsum (B y).term ∧
    (∑' i, ((B y).term i).normAt Q.κ Q.ρ Q.s) < ⊤
  have hBase : AtBase (ψ 0) := (hBall (mem_ball_self hρ)).2.2.2
  have hBase' : AtBase x := (congrArg AtBase hψ₀).mp hBase
  refine ⟨U 0, dU, hBase'.1, hBase'.2, hD, fun n α z => ?_⟩
  let K (i : Item4PositiveInputIx k) (t : ℂ) := (B (ψ t)).term i
  have hNormOne (X : JetKernel D.p) : X.normalize 1 = X := by
    apply JetKernel.ext_value
    funext q l y
    simp [JetKernel.normalize]
  have hgroup := item4_hasSum_groupedNormalizedShellCoefficient_of_ball_mass
    (I := Item4PositiveInputIx k) Q Qout S T hd Z id hZ (hZ₀.symm ▸ hne) (hasDerivAt_id 0) rfl K U dU hU F
    ρ _ hρ hF (fun i t ht => hTerm (.inl i) t ht)
    (fun a i t ht => by
      rw [hTerm (.inr (.inl (a, i))) t ht]
      simp only [jetPropagatorMarkNormalizedDatum, hNormOne, Nat.zero_add, Nat.factorial_one,
        Nat.cast_one, inv_one, JetKernel.oneStep_smul_one]
      rfl)
    (fun r a i t ht => by
      rw [hTerm (.inr (.inr ⟨r, a, i⟩)) t ht, jetPropagatorMarkNormalizedDatum, hNormOne]
      rfl)
    (fun t ht => ⟨(hBall ht).2.2.1, (hBall ht).2.1, (hBall ht).2.2.2.2, (hBall ht).2.2.2.1⟩)
    hMass n α z
  change deriv (fun t => ∑' i : ContractIx (Item4PositiveInputIx k), F i t) 0 = _ at hFderiv
  have hF₀ (i : ContractIx (Item4PositiveInputIx k)) : F i 0 = L.value i x :=
    congrArg (L.value i) hψ₀
  simpa only [hFderiv, hF₀, hZ₀] using hgroup

end TiltedIsing.Impl.RG.Packet3
