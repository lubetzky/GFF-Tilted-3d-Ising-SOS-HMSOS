-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuccessorAddresses

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PrefixCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedDifferential
import Mathlib.Tactic

/-! # Evaluation of the inherited and current-shell addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4AddressedOut_congr (D : KernelChart) (V : JetKernel D.p)
    {u u' : ℕ → JetFlowLocalVector × ℂ} {g g' : ℕ → JetKernelOneStepPairingData D.p} (j : ℕ)
    (hu : ∀ i ≤ j, u i = u' i) (hg : ∀ i ≤ j, g i = g' i) :
    D.item4AddressedOut V u g j = D.item4AddressedOut V u' g' j := by
  have hRoot := item4_pairedRootOut_congr_prefix D V u u' g g' j hu hg
  let address (B : KernelRoots D.p) (hB : B.Ix = Item4RootIx j) : KernelRoots D.p :=
    ⟨Item4RootIx j, B.term ∘ (Equiv.cast hB).symm, B.initialR ∘ (Equiv.cast hB).symm⟩
  have transport (B C : KernelRoots D.p) (h : B = C)
      (hB : B.Ix = Item4RootIx j) (hC : C.Ix = Item4RootIx j) :
      address B hB = address C hC := by cases h; rfl
  exact transport _ _ hRoot _ _

private theorem item4_roots_fixed_congr {p : Fin 2 → ℝ × ℝ} {I : Type}
    {F G : I → JetKernel p} {tF tG : I → Bool}
    (h : (⟨I, F, tF⟩ : KernelRoots p) = ⟨I, G, tG⟩) : F = G ∧ tF = tG := by
  have h₀ (B C : KernelRoots p) (hBC : B = C) (hB : I = B.Ix) (hC : I = C.Ix) :
      B.term ∘ Equiv.cast hB = C.term ∘ Equiv.cast hC ∧
        B.initialR ∘ Equiv.cast hB = C.initialR ∘ Equiv.cast hC := by
    subst C
    exact ⟨rfl, rfl⟩
  exact h₀ _ _ h rfl rfl

private theorem item4Seed_zero_congr (D : KernelChart) (V dV : JetKernel D.p)
    {u u' du du' : ℕ → JetFlowLocalVector × ℂ}
    {g g' dg dg' : ℕ → JetKernelOneStepPairingData D.p}
    (hu : u 0 = u' 0) (hg : g 0 = g' 0) (hdg : dg 0 = dg' 0)
    (c : Item4BirthChannel) :
    D.item4Seed V dV u du g dg 0 c = D.item4Seed V dV u' du' g' dg' 0 c := by
  have hH : (fun i : Fin 1 => u i.val) = fun i => u' i.val := by
    funext i
    have hi : i.val = 0 := Fin.val_eq_zero i
    rwa [hi]
  cases c with
  | endpoint =>
    let F (H : Hist 0) : Item4Seed D.p (Item4SeedIx D.loc 0 .endpoint) :=
      ⟨(D.rootInput H (D.initialRoots V)).endpointMarkedContract (g' 0) (D.initialRoots dV).term,
        Sum.elim id (Sum.elim (fun a => a.2) (fun a => a.2.2.2.1)), fun _ => false⟩
    simp only [KernelChart.item4Seed, hg]
    exact congrArg F hH
  | unary =>
    let F (H : Hist 0) : Item4Seed D.p (Item4SeedIx D.loc 0 .unary) :=
      let U := D.rootInput H (D.initialRoots V)
      ⟨wickFreshSelfRoot (g' 0) (dg' 0) (infraredScale D.shell 0) 1 U.term,
        fun a => U.initialR a.2.1, fun a => a.2.2.2.2.isLeft⟩
    simp only [KernelChart.item4Seed, hg, hdg]
    exact congrArg F hH
  | branch =>
    let F (H : Hist 0) : Item4Seed D.p (Item4SeedIx D.loc 0 .branch) :=
      let U := D.rootInput H (D.initialRoots V)
      ⟨fun a => wickMarkedRoot (g' 0) (dg' 0) (infraredScale D.shell 0) 1
        a.1.2.1.family a.1.2.1.mask (fun i => U.term (a.1.2.2 i)) a.2,
        fun a => decide (∃ i, U.initialR (a.1.2.2 i) = true), fun a => a.2.2.2.isLeft⟩
    simp only [KernelChart.item4Seed, hg, hdg]
    exact congrArg F hH

private theorem item4Seed_succ_congr (D : KernelChart) (V dV : JetKernel D.p)
    {u u' du du' : ℕ → JetFlowLocalVector × ℂ}
    {g g' dg dg' : ℕ → JetKernelOneStepPairingData D.p} (j : ℕ)
    (hu : ∀ i ≤ j + 1, u i = u' i) (hdu : du (j + 1) = du' (j + 1))
    (hg : ∀ i ≤ j + 1, g i = g' i) (hdg : dg (j + 1) = dg' (j + 1)) (c : Item4BirthChannel) :
    D.item4Seed V dV u du g dg (j + 1) c = D.item4Seed V dV u' du' g' dg' (j + 1) c := by
  have hH : (fun i : Fin (j + 2) => u i.val) = fun i => u' i.val := by
    funext i
    exact hu _ (Nat.le_of_lt_succ i.isLt)
  have hPrev := item4AddressedOut_congr D V j
    (fun i hi => hu i (hi.trans (Nat.le_succ j)))
    (fun i hi => hg i (hi.trans (Nat.le_succ j)))
  have hNow := item4AddressedOut_congr D V (j + 1) hu hg
  let B := D.item4AddressedOut V u g j
  let B' := D.item4AddressedOut V u' g' j
  let O := D.item4AddressedOut V u g (j + 1)
  let O' := D.item4AddressedOut V u' g' (j + 1)
  obtain ⟨ht, htag⟩ := item4_roots_fixed_congr (I := Item4RootIx j) (F := B.term)
    (G := B'.term) (tF := B.initialR) (tG := B'.initialR) hPrev
  obtain ⟨htO, htagO⟩ := item4_roots_fixed_congr (I := Item4RootIx (j + 1)) (F := O.term)
    (G := O'.term) (tF := O.initialR) (tG := O'.initialR) hNow
  let W (F : Item4RootIx j → JetKernel D.p) (t : Item4RootIx j → Bool) : KernelRoots D.p :=
    (⟨Item4RootIx j, F, t⟩ : KernelRoots D.p).map (D.rem (j + 1))
  let ζ := 1 + KernelChart.z (fun i : Fin (j + 2) => u' i.val)
  let H : Hist (j + 1) := fun i => u' i.val
  let d := du' (j + 1)
  let q := (u' (j + 1)).1.2.2
  let A (i : Bool) := if i then jetLocalQuartic D.p (ζ ^ 2 * d.1.2.2 + 2 * ζ * q * d.2)
    else D.embed (j + 1) ⟨d.1.1, d.1.2.1, 0⟩
  let G := rescalePairing (g' (j + 1)) ζ⁻¹
  let s := infraredScale D.shell (j + 1)
  cases c with
  | endpoint =>
    simp only [KernelChart.item4Seed, hu _ le_rfl, hg _ le_rfl, hdu]
    rw [hH]
    let F (f : Item4RootIx j → JetKernel D.p) (t : Item4RootIx j → Bool)
        (o : Item4RootIx (j + 1) → JetKernel D.p) (ot : Item4RootIx (j + 1) → Bool) :
        Item4Seed D.p (Item4SeedIx D.loc (j + 1) .endpoint) :=
      ⟨Sum.elim (fun i => ((D.oldUnitRootInput H ((W f t).insert (D.oldLocal H))).endpointMarkedContract G A i).normalize ζ)
        (fun i => (o i).degreeMultiply (fun m => -(m : ℂ) * d.2 / ζ)),
        Sum.elim (fun _ => false) ot, fun _ => false⟩
    change F B.term B.initialR O.term O.initialR = F B'.term B'.initialR O'.term O'.initialR
    rw [ht, htag, htO, htagO]
  | unary =>
    simp only [KernelChart.item4Seed, hg _ le_rfl, hdg]
    rw [hH]
    let F (f : Item4RootIx j → JetKernel D.p) (t : Item4RootIx j → Bool) :
        Item4Seed D.p (Item4SeedIx D.loc (j + 1) .unary) :=
      let U := D.sineFreshSelfInput H (W f t)
      ⟨wickFreshSelfRoot G (dg' (j + 1)) s ζ U.term,
        fun a => U.initialR a.2.1, fun a => a.2.2.2.2.isLeft⟩
    change F B.term B.initialR = F B'.term B'.initialR
    rw [ht, htag]
  | branch =>
    let F (H : Hist (j + 1)) (f : Item4RootIx j → JetKernel D.p) (t : Item4RootIx j → Bool) :
        Item4Seed D.p (Item4SeedIx D.loc (j + 1) .branch) :=
      let R := W f t
      let U := D.taylorMarkInput H R
      let z := 1 + KernelChart.z H
      let G := rescalePairing (g' (j + 1)) z⁻¹
      match D.loc with
      | .taylor =>
        ⟨fun a => wickMarkedRoot G (dg' (j + 1)) s z a.1.2.1.family a.1.2.1.mask
          (fun i => U.term (a.1.2.2 i)) a.2,
          fun a => decide (∃ i, U.initialR (a.1.2.2 i) = true), fun a => a.2.2.2.isLeft⟩
      | .sine =>
        ⟨fun a => wickMarkedRoot G (dg' (j + 1)) s z a.1.2.1.family a.1.2.1.mask
          (fun i => D.sineInputComponent H R (a.1.2.2 i) (a.2.1 i)) a.2.2,
          fun a => decide (∃ i, U.initialR (a.1.2.2 i) = true), fun a => a.2.2.2.2.isLeft⟩
    simp only [KernelChart.item4Seed, hg _ le_rfl, hdg]
    change F (fun i => u i.val) B.term B.initialR = F (fun i => u' i.val) B'.term B'.initialR
    exact (congrArg (fun H => F H B.term B.initialR) hH).trans
      (congrArg₂ (F (fun i => u' i.val)) ht htag)

private theorem item4Propagate_congr (D : KernelChart) (V : JetKernel D.p)
    {u u' : ℕ → JetFlowLocalVector × ℂ} {g g' : ℕ → JetKernelOneStepPairingData D.p}
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) (n : ℕ)
    (hu : ∀ i ≤ k + n, u i = u' i) (hg : ∀ i ≤ k + n, g i = g' i) :
    D.item4Propagate V u g k K n = D.item4Propagate V u' g' k K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hH : (fun i : Fin (k + n + 2) => u i.val) = fun i => u' i.val := by
      funext i
      exact hu _ (Nat.le_of_lt_succ i.isLt)
    have hu' i (hi : i ≤ k + n) := hu i (hi.trans (Nat.le_succ (k + n)))
    have hg' i (hi : i ≤ k + n) := hg i (hi.trans (Nat.le_succ (k + n)))
    have hR := item4AddressedOut_congr D V (k + n) hu' hg'
    funext a
    simp only [KernelChart.item4Propagate, hg (k + n + 1) le_rfl, ih hu' hg']
    rw [hH]
    let B := D.item4AddressedOut V u g (k + n)
    let B' := D.item4AddressedOut V u' g' (k + n)
    obtain ⟨ht, htag⟩ := item4_roots_fixed_congr (I := Item4RootIx (k + n)) (F := B.term)
      (G := B'.term) (tF := B.initialR) (tG := B'.initialR) hR
    let j := k + n + 1
    let H : Hist j := fun i => u' i.val
    let F (f : Item4RootIx (k + n) → JetKernel D.p) (t : Item4RootIx (k + n) → Bool) :=
      let R := (⟨Item4RootIx (k + n), f, t⟩ : KernelRoots D.p).map (D.rem j)
      let U := D.rootInput H (R.insert (D.oldLocal H))
      U.endpointMarkedContract (g' j)
        (fun i => (D.rem j (D.item4Propagate V u' g' k K n i)).normalize (1 + KernelChart.z H)) a
    change F B.term B.initialR = F B'.term B'.initialR
    rw [ht, htag]

/-- Restricting the independent coordinates to a shorter prefix preserves
the distinguished kernel at every address of that prefix. This applies
before taking any signed sum or absolute mass. -/
theorem Item4Pencil.mark_prefixCLM_eq
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {K J : ℕ}
    (P : Item4Pencil D) (hK : K ≤ J) (x v : Item4EndpointCoordinates D.p Q J)
    (i : Item4MarkedIx D K) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    P.mark (Item4EndpointCoordinates.prefixCLM hK x) (Item4EndpointCoordinates.prefixCLM hK v) i =
      D.item4Propagate V u g i.1.val (P.seed x v i.1.val i.2.1).term (K - i.1.val) i.2.2 := by
  intro a u g V
  let f := Item4EndpointCoordinates.prefixCLM (p := D.p) (Q := Q) hK
  let a' := (f x).pencil P.activity P.relativeActivity P.ratio
  let u' := P.history + a'.history
  let g' := D.item4Pair P.history u' P.covarianceDirection a'.1.covariance
  have hk : i.1.val ≤ K := Nat.le_of_lt_succ i.1.isLt
  have hu j (hj : j ≤ K) : u' j = u j :=
    congrArg (P.history j + ·) (Item4EndpointCoordinates.prefixCLM_history hK x
      P.activity P.relativeActivity P.ratio j hj)
  have hg j (hj : j ≤ K) : g' j = g j := by
    have hCov := Item4EndpointCoordinates.prefixCLM_covariance hK x
      P.activity P.relativeActivity P.ratio j hj
    change a'.1.covariance j = a.1.covariance j at hCov
    cases j with
    | zero => simp only [g', g, KernelChart.item4Pair, hCov]
    | succ j => simp only [g', g, KernelChart.item4Pair, hCov, hu _ hj]
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let d' := (f v).pencil P.activity P.relativeActivity P.ratio
  let dV := v.endpoint.smul (P.activity : ℂ)
  let dg j := rescalePairing (P.covarianceDirection j) (d.1.covariance j)
  let dg' j := rescalePairing (P.covarianceDirection j) (d'.1.covariance j)
  have hSeedAt (j : ℕ) (hj : j ≤ K) (c : Item4BirthChannel) :
      D.item4Seed V dV u' d'.history g' dg' j c = D.item4Seed V dV u d.history g dg j c := by
    have hDir : dg' j = dg j := congrArg (rescalePairing (P.covarianceDirection j))
      (Item4EndpointCoordinates.prefixCLM_covariance hK v P.activity P.relativeActivity P.ratio j hj)
    cases j with
    | zero =>
      exact item4Seed_zero_congr D V dV (u := u') (u' := u) (du := d'.history) (du' := d.history)
        (g := g') (g' := g) (dg := dg') (dg' := dg) (hu 0 hj) (hg 0 hj) hDir c
    | succ j =>
      exact item4Seed_succ_congr D V dV (u := u') (u' := u) (du := d'.history) (du' := d.history)
        (g := g') (g' := g) (dg := dg') (dg' := dg) j
        (fun l hl => hu l (hl.trans hj))
        (Item4EndpointCoordinates.prefixCLM_history hK v P.activity P.relativeActivity P.ratio _ hj)
        (fun l hl => hg l (hl.trans hj)) hDir c
  have hSeed : P.seed (f x) (f v) i.1.val i.2.1 = P.seed x v i.1.val i.2.1 := by
    have hEnd (z : Item4EndpointCoordinates D.p Q J) : (f z).endpoint = z.endpoint := rfl
    unfold Item4Pencil.seed
    dsimp only
    rw [hEnd x, hEnd v]
    exact hSeedAt i.1.val hk i.2.1
  change D.item4Propagate V u' g' i.1.val (P.seed (f x) (f v) i.1.val i.2.1).term _ _ = _
  rw [hSeed]
  have hN := Nat.add_sub_of_le hk
  exact congrFun (item4Propagate_congr D V i.1.val _ (K - i.1.val)
    (fun j hj => hu j (hj.trans_eq hN)) (fun j hj => hg j (hj.trans_eq hN))) i.2.2

end TiltedIsing.Impl.RG.Packet3
