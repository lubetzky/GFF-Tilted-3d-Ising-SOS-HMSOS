-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ContractPaths
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

/-! # The recursive addressed path through a positive shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- On an open parameter domain the displayed root family has differentiable
lifts with one address index and one initial-remainder tag function. -/
@[expose] def KernelRoots.HasDifferentiablePathsOn {p : Fin 2 → ℝ × ℝ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : Set E) (K : E → KernelRoots p) (value : F → JetKernel p) : Prop :=
  ∃ (I : Type) (tag : I → Bool) (f : I → E → F), (∀ i, DifferentiableOn ℂ (f i) U) ∧
    ∀ x ∈ U, K x = ⟨I, fun i => value (f i x), tag⟩

/-- The exact fixed trim acts on the path at every address. -/
theorem KernelRoots.HasDifferentiablePathsOn.map
    {p : Fin 2 → ℝ × ℝ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {U : Set E} {K : E → KernelRoots p} {f : F → JetKernel p} {g : G → JetKernel p}
    (h : KernelRoots.HasDifferentiablePathsOn U K f) (op : JetKernel p → JetKernel p)
    (L : F →L[ℂ] G) (hL : ∀ v, g (L v) = op (f v)) :
    KernelRoots.HasDifferentiablePathsOn U (fun x => (K x).map op) g := by
  obtain ⟨I, tag, F, hF, hK⟩ := h
  refine ⟨I, tag, fun i x => L (F i x), fun i => L.differentiable.comp_differentiableOn (hF i), ?_⟩
  intro x hx
  change (K x).map op = _
  rw [hK x hx]
  exact congrArg (fun t => KernelRoots.mk I t tag) (funext fun i => (hL (F i x)).symm)

private theorem pathsOn_insert
    {p : Fin 2 → ℝ × ℝ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set E} {K : E → KernelRoots p} {f : F → JetKernel p}
    (h : KernelRoots.HasDifferentiablePathsOn U K f) (V : E → F) (hV : DifferentiableOn ℂ V U) :
    KernelRoots.HasDifferentiablePathsOn U (fun x => (K x).insert (f (V x))) f := by
  obtain ⟨I, tag, F, hF, hK⟩ := h
  refine ⟨Unit ⊕ I, Sum.elim (fun _ => false) tag, Sum.elim (fun _ => V) F, ?_, ?_⟩
  · intro i
    cases i
    · exact hV
    · exact hF _
  · intro x hx
    change (K x).insert (f (V x)) = _
    rw [hK x hx]
    have ht : Sum.elim (fun _ : Unit => f (V x)) (fun i => f (F i x)) =
        (fun i => f (Sum.elim (fun _ : Unit => V) F i x)) := by
      funext i
      cases i <;> rfl
    exact congrArg (fun t => KernelRoots.mk (Unit ⊕ I) t (Sum.elim (fun _ => false) tag)) ht

private theorem item4_positive_oldUnitPaths {D : KernelChart} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (Q : JetKernelTreeNormParameters)
    (k : ℕ) (hs : Q.s = infraredScale D.shell (k + 1)) (U : Set E)
    (H : E → Hist (k + 1)) (hH : DifferentiableOn ℂ (fun x => H x (Fin.last (k + 1))) U)
    (K : E → KernelRoots D.p)
    (hK : KernelRoots.HasDifferentiablePathsOn U K
      (fun v : JetKernelFiniteInputSpace D.p Q => v.val)) :
    KernelRoots.HasDifferentiablePathsOn U
      (fun x => D.oldUnitRootInput (H x) ((K x).insert (D.oldLocal (H x))))
      (fun v : JetKernelFiniteInputSpace D.p Q => v.val) := by
  obtain ⟨A, B, C, hA, hB, hC, hVal⟩ := KernelChart.item4LocalPaths_of_history Q k hs H U hH
  have h := pathsOn_insert (pathsOn_insert (pathsOn_insert hK A hA) B hB) C hC
  obtain ⟨I, tag, F, hF, hKval⟩ := h
  refine ⟨I, tag, F, hF, ?_⟩
  intro x hx
  have h := hKval x hx
  dsimp only at h
  rw [(hVal x).1, (hVal x).2.1, (hVal x).2.2] at h
  simp only [KernelChart.oldUnitRootInput, Nat.succ_ne_zero, ite_false]
  exact h

private theorem item4_contractedPaths_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : JetKernelTreeNormParameters) {g dg : JetKernelOneStepPairingData p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (R : ℝ) (hR : 1 ≤ R) (hR₂ : R ≤ Real.sqrt 2) (U : Set E)
    (θ ζ : E → ℂ) (hθ : DifferentiableOn ℂ θ U) (hζ : DifferentiableOn ℂ ζ U)
    (hsmall : ∀ x ∈ U, ζ x ≠ 0 ∧ ‖(ζ x)⁻¹‖ < R)
    (K : E → KernelRoots p)
    (hK : KernelRoots.HasDifferentiablePathsOn U K (fun v : JetKernelFiniteInputSpace p Q => v.val)) :
    KernelRoots.HasDifferentiablePathsOn U
      (fun x => ((K x).contract (g.perturb dg (θ x))).map (JetKernel.normalize (ζ x)))
      (fun v : JetKernelTreeFullSpace p (coefficientRgPretrimParameters Q) => v.val) := by
  obtain ⟨I, tag, F, hF, hVal⟩ := hK
  obtain ⟨B, hB, hBval⟩ :=
    item4_contractPaths_of_shellControl Q S T hd R hR hR₂ U θ ζ hθ hζ hsmall F hF tag
  let root (x : E) : KernelRoots p := ⟨I, fun i => (F i x).val, tag⟩
  let t : ContractIx I → Bool := ((root 0).contract g).initialR
  refine ⟨ContractIx I, t, B, hB, ?_⟩
  intro x hx
  change ((K x).contract (g.perturb dg (θ x))).map (JetKernel.normalize (ζ x)) = _
  rw [hVal x hx]
  change KernelRoots.mk (ContractIx I)
    (fun i => (((root x).contract (g.perturb dg (θ x))).term i).normalize (ζ x)) t = _
  exact congrArg (fun f => KernelRoots.mk (ContractIx I) f t) (funext fun i => (hBval x hx i).symm)

/-- The positive-shell successor preserves differentiable addressed lifts
on the same history ball. It takes the actual previous fixed trim, inserts
the three local addresses in old units, and converts the outgoing fields.
The divisor reserve is paid by the pretrim half-scale weight. -/
theorem Item4Pencil.positiveAddresses_hasDifferentiablePaths_of_previous
    {D : KernelChart} (P : Item4Pencil D) (Qin Q : JetKernelTreeNormParameters) {J k : ℕ}
    (hk : k < J) (hs : Q.s = infraredScale D.shell (k + 1))
    {c₁ cΓ d : ℝ} (hd : 0 < d)
    (S : JetKernelTreeShellControl (P.basePair (k + 1)) Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl (P.covarianceDirection (k + 1)) Q.κ Q.s (d * c₁) (d * cΓ))
    (R : ℝ) (hR : 1 ≤ R) (hR₂ : R ≤ Real.sqrt 2)
    (U : Set (Item4EndpointCoordinates D.p Qin J)) :
    let E := Item4EndpointCoordinates D.p Qin J
    let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
    let u (x : E) := P.history + (a x).history
    let ζ (x : E) := 1 + (u x (k + 1)).2
    let V (x : E) := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let g (x : E) := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
    let O (k : ℕ) (x : E) := D.pairedRootOut (V x) (u x) (g x) k
    (∀ x ∈ U, ζ x ≠ 0 ∧ ‖(ζ x)⁻¹‖ < R) →
    KernelRoots.HasDifferentiablePathsOn U (fun x => (O k x).map (D.rem (k + 1)))
      (fun v : JetKernelFiniteInputSpace D.p Q => v.val) →
    KernelRoots.HasDifferentiablePathsOn U (O (k + 1))
      (fun v : JetKernelTreeFullSpace D.p (coefficientRgPretrimParameters Q) => v.val) := by
  intro E a u ζ V g O hsmall hPrev
  let H (x : E) : Hist (k + 1) := fun i => u x i.val
  have hH : DifferentiableOn ℂ (fun x => H x (Fin.last (k + 1))) U :=
    (P.positiveHistory_differentiable (Q := Qin) hk).differentiableOn
  have hζ : DifferentiableOn ℂ ζ U := (differentiableOn_const (c := (1 : ℂ))).add hH.snd
  let θ (x : E) := (a x).1.covariance (k + 1)
  have hθ : DifferentiableOn ℂ θ U :=
    (P.covariance_differentiable (Q := Qin) (Nat.succ_le_of_lt hk)).differentiableOn
  let K (x : E) := (O k x).map (D.rem (k + 1))
  let F (x : E) := D.oldUnitRootInput (H x) ((K x).insert (D.oldLocal (H x)))
  have hF := item4_positive_oldUnitPaths Q k hs U H hH K hPrev
  obtain ⟨I, tag, B, hB, hBval⟩ :=
    item4_contractedPaths_of_shellControl Q S T hd R hR hR₂ U θ ζ hθ hζ hsmall F hF
  refine ⟨I, tag, B, hB, ?_⟩
  intro x hx
  change D.pairedRootOut (V x) (u x) (g x) (k + 1) = _
  rw [D.pairedRootOut_succ]
  change (D.rootInput (H x) ((K x).insert (D.oldLocal (H x)))).contract (g x (k + 1)) = _
  have hg : g x (k + 1) = rescalePairing ((P.basePair (k + 1)).perturb
    (P.covarianceDirection (k + 1)) (θ x)) (ζ x) := rfl
  rw [hg, D.rootInput_eq_oldUnitMap (H x) _ (hsmall x hx).1]
  change ((F x).map (JetKernel.normalize (ζ x))).contract
    (rescalePairing ((P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) (θ x)) (ζ x)) = _
  rw [KernelRoots.contract_map_rescalePairing _ _ _ (hsmall x hx).1]
  exact hBval x hx

end TiltedIsing.Impl.RG.Packet3
