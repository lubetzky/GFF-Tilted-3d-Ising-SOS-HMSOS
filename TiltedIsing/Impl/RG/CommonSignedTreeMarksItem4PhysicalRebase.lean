-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Transport
import Mathlib.Tactic

/-! # Rebasing the item-4 action on two physical prefixes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The primitive pairing used for a physical item-4 variation. At shell
zero the incoming field change is absent. At positive shells this is the
actual old-unit pairing, evaluated on the entire supplied prefix. -/
@[expose] noncomputable def KernelChart.physicalItem4Pair (D : KernelChart)
    (h : ℕ → JetFlowLocalVector × ℂ) : ℕ → JetKernelOneStepPairingData D.p
  | 0 => D.pair (j := 0) (fun i => h i.val)
  | k + 1 => D.oldUnitPair (j := k + 1) (fun i => h i.val)

/-- The actual change of the primitive pairing between two prefixes.
It is recomputed at the points being compared. -/
@[expose] noncomputable def KernelChart.physicalItem4Secant (D : KernelChart)
    (h u : ℕ → JetFlowLocalVector × ℂ) (k : ℕ) : JetKernelOneStepPairingData D.p :=
  (D.physicalItem4Pair u k).perturb (D.physicalItem4Pair h k) (-1)

private theorem item4_perturb_secant {p : Fin 2 → ℝ × ℝ}
    (g g' : JetKernelOneStepPairingData p) :
    g.perturb (g'.perturb g (-1)) 1 = g' := by
  have he : (g.perturb (g'.perturb g (-1)) 1).value = g'.value := by
    funext l m
    change g.value l m + 1 * (g'.value l m + (-1) * g.value l m) = g'.value l m
    ring
  generalize g.perturb (g'.perturb g (-1)) 1 = q at he ⊢
  cases q
  cases g'
  cases he
  rfl

/-- With its centre at an arbitrary prefix, the secant pencil at unit
amplitude uses the actual pairing of the other prefix. The factor
`1 + z` comes from that other prefix's incoming fields. -/
theorem KernelChart.item4Pair_eq_at_secant (D : KernelChart)
    (h u : ℕ → JetFlowLocalVector × ℂ) (k : ℕ) (a : ℕ → ℂ) (ha : a k = 1)
    (hu : 1 + (u k).2 ≠ 0) :
    D.item4Pair h u (D.physicalItem4Secant h u) a k =
      D.pair (j := k) (fun i => u i.val) := by
  cases k with
  | zero =>
    simp only [KernelChart.item4Pair, KernelChart.physicalItem4Secant,
      KernelChart.physicalItem4Pair, ha]
    exact item4_perturb_secant _ _
  | succ k =>
    simp only [KernelChart.item4Pair, KernelChart.physicalItem4Secant,
      KernelChart.physicalItem4Pair, ha, item4_perturb_secant]
    exact D.rescale_oldUnitPair (j := k+1) (fun i => u i.val) hu

private theorem item4_pairedAction_eq_of_physicalPair (D : KernelChart)
    (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ)
    (hg : ∀ k ≤ J, g k = D.pair (j := k) (fun i => u i.val)) :
    D.item4PairedAction V u g J =
      D.step (j := J) (fun i => u i.val) (D.prescribed V u J) := by
  induction J with
  | zero =>
    apply JetKernel.ext_value
    change sourceRGRawGaussianStep (g 0) (D.input (j := 0) (fun i => u i.val) V).value = _
    rw [hg 0 le_rfl, D.step_value]
    rfl
  | succ J ih =>
    rw [KernelChart.item4PairedAction, ih (fun k hk => hg k (hk.trans (Nat.le_succ J)))]
    apply JetKernel.ext_value
    let H : Hist (J+1) := fun i => u i.val
    change sourceRGRawGaussianStep (g (J+1))
      (D.input H (D.next H (D.step (j := J) (fun i => u i.val) (D.prescribed V u J)))).value = _
    rw [hg (J+1) le_rfl, D.step_value]
    rfl

/-- Exact value comparison for the production action at a moving prefix
and its rebased secant. Both prefixes use the physical nonlinear
covariance at their own histories (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem KernelChart.item4PhysicalAction_eq_at_secant (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (J : ℕ) (x : Item4Coordinates J)
    (hu : ∀ k ≤ J, 1 + ((h + x.history) k).2 ≠ 0) :
    let u := h + x.history
    let a : Item4Coordinates J := ((x.1.1, fun _ => 1), x.2)
    let V' := V.add (K.smul x.1.1)
    D.item4Action V K h (D.physicalItem4Secant h u) J a =
      D.step (j := J) (fun i => u i.val) (D.prescribed V' u J)
    := by
  intro u a V'
  change D.item4PairedAction V' u (D.item4Pair h u (D.physicalItem4Secant h u) a.1.covariance) J = _
  refine item4_pairedAction_eq_of_physicalPair D V' u _ J (fun k hk => ?_)
  apply D.item4Pair_eq_at_secant h u k _ ?_ (hu k hk)
  simp only [a, PrimitivePencilCoordinates.covariance, dite_eq_left (Nat.lt_succ_of_le hk)]

/-- The transported production pencil agrees at the physical secant endpoint.
The chart in this equality is rebased at the supplied prefix `h`. -/
theorem KernelChart.item4PhysicalAction_eq_rebasedSecant (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (J : ℕ) (x : Item4Coordinates J)
    (hu : ∀ k ≤ J, 1 + ((h + x.history) k).2 ≠ 0) :
    let u := h + x.history
    let a : Item4Coordinates J := ((x.1.1, fun _ => 1), x.2)
    let V' := V.add (K.smul x.1.1)
    (D.item4Rebase h).primitivePencilAction V K u (D.physicalItem4Secant h u)
      a.1.1 a.1.covariance J =
      D.step (j := J) (fun i => u i.val) (D.prescribed V' u J) := by
  intro u a V'
  have ha : a.history = x.history := rfl
  have ht := D.item4Action_eq_rebased V K h (D.physicalItem4Secant h u) J a
    (fun k hk => by rw [ha]; exact hu k hk)
  change D.item4Action V K h (D.physicalItem4Secant h u) J a =
    (D.item4Rebase h).primitivePencilAction V K (h + a.history) (D.physicalItem4Secant h u)
      a.1.1 a.1.covariance J at ht
  rw [ha] at ht
  exact ht.symm.trans (D.item4PhysicalAction_eq_at_secant V K h J x hu)

/-- Interpolate along the error of an affine old-unit tangent, holding the
moved history fixed. Convert both the tangent and the correction to the
incoming field units of that history. Shell zero has no field conversion. -/
@[expose] noncomputable def KernelChart.physicalItem4CorrectionPair (D : KernelChart)
    (h u : ℕ → JetFlowLocalVector × ℂ) (dg : ℕ → JetKernelOneStepPairingData D.p)
    (a : ℕ → ℂ) (b : ℂ) (k : ℕ) : JetKernelOneStepPairingData D.p :=
  let tangent := (D.physicalItem4Pair h k).perturb (dg k) (a k)
  let error := (D.physicalItem4Pair u k).perturb tangent (-1)
  let q := tangent.perturb error b
  match k with
  | 0 => q
  | k + 1 => rescalePairing q (1 + (u (k + 1)).2)

private theorem item4_perturb_zero_amplitude {p : Fin 2 → ℝ × ℝ}
    (g g' : JetKernelOneStepPairingData p) : g.perturb g' 0 = g := by
  have he : (g.perturb g' 0).value = g.value := by
    funext l m
    change g.value l m + 0 * g'.value l m = g.value l m
    rw [zero_mul, add_zero]
  generalize g.perturb g' 0 = q at he ⊢
  cases q
  cases g
  cases he
  rfl

/-- The correction pencil connects the affine tangent and actual nonlinear
production actions at one and the same moved endpoint and history. -/
theorem KernelChart.item4Action_eq_at_fixedHistoryCorrection (D : KernelChart)
    (V : JetKernel D.p) (h u : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (a : ℕ → ℂ) (J : ℕ)
    (hu : ∀ k ≤ J, 1 + (u k).2 ≠ 0) :
    let F := D.physicalItem4CorrectionPair h u dg a
    D.item4PairedAction V u (F 0) J = D.item4PairedAction V u (D.item4Pair h u dg a) J ∧
    D.item4PairedAction V u (F 1) J =
      D.step (j := J) (fun i => u i.val) (D.prescribed V u J) := by
  intro F
  have h0 : F 0 = D.item4Pair h u dg a := by
    funext k
    cases k with
    | zero =>
      simp only [F, KernelChart.physicalItem4CorrectionPair, KernelChart.item4Pair,
        KernelChart.physicalItem4Pair, item4_perturb_zero_amplitude]
    | succ k =>
      simp only [F, KernelChart.physicalItem4CorrectionPair, KernelChart.item4Pair,
        KernelChart.physicalItem4Pair, item4_perturb_zero_amplitude]
  refine ⟨congrArg (fun g => D.item4PairedAction V u g J) h0, ?_⟩
  apply item4_pairedAction_eq_of_physicalPair
  intro k hk
  cases k with
  | zero =>
    simp only [F, KernelChart.physicalItem4CorrectionPair, KernelChart.physicalItem4Pair,
      item4_perturb_secant]
  | succ k =>
    simp only [F, KernelChart.physicalItem4CorrectionPair, KernelChart.physicalItem4Pair,
      item4_perturb_secant]
    exact D.rescale_oldUnitPair (fun i => u i.val) (hu (k + 1) hk)

end TiltedIsing.Impl.RG.Packet3
