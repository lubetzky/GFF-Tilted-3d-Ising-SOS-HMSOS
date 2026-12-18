-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingScaleTransport

/-! # Transport of signed receiving fibres across auxiliary shell data -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Output addresses depend on the incoming index, independently of the
quartic kernel and the covariance used at those addresses. -/
private theorem preparedOutputTerm_congr (R : KernelRoots chartCellFermi)
    {K L : JetKernel chartCellFermi} {g h : JetKernelOneStepPairingData chartCellFermi}
    (hK : K = L) (hg : g = h) (i : ContractIx (Unit ⊕ R.Ix)) :
    ((R.insert K).contract g).term i = ((R.insert L).contract h).term i := by
  subst L h
  rfl

private theorem preparedPacket_hasSum_transport {I : Type}
    (D E : InfraredShellData) {l : ℕ} (hl : 1 ≤ l)
    (d : ℕ) (q : Probe l (2 * (d + 1))) (F : I → JetKernel chartCellFermi) {B : ℂ}
    (H : HasSum (fun i => (F i).lowForm (2 * d) (preparedParentCellProbe E q)) B) :
    HasSum (fun i => (F i).lowForm (2 * d) (preparedParentCellProbe D q)) B :=
  H.congr_fun fun i => preparedParentCellProbe_lowForm_eq_of_positive D E (F i) hl d q

/-- The scalar packet test on one actual outgoing contraction address. -/
@[expose] noncomputable def preparedOutputFibreTest {j : ℕ}
    (D : InfraredShellData) (s : ShellHistory (j + 1)) (R : KernelRoots chartCellFermi)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1)))
    (i : ContractIx (Unit ⊕ R.Ix)) : ℂ :=
  let K := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
  (((R.insert K).contract g).term i).lowForm (2 * d) (preparedParentCellProbe D q)

private theorem preparedOutputFibreTest_eq {j : ℕ}
    (D E : InfraredShellData) (s : ShellHistory (j + 1)) (R : KernelRoots chartCellFermi)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1)))
    (i : ContractIx (Unit ⊕ R.Ix)) :
    preparedOutputFibreTest D s R d q i = preparedOutputFibreTest E s R d q i := by
  let K (T : InfraredShellData) :=
    preparedParentPrintedQuarticKernel T (j + 1) (s (Fin.last (j + 1))).1
  let g (T : InfraredShellData) : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate T).pair (preparedParentCellFiniteHistory s)
  change (((R.insert (K D)).contract (g D)).term i).lowForm (2 * d)
      (preparedParentCellProbe D q) =
    (((R.insert (K E)).contract (g E)).term i).lowForm (2 * d)
      (preparedParentCellProbe E q)
  have hK : K D = K E := preparedParentPrintedQuarticKernel_eq_of_positive D E
    (Nat.succ_pos j) _
  have hg : g D = g E := rfl
  exact (congrArg (fun K : JetKernel chartCellFermi =>
    K.lowForm (2 * d) (preparedParentCellProbe D q)) (preparedOutputTerm_congr R hK hg i)).trans
    (preparedParentCellProbe_lowForm_eq_of_positive D E _ (Nat.succ_pos (j + 1)) d q)

private theorem preparedOutputFibre_hasSum_transport {j d : ℕ}
    (D E : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (R : KernelRoots chartCellFermi) (q : Probe (j + 2) (2 * (d + 1)))
    (τ : GN (j + 1) d) (I : Type) (f : I → ContractIx (Unit ⊕ R.Ix))
    (H : HasSum (fun i => preparedOutputFibreTest E s R d q (f i))
      (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre E a j s d q τ)) :
    HasSum (fun i => preparedOutputFibreTest D s R d q (f i))
      (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a j s d q τ) := by
  have hF := (preparedParentSampledForestFibre_eq E a j s hz d q τ).trans
    (preparedParentSampledForestFibre_eq D a j s hz d q τ).symm
  exact congrArg (printedPreparedFibreFactor (2 * (d + 1)) * ·) hF ▸
    H.congr_fun (fun i => preparedOutputFibreTest_eq D E s R d q (f i))

/-- An outgoing printed fibre in chart packet units. -/
@[expose] noncomputable def preparedOutputFibreTestLimit {j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d) : ℂ :=
  printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a j s d q τ

private def preparedFibreAt (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ)
    (j : ℕ) (R : KernelRoots chartCellFermi) : Prop :=
  let s : ShellHistory (j + 1) := fun i => (w i, z i)
  ∃ (child : R.Ix → ShellTree j) (tree : ContractIx (Unit ⊕ R.Ix) → Unit ⊕ ShellTree (j + 1)),
    (∀ (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) (τ : ShellTree j),
      let past : ShellHistory j := fun i => (w i, z i)
      HasSum
        (fun i : {i : R.Ix // child i = τ} =>
          (R.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
          ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a j past 0 p).flatMap (prepareWord (z (j + 1)))) d γ))) ∧
    ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d),
      let tag : Unit ⊕ ShellTree (j + 1) :=
        match τ with
        | .inl _ => .inl ()
        | .inr t => .inr t
      HasSum (fun i : {i // tree i = tag} => preparedOutputFibreTest D s R d q i.val)
        (preparedOutputFibreTestLimit D a s q τ)

private theorem printedPreparedFibreTransport_iff (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (R : ℕ → KernelRoots chartCellFermi) :
    PrintedPreparedFibreTransport D a w z R ↔ ∀ j, preparedFibreAt D a w z j (R j) := Iff.rfl

private theorem preparedFibreAt_transport (D E : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (j : ℕ) (hz : ‖(z (j + 1) : ℂ)‖ < 1)
    (R : KernelRoots chartCellFermi)
    (H : preparedFibreAt E a w z j R) : preparedFibreAt D a w z j R := by
  obtain ⟨child, tree, hchild, hout⟩ := H
  refine ⟨child, tree, ?_, ?_⟩
  · intro d q τ
    exact preparedPacket_hasSum_transport D E (Nat.succ_pos j) d q _ (hchild d q τ)
  · intro d q τ tag
    let s : ShellHistory (j + 1) := fun i => (w i, z i)
    exact preparedOutputFibre_hasSum_transport D E a s hz R q τ
      {i // tree i = tag} Subtype.val (hout d q τ)

/-- A signed receiving comparison on one auxiliary datum transports to
every other datum for the same occurrence family and guarded history. -/
theorem printedPreparedFibreTransport_of_auxiliaryDatum (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (hz : ∀ j, ‖(z (j + 1) : ℂ)‖ < 1)
    (R : ℕ → KernelRoots chartCellFermi)
    (H : PrintedPreparedFibreTransport E a w z R) :
    PrintedPreparedFibreTransport D a w z R :=
  (printedPreparedFibreTransport_iff D a w z R).mpr fun j =>
    preparedFibreAt_transport D E a w z j (hz j) (R j)
      ((printedPreparedFibreTransport_iff E a w z R).mp H j)

/-- In the actual recursive family, the comparison on a fixed auxiliary
datum suffices at every receiver, including every resized cutoff. -/
theorem printedPreparedInheritedFibreTransport_of_auxiliaryDatum (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (hz : ∀ j, ‖(z (j + 1) : ℂ)‖ < 1)
    (H : PrintedPreparedFibreTransport E a w z
      (printedPreparedInheritedRoots E w z (printedPreparedShellOneSeed E a (z 1))
        (printedPreparedReceivingRepresentative E))) :
    PrintedPreparedFibreTransport D a w z
      (printedPreparedInheritedRoots D w z (printedPreparedShellOneSeed D a (z 1))
        (printedPreparedReceivingRepresentative D)) := by
  rw [funext (printedPreparedInheritedRoots_eq D E a w z)]
  exact printedPreparedFibreTransport_of_auxiliaryDatum D E a w z hz _ H

private theorem preparedOutputFibreTest_map_congr {j d : ℕ}
    (D : InfraredShellData) (s : ShellHistory (j + 1))
    (R : KernelRoots chartCellFermi) {f g : JetKernel chartCellFermi → JetKernel chartCellFermi}
    (h : f = g) (q : Probe (j + 2) (2 * (d + 1))) (i : ContractIx (Unit ⊕ R.Ix)) :
    preparedOutputFibreTest D s (R.map f) d q i =
      preparedOutputFibreTest D s (R.map g) d q i := by
  subst g
  rfl

/-- The tested shell-one output fibre at one bare endpoint and one
degree. Its index is the native contraction address of the seed. -/
@[expose] def PrintedPreparedShellOneInheritedUnaryFibreAt (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (d : ℕ) (q : Probe 2 (2 * (d + 1))) : Prop :=
  let R := printedPreparedShellOneSeed D a z
  let τ : ShellTree 0 := ⟨0, fun _ => e⟩
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let I := {i : ContractIx (Unit ⊕ R.Ix) //
    printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)}
  HasSum (fun i : I => preparedOutputFibreTest D s R d q i.val)
    (preparedOutputFibreTestLimit (j := 0) (d := d) D a s q (.inr (.inl τ)))

private theorem preparedShellOneSeed_outputTest_eq (D E : InfraredShellData)
    (a z : ℝ) (s : ShellHistory 1) (d : ℕ) (q : Probe 2 (2 * (d + 1)))
    (i : ContractIx (Unit ⊕ ContractIx BareEndpoint)) :
    preparedOutputFibreTest (j := 0) D s (printedPreparedShellOneSeed D a z) d q i =
      preparedOutputFibreTest (j := 0) E s (printedPreparedShellOneSeed E a z) d q i := by
  let R := printedPreparedTopOutput E a
  let f (A : InfraredShellData) (K : JetKernel chartCellFermi) :=
    printedPreparedReceivingRepresentative A 1 (K.normalize (1 + (z : ℂ)))
  have hf : f D = f E := funext fun K =>
    printedPreparedReceivingRepresentative_eq_of_positive D E le_rfl _
  have he : preparedOutputFibreTest (j := 0) D s (R.map (f D)) d q i =
      preparedOutputFibreTest (j := 0) D s (R.map (f E)) d q i :=
    preparedOutputFibreTest_map_congr (j := 0) (d := d) D s R hf q i
  exact he.trans (preparedOutputFibreTest_eq (j := 0) D E s (R.map (f E)) d q i)

private theorem preparedShellOneSeed_outputHasSum_transport (D E : InfraredShellData)
    (a z : ℝ) (s : ShellHistory 1) (hz : ‖((s (Fin.last 1)).2 : ℂ)‖ < 1)
    (d : ℕ) (q : Probe 2 (2 * (d + 1))) (T : GN 1 d)
    (I : Type) (f : I → ContractIx (Unit ⊕ ContractIx BareEndpoint))
    (H : HasSum (fun i => preparedOutputFibreTest (j := 0) E s
      (printedPreparedShellOneSeed E a z) d q (f i)) (preparedOutputFibreTestLimit (j := 0) E a s q T)) :
    HasSum (fun i => preparedOutputFibreTest (j := 0) D s
      (printedPreparedShellOneSeed D a z) d q (f i)) (preparedOutputFibreTestLimit (j := 0) D a s q T) := by
  have hF := (preparedParentSampledForestFibre_eq E a 0 s hz d q T).trans
    (preparedParentSampledForestFibre_eq D a 0 s hz d q T).symm
  have hLimit : preparedOutputFibreTestLimit (j := 0) (d := d) E a s q T =
      preparedOutputFibreTestLimit (j := 0) (d := d) D a s q T :=
    congrArg (printedPreparedFibreFactor (2 * (d + 1)) * ·) hF
  let F (i : I) := preparedOutputFibreTest (j := 0) D s (printedPreparedShellOneSeed D a z) d q (f i)
  have hD : HasSum F (preparedOutputFibreTestLimit (j := 0) (d := d) E a s q T) :=
    H.congr_fun (fun i => preparedShellOneSeed_outputTest_eq D E a z s d q (f i))
  exact Eq.mp (congrArg (HasSum F) hLimit) hD

private theorem preparedShellOneInheritedUnaryFibreAt_transport (D E : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 96) (e : BareEndpoint) (d : ℕ) (q : Probe 2 (2 * (d + 1)))
    (H : PrintedPreparedShellOneInheritedUnaryFibreAt E a w z e d q) :
    PrintedPreparedShellOneInheritedUnaryFibreAt D a w z e d q := by
  let τ : ShellTree 0 := ⟨0, fun _ => e⟩
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let I := {i : ContractIx (Unit ⊕ ContractIx BareEndpoint) //
    printedPreparedOutputTree (printedPreparedShellOneTree E a z) i = .inr (.inl τ)}
  let T : GN 1 d := .inr (.inl τ)
  have hz' : ‖((s (Fin.last 1)).2 : ℂ)‖ < 1 := by
    change ‖(z : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  change HasSum (fun i : I => preparedOutputFibreTest (j := 0) E s
    (printedPreparedShellOneSeed E a z) d q i.val) (preparedOutputFibreTestLimit (j := 0) (d := d) E a s q T) at H
  let P (child : ContractIx BareEndpoint → ShellTree 0) : Prop :=
    HasSum (fun i : {i : ContractIx (Unit ⊕ ContractIx BareEndpoint) //
        printedPreparedOutputTree child i = .inr (.inl τ)} =>
      preparedOutputFibreTest (j := 0) D s (printedPreparedShellOneSeed D a z) d q i.val)
      (preparedOutputFibreTestLimit (j := 0) (d := d) D a s q T)
  have hE : P (printedPreparedShellOneTree E a z) :=
    preparedShellOneSeed_outputHasSum_transport D E a z s hz' d q T I Subtype.val H
  have he : (printedPreparedShellOneTree D a z : ContractIx BareEndpoint → ShellTree 0) =
      printedPreparedShellOneTree E a z := by
    funext i
    rcases i with e | ⟨k, e⟩ | ⟨k, c, u⟩ <;> rfl
  change P (printedPreparedShellOneTree D a z)
  exact Eq.mpr (congrArg P he) hE

/-- The full shell-one inherited unary fibre has one bare radius for
all auxiliary shell data. In particular it applies at every positive
resize of a fixed native chart. -/
theorem printedPreparedShellOneInheritedUnary_output_hasSum_uniform (E : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (D : InfraredShellData) (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ) (q : Probe 2 (2 * (d + 1))),
        PrintedPreparedShellOneInheritedUnaryFibreAt D a w z e d q := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOneInheritedUnary_output_hasSum E
  refine ⟨r, hr, ?_⟩
  intro D a w z ha hz e d q
  exact preparedShellOneInheritedUnaryFibreAt_transport D E a w z hz e d q
    (H a w z ha hz e d q)

end TiltedIsing.Impl.Reference.GMT17Printed
