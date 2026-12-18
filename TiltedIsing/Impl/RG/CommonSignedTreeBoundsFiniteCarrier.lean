-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows
import TiltedIsing.Impl.RG.JetKernelClassOperations

/-! # Carrier of the literal finite signed root -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Replace the internal cutoff of a field-bearing row by the union of
the relative seeds around its external positions. -/
@[expose] noncomputable def FiniteDatum.withInternalAt {n : ℕ}
    (d : FiniteDatum JetLeg (ℤ × ℤ) n) (F : LatticeWindow)
    (x : Fin n → ℤ × ℤ) : FiniteDatum JetLeg (ℤ × ℤ) n :=
  { d with window := F.internalAt x d.pairs }

private theorem withInternalAt_translate {n : ℕ} (d : FiniteDatum JetLeg (ℤ × ℤ) n)
    (F : LatticeWindow) (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    d.withInternalAt F (fun i => x i + t) = (d.withInternalAt F x).translateWindow t := by
  classical
  simp only [FiniteDatum.withInternalAt, FiniteDatum.translateWindow, internalAt_translate,
    Finset.map_eq_image]
  rfl

private theorem retainedRows_antisymmetric {n : ℕ} {I : Type*}
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (rows : Finset I)
    (d : I → FiniteDatum JetLeg (ℤ × ℤ) n) (F : LatticeWindow)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    finiteStep g rows (fun i => (d i).withInternalAt F (x ∘ π)) (a ∘ π) (x ∘ π) =
      (Equiv.Perm.sign π : ℂ) * finiteStep g rows (fun i => (d i).withInternalAt F x) a x := by
  simp only [FiniteDatum.withInternalAt, internalAt_perm, finiteStep_eq_cumulant]
  exact jetKernelOneStepAlternating_comp _ _ _ _

/-- The literal contribution of a finite family of rows is a genuine
degree sector. The input laws concern the child coefficients and the
primitive pairing, with the original exterior average. -/
noncomputable def retainedRowsKernel {p : Fin 2 → ℝ × ℝ} {n : ℕ} {I : Type*}
    (g : JetKernelOneStepPairingData p) (rows : Finset I)
    (d : I → FiniteDatum JetLeg (ℤ × ℤ) n) (F : LatticeWindow) (hn : n ≠ 0)
    (hcharge : ∀ i ∈ rows, ∀ k a x, (d i).input k a x ≠ 0 →
      ∑ j, jetKernelOneStepColorCharge (a j) = 0)
    (htranslate : ∀ i ∈ rows, ∀ k a x t,
      (d i).input k a (fun j => x j + t) =
        (d i).input k a x * renormalizedLatticeCharacter (jetWordMomentum p a) t) :
    JetKernel p := by
  let K := fun (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) =>
    finiteStep g.value rows (fun i => (d i).withInternalAt F x) a x
  have hs (a : Fin n → JetLeg)
      (h : ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)))
      (x : Fin n → ℤ × ℤ) : K a x = 0 := by
    have hc : ∑ j, jetKernelOneStepColorCharge (a j) ≠ 0 := by
      intro hc
      have hb := (jetKernelOneStep_balanced_iff_charge a).mpr hc
      obtain ⟨m, hm⟩ := infraredBalancedLabels_even _ hb
      exact h ⟨by omega, ⟨m, by omega⟩, hb⟩
    exact finiteStep_charge_support g.value rows (fun i => (d i).withInternalAt F x)
      jetKernelOneStepColorCharge g.color (fun i hi => hcharge i hi) a x hc
  have ht (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
      K a (fun j => x j + t) =
        K a x * renormalizedLatticeCharacter (jetWordMomentum p a) t := by
    let phase (l : JetLeg) :=
      renormalizedLatticeCharacter (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t
    have hphase (l m : JetLeg × (ℤ × ℤ)) (hlm : g.value l m ≠ 0) :
        phase l.1 * phase m.1 = 1 := by
      dsimp [phase]
      rw [← renormalizedLatticeCharacter_add_momentum, g.momentum l m hlm]
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    simp only [K, withInternalAt_translate, jetWordMomentum, renormalizedLatticeCharacter_sum]
    simpa only [phase] using finiteStep_translate g.value rows
      (fun i => (d i).withInternalAt F x)
      t phase (g.translate t) hphase
      (fun i hi k b y => by
        change (d i).input k b (fun j => y j + t) =
          (d i).input k b y * ∏ j, phase (b j)
        rw [htranslate i hi k b y t]
        simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase]
        rfl)
      a x
  exact JetKernel.oneStepSector p n K (retainedRows_antisymmetric _ _ _ _) hs ht

/-- Evaluation at the retained degree gives the literal signed contraction. -/
theorem retainedRowsKernel_value {p : Fin 2 → ℝ × ℝ} {n : ℕ} {I : Type*}
    (g : JetKernelOneStepPairingData p) (rows : Finset I)
    (d : I → FiniteDatum JetLeg (ℤ × ℤ) n) (F : LatticeWindow) (hn : n ≠ 0)
    (hcharge : ∀ i ∈ rows, ∀ k a x, (d i).input k a x ≠ 0 →
      ∑ j, jetKernelOneStepColorCharge (a j) = 0)
    (htranslate : ∀ i ∈ rows, ∀ k a x t,
      (d i).input k a (fun j => x j + t) =
        (d i).input k a x * renormalizedLatticeCharacter (jetWordMomentum p a) t)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (retainedRowsKernel g rows d F hn hcharge htranslate).value n a x =
      finiteStep g.value rows (fun i => (d i).withInternalAt F x) a x := by
  unfold retainedRowsKernel
  exact JetKernel.oneStepSector_value _ _ _ _ _ _ _ _

/-- The retained-row kernel contributes only at the specified degree. -/
theorem retainedRowsKernel_value_eq_zero_of_ne {p : Fin 2 → ℝ × ℝ} {n : ℕ} {I : Type*}
    (g : JetKernelOneStepPairingData p) (rows : Finset I)
    (d : I → FiniteDatum JetLeg (ℤ × ℤ) n) (F : LatticeWindow) (hn : n ≠ 0)
    (hcharge : ∀ i ∈ rows, ∀ k a x, (d i).input k a x ≠ 0 →
      ∑ j, jetKernelOneStepColorCharge (a j) = 0)
    (htranslate : ∀ i ∈ rows, ∀ k a x t,
      (d i).input k a (fun j => x j + t) =
        (d i).input k a x * renormalizedLatticeCharacter (jetWordMomentum p a) t)
    {m : ℕ} (hm : m ≠ n) (a : Fin m → JetLeg) (x : Fin m → ℤ × ℤ) :
    (retainedRowsKernel g rows d F hn hcharge htranslate).value m a x = 0 := by
  simp only [retainedRowsKernel, JetKernel.oneStepSector, dite_eq_right hm]

private noncomputable def colorDatum {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (hd : d.external = n)
    (U : SourceRGRawKernel) : FiniteDatum JetLeg (ℤ × ℤ) n :=
  cast (congrArg (FiniteDatum JetLeg (ℤ × ℤ)) hd) (FiniteDatum.ofColor d U ∅)

private theorem colorDatum_withInternalAt {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (hd : d.external = n)
    (U : SourceRGRawKernel) (F : LatticeWindow) (x : Fin n → ℤ × ℤ) :
    (colorDatum d hd U).withInternalAt F x = cast (congrArg (FiniteDatum JetLeg (ℤ × ℤ)) hd)
      (FiniteDatum.ofColor d U (F.internalAt x d.pairs)) := by
  subst n
  rfl

private theorem colorDatum_charge {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (hd : d.external = n)
    (i : Fin ((colorDatum d hd U.value).siblings + 1))
    (a : Fin (((colorDatum d hd U.value).family.words i).length) → JetLeg)
    (x : Fin (((colorDatum d hd U.value).family.words i).length) → ℤ × ℤ)
    (h : (colorDatum d hd U.value).input i a x ≠ 0) :
    ∑ j, jetKernelOneStepColorCharge (a j) = 0 := by
  classical
  subst n
  change (if d.mask i a then U.value _ a x else 0) ≠ 0 at h
  apply (jetKernelOneStep_balanced_iff_charge a).mp
  by_contra hb
  simp [U.support _ a (by tauto) x] at h

private theorem colorDatum_translate {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (hd : d.external = n)
    (i : Fin ((colorDatum d hd U.value).siblings + 1))
    (a : Fin (((colorDatum d hd U.value).family.words i).length) → JetLeg)
    (x : Fin (((colorDatum d hd U.value).family.words i).length) → ℤ × ℤ)
    (t : ℤ × ℤ) :
    (colorDatum d hd U.value).input i a (fun j => x j + t) =
      (colorDatum d hd U.value).input i a x *
        renormalizedLatticeCharacter (jetWordMomentum p a) t := by
  classical
  subst n
  change (if d.mask i a then U.value _ a (fun j => x j + t) else 0) =
    (if d.mask i a then U.value _ a x else 0) *
      renormalizedLatticeCharacter (jetWordMomentum p a) t
  split
  · exact U.translate _ a x t
  · exact (zero_mul _).symm

/-- The field output is a genuine kernel when its normalized input is
one. This keeps the exact finite contraction on the selected rows. -/
theorem Data.finiteLatticeStep_fields_eq_kernel_of_normalizedInput {E : Type}
    (D : Data E) (j : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (ζ : ℂ) (old endpoint : SourceRGRawKernel) (F : LatticeWindow) (U : JetKernel D.p)
    (hU : normalizedInput ζ old endpoint = U.value) :
    ∃ K : JetKernel D.p, K.value = (D.finiteLatticeStep j h ζ old endpoint F).fields := by
  classical
  let g := D.pairing j h
  let self (n : ℕ) (hn : n ≠ 0) := retainedRowsKernel g (F.self n)
    (fun d => colorDatum d.val.datum d.property U.value) F hn
    (fun d _ => colorDatum_charge U d.val.datum d.property)
    (fun d _ => colorDatum_translate U d.val.datum d.property)
  let branch (n : ℕ) (hn : n ≠ 0) := retainedRowsKernel g (F.branch n)
    (fun d => colorDatum d.2.val d.2.property U.value) F hn
    (fun d _ => colorDatum_charge U d.2.val d.2.property)
    (fun d _ => colorDatum_translate U d.2.val d.2.property)
  let K (n : ℕ) : JetKernel D.p := if hn : n = 0 then .zero D.p
    else (U.add (self n hn)).add (branch n hn)
  refine ⟨{ value := fun n => (K n).value n
            antisymmetric := fun n => (K n).antisymmetric n
            support := fun n => (K n).support n
            translate := fun n => (K n).translate n }, ?_⟩
  funext n a x
  cases n with
  | zero => simp [K, Data.finiteLatticeStep, JetKernel.zero]
  | succ n =>
    have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [K, dite_eq_right hn, JetKernel.add, self, branch, retainedRowsKernel_value,
      colorDatum_withInternalAt, Data.finiteLatticeStep, ite_eq_right hn, hU, g]

/-- The unprescribed finite observed symbol has a genuine spatial
representative before localization, with the external window left literal. -/
theorem observedStep_untrimmed_symbol_of_normalizedInput {E : Type}
    (D : Data E) {j : ℕ} (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (full kinetic endpoint : SourceRGRawKernel) (F : LatticeWindow)
    (P : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) (hP : PlaneClosed P) (u : ℂˣ)
    (U : JetKernel D.p)
    (hU : normalizedInput (1 + (h (Fin.last j)).2) (sourceRGRawSub full kinetic)
      endpoint = U.value) :
    ∃ K : JetKernel D.p, ∀ k a q,
      K.symbol k a q = (observedStep D h full kinetic endpoint F P u).1.symbol P (k + 1) a q := by
  obtain ⟨K, hK⟩ := D.finiteLatticeStep_fields_eq_kernel_of_normalizedInput j h
    (1 + (h (Fin.last j)).2) (sourceRGRawSub full kinetic) endpoint F U hU
  refine ⟨planeWindowMask hP K, fun k a q => (planeWindowMask_symbol hP K k a q).trans ?_⟩
  simp only [observedStep, LatticeOutput.symbol, hK]

end TiltedIsing.Impl.RG.Packet3
