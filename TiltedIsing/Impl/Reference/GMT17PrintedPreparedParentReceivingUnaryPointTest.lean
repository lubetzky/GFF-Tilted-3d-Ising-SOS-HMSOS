-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPointTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPointTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedOccurrenceRow
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSampledSlots
import Mathlib.Tactic

/-! # Resolve all sampled positions of one inherited unary word -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem unaryPointPacket_repack {m n : ℕ} (f : Fin (m + m + n) → ℂ)
    (a : ℂ) (p : Fin n → ℂ) :
    (∏ i, f i) * a * (∏ i, p i) =
      ((∏ i : Fin m, f (Fin.castAdd n (Fin.castAdd m i))) *
        ∏ i : Fin m, f (Fin.castAdd n (Fin.natAdd m i))) * a *
        ∏ i, f (Fin.natAdd (m + m) i) * p i := by
  conv_lhs => rw [Fin.prod_univ_add (a := m + m), Fin.prod_univ_add (a := m)]
  rw [Finset.prod_mul_distrib]
  ring

private theorem hasSum_unaryPointPacket_repack {X : Type*} {m n : ℕ}
    (f : Fin (m + m + n) → X → ℂ) (a : ((Fin m → X) × (Fin m → X)) → ℂ)
    (p : Fin n → X → ℂ) (v : ℂ)
    (H : HasSum (fun u : ((Fin m → X) × (Fin m → X)) × (Fin n → X) =>
      (((∏ i : Fin m, f (Fin.castAdd n (Fin.castAdd m i)) (u.1.1 i)) *
        ∏ i : Fin m, f (Fin.castAdd n (Fin.natAdd m i)) (u.1.2 i)) * a u.1) *
        ∏ i, f (Fin.natAdd (m + m) i) (u.2 i) * p i (u.2 i)) v) :
    HasSum (fun x : Fin (m + m + n) → X =>
      (∏ i, f i (x i)) *
        a (fun i => x (Fin.castAdd n (Fin.castAdd m i)), fun i => x (Fin.castAdd n (Fin.natAdd m i))) *
        ∏ i, p i (x (Fin.natAdd (m + m) i))) v := by
  let E := splitOccurrencePositions m n X
  refine ((E.hasSum_iff).mpr H).congr_fun fun x => ?_
  exact unaryPointPacket_repack (fun i => f i (x i)) _ _

private theorem unarySampledFast_hasSum_det {m j : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (α β : Fin m → Fin 4) (F G : Fin m → PlaneField)
    (hα : ∀ i, (α i).val % 2 = 0) (hβ : ∀ i, (β i).val % 2 = 1) :
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let X := Fin 2 → ℤ
    HasSum (fun u : (Fin m → X) × (Fin m → X) =>
      (((∏ i, preparedParentSampledFastField D j (α i) (F i) (u.1 i)) *
        ∏ i, preparedParentSampledFastField D j (β i) (G i) (u.2 i)) *
        (Matrix.of fun i k => g ((α i, JetMultiIndex.zero), (u.1 i 0, u.1 i 1))
          ((β k, JetMultiIndex.zero), (u.2 k 0, u.2 k 1))).det))
      (Matrix.of fun i k => preparedParentSampledFastEntry D h (α i) (β k) (F i) (G k)).det := by
  intro g X
  have hh := preparedParentSampledReplica_hasSum D hj h hz (fun _ => (0 : Fin 1)) (fun _ => 0)
    α β F G hα hβ
  simp only [unaryReplica_eq_det] at hh
  exact hh

/-- At one original unary word, summing its sampled chart positions
returns the directed determinant of the original charge components and
the restored retained packets. Repeated physical sites remain distinct
occurrences throughout the determinant. -/
theorem printedPreparedUnarySampledPositionTest_hasSum_onProbe {m n j l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) 
    (hjl : j ≤ l) (q : Probe l n)
    (α : Fin (m + m + n) → Fin 4) (F : Fin (m + m + n) → PlaneField)
    (hb : ∀ i : Fin m, (α (Fin.castAdd n (Fin.castAdd m i))).val % 2 = 0)
    (hw : ∀ i : Fin m, (α (Fin.castAdd n (Fin.natAdd m i))).val % 2 = 1) :
    let b (i : Fin m) := Fin.castAdd n (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd n (Fin.natAdd m i)
    let r (i : Fin n) := Fin.natAdd (m + m) i
    let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      preparedParentSampledFastEntry D h (α (b i)) (α (w k)) (F (b i)) (F (w k))
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let φ := preparedParentCellProbe D q
    HasSum (fun x : Fin (m + m + n) → Fin 2 → ℤ =>
      (∏ i, preparedParentSampledFastField D j (α i) (F i) (x i)) *
        (Matrix.of fun i k => g ((α (b i), JetMultiIndex.zero), (x (b i) 0, x (b i) 1))
          ((α (w k), JetMultiIndex.zero), (x (w k) 0, x (w k) 1))).det *
        ∏ i, φ.jetValue i (α (r i), JetMultiIndex.zero) (x (r i) 0, x (r i) 1))
      (L.det * ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (r i)) (F (r i)))) := by
  intro b w r L g φ
  let X := Fin 2 → ℤ
  let f (i : Fin (m + m + n)) := preparedParentSampledFastField D j (α i) (F i)
  let a (u : (Fin m → X) × (Fin m → X)) :=
    (Matrix.of fun i k => g ((α (b i), JetMultiIndex.zero), (u.1 i 0, u.1 i 1))
      ((α (w k), JetMultiIndex.zero), (u.2 k 0, u.2 k 1))).det
  let p (i : Fin n) (u : X) := φ.jetValue i (α (r i), JetMultiIndex.zero) (u 0, u 1)
  let fast (u : (Fin m → X) × (Fin m → X)) :=
    ((∏ i, f (b i) (u.1 i)) * ∏ i, f (w i) (u.2 i)) * a u
  let slow (i : Fin n) := preparedParentSampledRetainedComponentValue D j q i (α (r i)) (F (r i)) 0 0
  have hfast : HasSum fast L.det :=
    unarySampledFast_hasSum_det D hj h hz (α ∘ b) (α ∘ w) (F ∘ b) (F ∘ w) hb hw
  have hslow (i : Fin n) : HasSum (slow i)
      (preparedParentRestoredCellFieldTest D q 0 i (preparedParentChargeComponent (α (r i)) (F (r i)))) := by
    have H := preparedParentRetainedComponent_hasSum_of_radius_le D j
      ((antitone_nat_of_succ_le (preparedParent_samplingRadius_succ_le D)) hjl) q i (α (r i)) (F (r i)) 0 0
    change HasSum (slow i) (preparedParentRestoredCellFieldTest D q
      (preparedParentCellAnchorEquiv (0, 0)) i (preparedParentChargeComponent (α (r i)) (F (r i)))) at H
    rwa [preparedParentCellAnchor_zero] at H
  have hp (i : Fin n) (u : X) : slow i u = f (r i) u * p i u :=
    sampledRetainedAtZero_eq_fastField_mul_packet D j q i (α (r i)) (F (r i)) u
  have H := hasSum_fast_mul_retained fast slow L.det _ hfast hslow
  simp only [hp] at H
  exact hasSum_unaryPointPacket_repack f a p _ H

/-- At one original unary word, summing its sampled chart positions
returns the directed determinant of the original charge components and
the restored retained packets. Repeated physical sites remain distinct
occurrences throughout the determinant. -/
theorem printedPreparedUnarySampledPositionTest_hasSum {m n j : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (q : Probe (j + 1) n)
    (α : Fin (m + m + n) → Fin 4) (F : Fin (m + m + n) → PlaneField)
    (hb : ∀ i : Fin m, (α (Fin.castAdd n (Fin.castAdd m i))).val % 2 = 0)
    (hw : ∀ i : Fin m, (α (Fin.castAdd n (Fin.natAdd m i))).val % 2 = 1) :
    let b (i : Fin m) := Fin.castAdd n (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd n (Fin.natAdd m i)
    let r (i : Fin n) := Fin.natAdd (m + m) i
    let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      preparedParentSampledFastEntry D h (α (b i)) (α (w k)) (F (b i)) (F (w k))
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let φ := preparedParentCellProbe D q
    HasSum (fun x : Fin (m + m + n) → Fin 2 → ℤ =>
      (∏ i, preparedParentSampledFastField D j (α i) (F i) (x i)) *
        (Matrix.of fun i k => g ((α (b i), JetMultiIndex.zero), (x (b i) 0, x (b i) 1))
          ((α (w k), JetMultiIndex.zero), (x (w k) 0, x (w k) 1))).det *
        ∏ i, φ.jetValue i (α (r i), JetMultiIndex.zero) (x (r i) 0, x (r i) 1))
      (L.det * ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (r i)) (F (r i)))) := by
  exact printedPreparedUnarySampledPositionTest_hasSum_onProbe D hj h hz (Nat.le_succ j) q α F hb hw

private theorem unaryPointTest_mul_order (a b c d : ℂ) :
    (b * d) * (c * a) = c * (a * b * d) := by ring

/-- Resolve the inner chart-position sum of one original placement
and one signed input order. The fast entries see the translated original
legs, and the retained packets evaluate those same translated legs. -/
theorem printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_onProbe {m d j l : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (hjl : j + 1 ≤ l) (q : Probe l (d + 1))
    (leg : Fin (m + m + (d + 1)) → Leg)
    (α : Fin (m + m + (d + 1)) → Fin 4)
    (π : Equiv.Perm (Fin (m + m + (d + 1)))) (c : ℂ) (t : Position)
    (hb : ∀ i : Fin m, (α (Fin.castAdd (d + 1) (Fin.castAdd m i))).val % 2 = 0)
    (hw : ∀ i : Fin m, (α (Fin.castAdd (d + 1) (Fin.natAdd m i))).val % 2 = 1) :
    let N := d + 1
    let b (i : Fin m) := Fin.castAdd N (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd N (Fin.natAdd m i)
    let r (i : Fin N) := Fin.natAdd (m + m) i
    let F (i : Fin (m + m + N)) := printedFieldTranslate t (planeFieldAt (leg (π i)))
    let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      preparedParentSampledFastEntry D h (α (b i)) (α (w k)) (F (b i)) (F (w k))
    HasSum (fun x : Fin (m + m + N) → Position =>
      printedPreparedUnarySampledPositionTest D h α b w r q x *
        printedPreparedUnpinnedPointRow D (j + 1) leg (α ∘ π.symm) c t (x ∘ π.symm))
      (c * (L.det * ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (r i)) (F (r i))))) := by
  intro N b w r F L
  have H := (printedPreparedUnarySampledPositionTest_hasSum_onProbe D (Nat.succ_pos j) h hz
    hjl q α F hb hw).mul_left c
  let E := Equiv.arrowCongr' (Equiv.refl (Fin (m + m + N))) (finTwoArrowEquiv ℤ).symm
  have H' := (E.hasSum_iff).mpr H
  refine H'.congr_fun fun x => ?_
  let f (i : Fin (m + m + N)) :=
    preparedParentSampledFastField D (j + 1) (α i) (F i) ![(x i).1, (x i).2]
  have hf : printedPreparedUnpinnedPointRow D (j + 1) leg (α ∘ π.symm) c t (x ∘ π.symm) =
      c * ∏ i, f i := by
    unfold printedPreparedUnpinnedPointRow
    congr 1
    calc
      _ = ∏ i, f (π.symm i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [f, F, Function.comp_apply, Equiv.apply_symm_apply]
      _ = _ := Equiv.prod_comp π.symm f
  rw [hf]
  unfold printedPreparedUnarySampledPositionTest
  change (_ * _) * (c * ∏ i, f i) = c * ((∏ i, f i) * _ * _)
  exact unaryPointTest_mul_order _ _ _ _

/-- Resolve the inner chart-position sum of one original placement
and one signed input order. The fast entries see the translated original
legs, and the retained packets evaluate those same translated legs. -/
theorem printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint {m d j : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (q : Probe (j + 2) (d + 1))
    (leg : Fin (m + m + (d + 1)) → Leg)
    (α : Fin (m + m + (d + 1)) → Fin 4)
    (π : Equiv.Perm (Fin (m + m + (d + 1)))) (c : ℂ) (t : Position)
    (hb : ∀ i : Fin m, (α (Fin.castAdd (d + 1) (Fin.castAdd m i))).val % 2 = 0)
    (hw : ∀ i : Fin m, (α (Fin.castAdd (d + 1) (Fin.natAdd m i))).val % 2 = 1) :
    let N := d + 1
    let b (i : Fin m) := Fin.castAdd N (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd N (Fin.natAdd m i)
    let r (i : Fin N) := Fin.natAdd (m + m) i
    let F (i : Fin (m + m + N)) := printedFieldTranslate t (planeFieldAt (leg (π i)))
    let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      preparedParentSampledFastEntry D h (α (b i)) (α (w k)) (F (b i)) (F (w k))
    HasSum (fun x : Fin (m + m + N) → Position =>
      printedPreparedUnarySampledPositionTest D h α b w r q x *
        printedPreparedUnpinnedPointRow D (j + 1) leg (α ∘ π.symm) c t (x ∘ π.symm))
      (c * (L.det * ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (r i)) (F (r i))))) := by
  exact printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_onProbe D h hz (by omega) q leg α π c t hb hw

/-- Transport the packed unary-word readout to the incoming degree carried
by an original point. -/
theorem printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_of_degree_onProbe {m d j n l : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (hjl : j + 1 ≤ l) (q : Probe l (d + 1))
    (hn : m + m + (d + 1) = n + 1)
    (leg : Fin (n + 1) → Leg) (α : Fin (n + 1) → Fin 4)
    (π : Equiv.Perm (Fin (n + 1))) (c : ℂ) (t : Position)
    (hb : ∀ i : Fin m, (α (Fin.cast hn (Fin.castAdd (d + 1) (Fin.castAdd m i)))).val % 2 = 0)
    (hw : ∀ i : Fin m, (α (Fin.cast hn (Fin.castAdd (d + 1) (Fin.natAdd m i)))).val % 2 = 1) :
    let N := d + 1
    let b (i : Fin m) := Fin.cast hn (Fin.castAdd N (Fin.castAdd m i))
    let w (i : Fin m) := Fin.cast hn (Fin.castAdd N (Fin.natAdd m i))
    let r (i : Fin N) := Fin.cast hn (Fin.natAdd (m + m) i)
    let F (i : Fin (n + 1)) := printedFieldTranslate t (planeFieldAt (leg (π.symm i)))
    let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      preparedParentSampledFastEntry D h (α (b i)) (α (w k)) (F (b i)) (F (w k))
    HasSum (fun x : Fin (n + 1) → Position =>
      printedPreparedUnarySampledPositionTest D h α b w r q x *
        printedPreparedUnpinnedPointRow D (j + 1) leg (α ∘ π) c t (x ∘ π))
      (c * (L.det * ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (r i)) (F (r i))))) := by
  obtain rfl : n = m + m + d := by omega
  simp only [Fin.cast_eq_self]
  exact printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_onProbe D h hz hjl q leg α π.symm c t hb hw

/-- Transport the packed unary-word readout to the incoming degree carried
by an original point. -/
theorem printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_of_degree {m d j n : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (q : Probe (j + 2) (d + 1))
    (hn : m + m + (d + 1) = n + 1)
    (leg : Fin (n + 1) → Leg) (α : Fin (n + 1) → Fin 4)
    (π : Equiv.Perm (Fin (n + 1))) (c : ℂ) (t : Position)
    (hb : ∀ i : Fin m, (α (Fin.cast hn (Fin.castAdd (d + 1) (Fin.castAdd m i)))).val % 2 = 0)
    (hw : ∀ i : Fin m, (α (Fin.cast hn (Fin.castAdd (d + 1) (Fin.natAdd m i)))).val % 2 = 1) :
    let N := d + 1
    let b (i : Fin m) := Fin.cast hn (Fin.castAdd N (Fin.castAdd m i))
    let w (i : Fin m) := Fin.cast hn (Fin.castAdd N (Fin.natAdd m i))
    let r (i : Fin N) := Fin.cast hn (Fin.natAdd (m + m) i)
    let F (i : Fin (n + 1)) := printedFieldTranslate t (planeFieldAt (leg (π.symm i)))
    let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      preparedParentSampledFastEntry D h (α (b i)) (α (w k)) (F (b i)) (F (w k))
    HasSum (fun x : Fin (n + 1) → Position =>
      printedPreparedUnarySampledPositionTest D h α b w r q x *
        printedPreparedUnpinnedPointRow D (j + 1) leg (α ∘ π) c t (x ∘ π))
      (c * (L.det * ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (r i)) (F (r i))))) := by
  exact printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_of_degree_onProbe D h hz (by omega) q hn leg α π c t hb hw

end TiltedIsing.Impl.Reference.GMT17Printed
