-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteOrdinaryLow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredTrimAddress

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteOrdinaryLow
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimChange
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Tactic

/-! # Ordinary low-sector trim probes

The low correction is applied to one restored anchored word at a time.
The sine local subtraction and the Taylor coefficients of that word
stay within the same linear probe.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Only quadratic and quartic degrees enter the correction. -/
def Item5JointWindow.lowOrdinary (F : Item5JointWindow) (j n : ℕ) :
    Finset (RGAnchoredPositionTuple n) :=
  if n = 1 ∨ n = 3 then F.ordinary j n else ∅

/-- Restricting the window by degree preserves closure under field exchange. -/
theorem Item5JointWindow.lowOrdinary_closed (F : Item5JointWindow) (j : ℕ) :
    PlaneClosed (F.lowOrdinary j) :=
  item5_lowWindow_closed (F.ordinary_closed j)

/-- One occupied word in the ordinary anchored carrier. The degree and
the ordered jet labels are part of the index. -/
abbrev Item5OrdinaryRow := Σ n : ℕ, (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n

namespace Item5OrdinaryRow

/-- The finite columns of the low correction. -/
noncomputable def window (F : Item5JointWindow) (j : ℕ) : Finset Item5OrdinaryRow :=
  ({1, 3} : Finset ℕ).sigma fun n => Finset.univ ×ˢ F.ordinary j n

/-- The original anchored coefficient extracted from an ordinary row. -/
def read {p : Fin 2 → ℝ × ℝ} (i : Item5OrdinaryRow) (K : JetKernel p) : ℂ :=
  K.value (i.1 + 1) i.2.1 i.2.2.val

/-- Restore a unit relative coefficient with its character and antisymmetry.
The factor from the exterior average is part of the resulting kernel. -/
noncomputable def basis (p : Fin 2 → ℝ × ℝ) (i : Item5OrdinaryRow) : JetKernel p :=
  JetKernel.ofRelative p (fun n a x => if (⟨n, (a, x)⟩ : Item5OrdinaryRow) = i then 1 else 0)

/-- The closed mask commutes with character restoration and exterior
averaging. At each output all permutations the same selection. -/
theorem mask_basis_of_mem (F : Item5JointWindow) (j : ℕ) (p : Fin 2 → ℝ × ℝ)
    (i : Item5OrdinaryRow) (hi : i ∈ window F j) :
    planeWindowMask (F.lowOrdinary_closed j) (basis p i) = basis p i := by
  have hi' : i.2.2 ∈ F.lowOrdinary j i.1 := by
    rcases i with ⟨n, a, x⟩
    simp only [window, Finset.mem_sigma, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_product, Finset.mem_univ, true_and] at hi
    simp only [Item5JointWindow.lowOrdinary, ite_eq_left hi.1]
    exact hi.2
  apply JetKernel.ext_value
  funext n a x
  by_cases hx : planeWindowContains (F.lowOrdinary j) n x
  · simp only [planeWindowMask, ite_eq_left hx]
  · have hπ (π : Equiv.Perm (Fin n)) :
        ¬ planeWindowContains (F.lowOrdinary j) n (x ∘ π) :=
      fun h => hx ((planeWindowContains_perm (F.lowOrdinary_closed j) x π).mp h)
    have hz (π : Equiv.Perm (Fin n)) :
        jetRestoreRelative p (fun k b y => if (⟨k, (b, y)⟩ : Item5OrdinaryRow) = i then 1 else 0)
          n (a ∘ π) (x ∘ π) = 0 := by
      cases n with
      | zero => rfl
      | succ k =>
        have hd : (⟨k, (a ∘ π, anchorFields (x ∘ π))⟩ : Item5OrdinaryRow) ≠ i := by
          intro he
          apply hπ π
          change anchorFields (x ∘ π) ∈ F.lowOrdinary j k
          rw [← he] at hi'
          exact hi'
        simp only [jetRestoreRelative]
        split
        · change (if (⟨k, (a ∘ π, anchorFields (x ∘ π))⟩ : Item5OrdinaryRow) = i then
            (1 : ℂ) else 0) * _ = 0
          simp [hd]
        · rfl
    have hzero : (basis p i).value n a x = 0 := by
      change jetAntisymmetrize _ n a x = 0
      simp only [jetAntisymmetrize, hz, mul_zero, Finset.sum_const_zero]
    simp only [planeWindowMask, ite_eq_right hx, hzero]

private noncomputable def restoreLinear (p : Fin 2 → ℝ × ℝ) :
    ((n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ) →ₗ[ℂ] JetKernel p where
  toFun := JetKernel.ofRelative p
  map_add' f g := JetKernel.ofRelative_add p f g
  map_smul' c f := JetKernel.ofRelative_smul p f c

/-- The low mask of a genuine kernel is recovered by the sum of its
anchored-word columns, with the exterior average included once. -/
theorem sum_basis (F : Item5JointWindow) (j : ℕ) {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    (∑ i ∈ window F j, i.read K • basis p i) =
      planeWindowMask (F.lowOrdinary_closed j) K := by
  let Q := planeWindowMask (F.lowOrdinary_closed j) K
  let L := restoreLinear p
  have hmask (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      Q.value (n + 1) a x.val =
        if (⟨n, (a, x)⟩ : Item5OrdinaryRow) ∈ window F j then K.value (n + 1) a x.val else 0 := by
    have ha : anchorFields x.val = x := by
      apply Subtype.ext
      funext i
      simp [anchorFields, x.property]
    simp only [Q, planeWindowMask, planeWindowContains, ha, window, Finset.mem_sigma,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Finset.mem_univ, true_and,
      Item5JointWindow.lowOrdinary]
    by_cases h : n = 1 ∨ n = 3 <;> simp [h]
  change _ = Q
  rw [← Q.ofRelative_value]
  change (∑ i ∈ window F j, i.read K •
      L (fun n a x => if (⟨n, (a, x)⟩ : Item5OrdinaryRow) = i then 1 else 0)) =
    L (fun n a x => Q.value (n + 1) a x.val)
  simp only [← map_smul, ← map_sum]
  congr 1
  funext n a x
  rw [hmask, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  let i : Item5OrdinaryRow := ⟨n, (a, x)⟩
  change (∑ r ∈ window F j, r.read K * (if i = r then 1 else 0)) =
    if i ∈ window F j then i.read K else 0
  simp [mul_ite, @eq_comm _ i, Finset.sum_ite_eq']

end Item5OrdinaryRow

namespace KernelChart

/-- The part of the finite ordinary trim on which the low mask is used,
as a linear map on whole ordinary kernels. -/
noncomputable def item5OrdinaryCorrection (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) :
    JetKernel D.p →ₗ[ℂ] JetKernel D.p where
  toFun K :=
    let L := planeWindowMask (F.lowOrdinary_closed j) K
    (D.rem (j + 1) L).add (L.retainIrrelevant.smul (-1))
  map_add' K L := by
    let Q := planeWindowMask (F.lowOrdinary_closed j) (p := D.p)
    have hQ (A : JetKernel D.p) : (Q A).FiniteAt 1 1 (infraredScale D.shell (j + 1)) :=
      item5_lowWindow_finiteAt (F.ordinary_closed j) A 1 1 _
    change (D.rem (j + 1) (Q (K.add L))).add ((Q (K.add L)).retainIrrelevant.smul (-1)) =
      ((D.rem (j + 1) (Q K)).add ((Q K).retainIrrelevant.smul (-1))).add
        ((D.rem (j + 1) (Q L)).add ((Q L).retainIrrelevant.smul (-1)))
    rw [show Q (K.add L) = (Q K).add (Q L) from item5_planeWindowMask_add _ _ _,
      D.item4_rem_add_of_finiteAt (hQ K) (hQ L) zero_lt_one zero_lt_one (j + 1) rfl hv,
      JetKernel.retainIrrelevant_add]
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.add, JetKernel.smul]
    ring
  map_smul' c K := by
    let Q := planeWindowMask (F.lowOrdinary_closed j) (p := D.p)
    change (D.rem (j + 1) (Q (K.smul c))).add ((Q (K.smul c)).retainIrrelevant.smul (-1)) =
      ((D.rem (j + 1) (Q K)).add ((Q K).retainIrrelevant.smul (-1))).smul c
    rw [show Q (K.smul c) = (Q K).smul c from item5_planeWindowMask_smul _ _ _,
      D.rem_smul, item5_retainIrrelevant_smul]
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.add, JetKernel.smul]
    ring

/-- A selected column has the same value on all closed cutoffs that
select it. The window chooses addresses before their weights are read. -/
theorem item5OrdinaryCorrection_basis (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) (i : Item5OrdinaryRow)
    (hi : i ∈ Item5OrdinaryRow.window F j) :
    D.item5OrdinaryCorrection F j hv (i.basis D.p) =
      (D.rem (j + 1) (i.basis D.p)).add ((i.basis D.p).retainIrrelevant.smul (-1)) := by
  change (D.rem (j + 1) (planeWindowMask (F.lowOrdinary_closed j) (i.basis D.p))).add
      ((planeWindowMask (F.lowOrdinary_closed j) (i.basis D.p)).retainIrrelevant.smul (-1)) = _
  rw [Item5OrdinaryRow.mask_basis_of_mem F j D.p i hi]

/-- The fixed finite ordinary trim has a direct irrelevant carry and
a linear combination of its original anchored low-word queries. -/
theorem item5FiniteOrdinaryTrim_eq_correction (D : KernelChart) (F : Item5JointWindow)
    (j : ℕ) (hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) (K : JetKernel D.p) :
    D.item5FiniteOrdinaryTrim F j K = K.retainIrrelevant.add (D.item5OrdinaryCorrection F j hv K) := by
  let Q := planeWindowMask (F.lowOrdinary_closed j) K
  unfold item5FiniteOrdinaryTrim
  change _ = K.retainIrrelevant.add ((D.rem (j + 1) Q).add (Q.retainIrrelevant.smul (-1)))
  apply congrArg (K.retainIrrelevant.add)
  apply item5_remCorrection_low_congr
  · funext a x
    simp only [Q, planeWindowMask, planeWindowContains, Item5JointWindow.lowOrdinary, true_or, ite_true]
    by_cases h : anchorFields x ∈ F.ordinary j 1 <;> simp only [h, ite_true, ite_false]
  · funext a x
    simp only [Q, planeWindowMask, planeWindowContains, Item5JointWindow.lowOrdinary, or_true, ite_true]
    by_cases h : anchorFields x ∈ F.ordinary j 3 <;> simp only [h, ite_true, ite_false]

/-- Each ordinary trim column reads its own earlier coefficient. The
linear weight applies the full correction to the lifted unit word. -/
theorem item5FiniteOrdinaryTrim_eq_sum_rows (D : KernelChart) (F : Item5JointWindow)
    (j : ℕ) (hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) (K : JetKernel D.p) :
    D.item5FiniteOrdinaryTrim F j K = K.retainIrrelevant.add
      (∑ i ∈ Item5OrdinaryRow.window F j,
        i.read K • D.item5OrdinaryCorrection F j hv (i.basis D.p)) := by
  let Q := planeWindowMask (F.lowOrdinary_closed j) (p := D.p)
  let C := D.item5OrdinaryCorrection F j hv
  have hQ : Q (Q K) = Q K := by
    apply JetKernel.ext_value
    funext n a x
    unfold Q planeWindowMask
    dsimp only
    split_ifs <;> rfl
  rw [D.item5FiniteOrdinaryTrim_eq_correction F j hv K]
  apply congrArg (K.retainIrrelevant.add)
  change C K = ∑ i ∈ Item5OrdinaryRow.window F j, i.read K • C (i.basis D.p)
  simp only [← map_smul, ← map_sum, Item5OrdinaryRow.sum_basis]
  change (D.rem (j + 1) (Q K)).add ((Q K).retainIrrelevant.smul (-1)) =
    (D.rem (j + 1) (Q (Q K))).add ((Q (Q K)).retainIrrelevant.smul (-1))
  rw [hQ]

end KernelChart

/-- The ordinary output passes its irrelevant carry through unchanged
and reads each low coefficient on the original anchored word. -/
abbrev Item5OrdinaryTrimAddress := Unit ⊕ Item5OrdinaryRow

namespace Item5OrdinaryTrimAddress

variable (D : KernelChart) (F : Item5JointWindow) (j : ℕ)

/-- The finite probe window includes the carry and all low columns. -/
noncomputable def window : Finset Item5OrdinaryTrimAddress :=
  (Finset.univ : Finset Unit).disjSum (Item5OrdinaryRow.window F j)

/-- The linear coefficient of the sampled trim at one actual output.
The returned query descends through the empty allocated word. -/
noncomputable def probe (hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1))
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) : Item5OrdinaryTrimAddress → Item5WeightedProbe
  | .inl _ => ⟨⟨[], n, a, x⟩, if jetIrrelevantWord a then 1 else 0⟩
  | .inr i => ⟨⟨[], i.1 + 1, i.2.1, i.2.2.val⟩,
      (D.item5OrdinaryCorrection F j hv (i.basis D.p)).value n a x⟩

/-- The two projections have the same coefficient-probe interface.
Here the finite signed probe sum reads the ordinary trim. -/
theorem sum_probe (hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1))
    (K : JetKernel D.p) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑ i ∈ window F j, (probe D F j hv n a x i).eval (fun _ => K.value)) =
      (D.item5FiniteOrdinaryTrim F j K).value n a x := by
  rw [D.item5FiniteOrdinaryTrim_eq_sum_rows F j hv K]
  let E : JetKernel D.p →ₗ[ℂ] ℂ :=
    { toFun := fun L => L.value n a x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ha (S : Finset Item5OrdinaryRow) (L : Item5OrdinaryRow → JetKernel D.p) :
      (∑ i ∈ S, L i).value n a x = ∑ i ∈ S, (L i).value n a x := map_sum E L S
  simp only [window, Finset.sum_disjSum, Fintype.sum_unique, probe, Item5WeightedProbe.eval,
    JetKernel.retainIrrelevant, JetKernel.add, ha, Item5OrdinaryRow.read]
  congr 1
  · split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    change _ = _ * _
    exact mul_comm _ _

end Item5OrdinaryTrimAddress

end TiltedIsing.Impl.RG.Packet3
