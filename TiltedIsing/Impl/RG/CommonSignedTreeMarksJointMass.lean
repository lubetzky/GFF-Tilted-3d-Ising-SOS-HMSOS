-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksReconstruction
import Mathlib.Tactic

/-! # Reconstruction from the joint absolute field and vacuum masses -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3 Lozenge
open scoped Classical BigOperators ENNReal NNReal

variable {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The weighted absolute ordered field roots on the original output carrier. -/
@[expose] noncomputable def correctionFieldRootMass (a c : Pos) (ρ : ℝ≥0)
    (root : FieldOccurrence) : ℝ≥0∞ :=
  ∑' i : OrderedFieldRoot, ∑' n, correctionSectorMass a c ρ root n (fun _ e z =>
    orderedFieldRoot (pairing T) (input T) (List.ofFn e) i n (Prod.fst ∘ z) (Prod.snd ∘ z))

/-- The weighted absolute connected vacuum roots on the original output carrier. -/
@[expose] noncomputable def correctionVacuumRootMass (a c : Pos) (ρ : ℝ≥0)
    (root : FieldOccurrence) : ℝ≥0∞ :=
  ∑' i : Σ r : ℕ, SourceRGVacuumColorDatum (r+1),
    correctionSectorMass a c ρ root 0 (fun _ e _ =>
      connectedScalarRoot (pairing T) (input T) (List.ofFn e) i)

/-- The outer Taylor coefficient with its ordered share and basing. -/
@[expose] noncomputable def correctionOuterScalar {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  if m = 0 then 0 else T.bulk ∅ (counts e) * sourceWordFactor e

private theorem field_root_mem {n m : ℕ} (z : Fin n → JetLeg × Pt)
    (e : Fin m → CoefficientRgEdge) (i : Fin n) :
    (correctionSite (z i)).1 ∈ correctionOutputSupport z e :=
  (mem_firstBulkSourceMarkedSupport _ _ _).mpr
    (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

private theorem vacuum_root_exists {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) :
    (correctionOutputSupport (fun i : Fin 0 => i.elim0) e).Nonempty := by
  let j : Fin m := ⟨0, hm⟩
  have he : counts e (e j) ≠ 0 := by
    simp only [counts, Multiset.toFinsupp_apply, Multiset.count_ne_zero,
      Multiset.mem_coe, List.mem_ofFn]
    exact ⟨j, rfl⟩
  exact ⟨firstTreePlanarOccurrence (blackVertex (e j).1),
    (mem_firstBulkSourceMarkedSupport _ _ _).mpr (Or.inr
      ⟨e j, he, by simp [firstBulkSourceEdgeOccurrences]⟩)⟩

/-- Positive-radius finite placement masses recover both absolute root series. -/
theorem correctionRoots_summable_of_root_masses (a c : Pos) {r : ℝ≥0} (hr : 0 < r)
    (hF : ∀ root, correctionFieldRootMass T a c r root < ⊤)
    (hV : ∀ root, correctionVacuumRootMass T a c r root < ⊤) :
    (∀ l n α p, 0 < n →
      Summable (fun i => ‖orderedFieldRoot (pairing T) (input T) l i n α p‖)) ∧
    (∀ l : SourceWord, l ≠ [] →
      Summable (fun i => ‖connectedScalarRoot (pairing T) (input T) l i‖)) := by
  constructor
  · intro l n α p hn
    let z (i : Fin n) := (α i, p i)
    let j : Fin n := ⟨0, hn⟩
    let root := (correctionSite (z j)).1
    let row (i : OrderedFieldRoot) (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin n → JetLeg × Pt) :=
      orderedFieldRoot (pairing T) (input T) (List.ofFn e) i n (Prod.fst ∘ z) (Prod.snd ∘ z)
    have hle : (∑' i, correctionSectorMass a c r root n (row i)) ≤
        correctionFieldRootMass T a c r root :=
      ENNReal.tsum_le_tsum fun i => ENNReal.le_tsum (f := fun n =>
        correctionSectorMass a c r root n (fun _ e z =>
          orderedFieldRoot (pairing T) (input T) (List.ofFn e) i n (Prod.fst ∘ z) (Prod.snd ∘ z))) n
    simpa only [row, List.ofFn_get, z, Function.comp_def] using correctionRoot_summable_of_sectorMass_lt_top a c hr
      row (hle.trans_lt (hF root)) l.get z (field_root_mem z l.get j)
  · intro l hl
    have hm : 0 < l.length := List.length_pos_iff.mpr hl
    let z (i : Fin 0) : JetLeg × Pt := i.elim0
    obtain ⟨root, hroot⟩ := vacuum_root_exists hm l.get
    simpa only [List.ofFn_get] using correctionRoot_summable_of_sectorMass_lt_top a c hr
      (fun i _ e _ => connectedScalarRoot (pairing T) (input T) (List.ofFn e) i)
      (hV root) l.get z hroot

private theorem ofReal_weighted_tsum_norm_le {I : Type*} (row : I → ℂ) (u : ℝ) (hu : 0 ≤ u)
    (h : Summable (fun i => ‖row i‖)) :
    ENNReal.ofReal (‖∑' i, row i‖ * u) ≤ ∑' i, ENNReal.ofReal (‖row i‖ * u) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) hu)
    (h.mul_right u), tsum_mul_right]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm h) hu)

private theorem rootWeight_nonneg (a c : Pos) (ρ : ℝ≥0) (root : FieldOccurrence)
    {n m : ℕ} (z : Fin n → JetLeg × Pt) (e : Fin m → CoefficientRgEdge) :
    0 ≤ correctionRootWeight a c ρ root z e := by
  unfold correctionRootWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (by positivity [c.property]) (pow_nonneg ρ.coe_nonneg _))
      (Real.exp_nonneg _)
  · exact le_rfl

private theorem uv_weighted_le (a c : Pos) (ρ : ℝ≥0) (root : FieldOccurrence)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (z : Fin 0 → JetLeg × Pt)
    (hV : ∀ l : SourceWord, l ≠ [] → Summable
      (fun i => ‖connectedScalarRoot (pairing T) (input T) l i‖)) :
    ENNReal.ofReal (‖uv T e‖ * correctionRootWeight a c ρ root z e) ≤
    ENNReal.ofReal (‖correctionOuterScalar T e‖ * correctionRootWeight a c ρ root z e) +
     ∑' i, ENNReal.ofReal (‖connectedScalarRoot (pairing T) (input T) (List.ofFn e) i‖ *
        correctionRootWeight a c ρ root z e) := by
  by_cases hm : m = 0
  · subst m
    simp [uv]
  have hl : List.ofFn e ≠ [] := by
    intro h
    exact hm (by simpa using congrArg List.length h)
  let u := correctionRootWeight a c ρ root z e
  have hu : 0 ≤ u := rootWeight_nonneg a c ρ root z e
  let row := connectedScalarRoot (pairing T) (input T) (List.ofFn e)
  have hs := hV _ hl
  have hsum := (connectedScalarRoot_hasSum_of_summable (pairing T) (input T) _ hs).tsum_eq
  have he : uv T e = correctionOuterScalar T e + ∑' i, row i := by
    rw [uv, ite_eq_right hm, correctionOuterScalar, ite_eq_right hm]
    rw [hsum]
    rfl
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (norm_add_le (correctionOuterScalar T e) (∑' i, row i)) hu)).trans ?_
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) hu)
    (mul_nonneg (norm_nonneg _) hu)]
  exact add_le_add le_rfl (ofReal_weighted_tsum_norm_le row u hu hs)

/-- The absolute root masses bound the signed coefficient norm, including
both summands of the based ultraviolet scalar. -/
theorem correctionJointMass_le_of_root_masses (a c : Pos) (ρ : ℝ≥0)
    (hF : ∀ l n α p, 0 < n →
      Summable (fun i => ‖orderedFieldRoot (pairing T) (input T) l i n α p‖))
    (hV : ∀ l : SourceWord, l ≠ [] →
      Summable (fun i => ‖connectedScalarRoot (pairing T) (input T) l i‖))
    {B : ℝ≥0∞}
    (h : ∀ root, correctionFieldRootMass T a c ρ root +
      (correctionSectorMass a c ρ root 0 (fun _ e _ => correctionOuterScalar T e) +
        correctionVacuumRootMass T a c ρ root) ≤ B) :
    mass T a c ρ ≤ B := by
  unfold mass
  refine iSup_le fun root => le_trans ?_ (h root)
  let row (n : ℕ) (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin n → JetLeg × Pt) :=
    if n = 0 then uv T e else T.correctedSource (List.ofFn e) n (Prod.fst ∘ z) (Prod.snd ∘ z)
  have hchange :
      (∑' (n : ℕ) (m : ℕ) (z : Fin n → JetLeg × Pt) (e : Fin m → CoefficientRgEdge),
        ENNReal.ofReal (‖row n m e z‖ * correctionRootWeight a c ρ root z e)) =
      ∑' n, correctionSectorMass a c ρ root n (row n) := by
    refine tsum_congr fun n => tsum_congr fun m => ENNReal.tsum_comm
  calc
    _ = (∑' (n : ℕ) (m : ℕ) (z : Fin n → JetLeg × Pt) (e : Fin m → CoefficientRgEdge),
        ENNReal.ofReal (‖row n m e z‖ * correctionRootWeight a c ρ root z e)) :=
      tsum_congr fun n => tsum_congr fun m => tsum_congr fun z => tsum_congr fun e => by
        change (if root ∈ correctionOutputSupport z e then
          ENNReal.ofReal (‖row n m e z‖ * c.val^n / n.factorial * ρ.val^m *
            Real.exp (a.val * anchoredTreeLength (correctionOutputSupport z e))) else 0) = _
        unfold correctionRootWeight
        split_ifs <;> simp [div_eq_mul_inv, mul_assoc]
    _ = _ := hchange
    _ = correctionSectorMass a c ρ root 0 (row 0) +
        ∑' n : ℕ, correctionSectorMass a c ρ root (n+1) (row (n+1)) :=
      tsum_eq_zero_add' ENNReal.summable
    _ ≤ _ := by
      rw [add_comm (correctionFieldRootMass T a c ρ root)]
      apply add_le_add
      · unfold correctionSectorMass
        simp only [row, ite_true]
        calc
          _ ≤ ∑' (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin 0 → JetLeg × Pt), (ENNReal.ofReal (‖correctionOuterScalar T e‖ *
                correctionRootWeight a c ρ root z e) +
              ∑' i, ENNReal.ofReal (‖connectedScalarRoot (pairing T) (input T) (List.ofFn e) i‖ *
                correctionRootWeight a c ρ root z e)) :=
            ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun e =>
              ENNReal.tsum_le_tsum fun z => uv_weighted_le T a c ρ root e z hV
          _ = _ := by
            simp only [ENNReal.tsum_add]
            congr 1
            unfold correctionVacuumRootMass correctionSectorMass
            calc
              _ = ∑' m, ∑' e, ∑' i, ∑' z : Fin 0 → JetLeg × Pt,
                  ENNReal.ofReal (‖connectedScalarRoot (pairing T) (input T) (List.ofFn e) i‖ *
                    correctionRootWeight a c ρ root z e) :=
                tsum_congr fun m => tsum_congr fun e => ENNReal.tsum_comm
              _ = ∑' m, ∑' i, ∑' e, ∑' z : Fin 0 → JetLeg × Pt,
                  ENNReal.ofReal (‖connectedScalarRoot (pairing T) (input T) (List.ofFn e) i‖ *
                    correctionRootWeight a c ρ root z e) :=
                tsum_congr fun m => ENNReal.tsum_comm
              _ = _ := ENNReal.tsum_comm
      · let f (n : ℕ) (i : OrderedFieldRoot) := correctionSectorMass a c ρ root n (fun _ e z =>
          orderedFieldRoot (pairing T) (input T) (List.ofFn e) i n (Prod.fst ∘ z) (Prod.snd ∘ z))
        calc
          _ ≤ ∑' n : ℕ, ∑' i, f (n+1) i := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            unfold correctionSectorMass
            calc
              _ ≤ ∑' (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin (n+1) → JetLeg × Pt),
                  ∑' i, ENNReal.ofReal (‖orderedFieldRoot (pairing T) (input T) (List.ofFn e)
                    i (n+1) (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * correctionRootWeight a c ρ root z e) := by
                refine ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun e =>
                  ENNReal.tsum_le_tsum fun z => ?_
                have hs := hF (List.ofFn e) (n+1) (Prod.fst ∘ z) (Prod.snd ∘ z) (Nat.succ_pos _)
                simp only [row, Nat.add_one_ne_zero, ite_false]
                change ENNReal.ofReal (‖orderedField (pairing T) (input T) (List.ofFn e)
                  (n+1) (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * _) ≤ _
                rw [orderedField_eq_tsum_roots_of_summable _ _ _ _ _ _ hs]
                exact ofReal_weighted_tsum_norm_le _ _ (rootWeight_nonneg a c ρ root z e) hs
              _ = _ := by
                let g (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin (n+1) → JetLeg × Pt)
                    (i : OrderedFieldRoot) :=
                  ENNReal.ofReal (‖orderedFieldRoot (pairing T) (input T) (List.ofFn e)
                    i (n+1) (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * correctionRootWeight a c ρ root z e)
                calc
                  _ = ∑' m, ∑' e, ∑' i, ∑' z, g m e z i :=
                    tsum_congr fun m => tsum_congr fun e => ENNReal.tsum_comm
                  _ = ∑' m, ∑' i, ∑' e, ∑' z, g m e z i :=
                    tsum_congr fun m => ENNReal.tsum_comm
                  _ = _ := ENNReal.tsum_comm
          _ ≤ ∑' n, ∑' i, f n i := by
            exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun n => ∑' i, f n i)
          _ = _ := ENNReal.tsum_comm

end TiltedIsing.Impl.RG.P188
