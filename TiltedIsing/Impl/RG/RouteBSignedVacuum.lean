-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTestedColorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Contract
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedRows

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressExhaustion
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffMajorant
import Mathlib.Tactic

/-! # The signed scalar exit of the Route B tail -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- Test all ordered source occurrences on the same signed chronological
scalar family. The absolute cutoff bound controls the signed difference
of the two complete scalar reads, with the common Taylor normalization. -/
theorem packet9RouteB_signedVacuum_le_of_cutoffMass
    {G : KernelChart} (Y P : Item5PrescribedExpansion G) (j m : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (c : ℂ) {X W : ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hmarks : P.MarkedHasSum Y (m + 1) j) :
    let F (Z : Item5PrescribedExpansion G) (e : Fin (m + 1) → CoefficientRgEdge) :=
      c * Z.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)
    let R (e : Fin (m + 1) → CoefficientRgEdge) :=
      Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j
        (.scalar (e 0, List.ofFn (e ∘ Fin.succ)))
    HasSum (F Y) X → HasSum (F P) W →
    (∀ H : Item5Cutoff, (∑' e, ‖c * ∏ i, A i (e i)‖ₑ *
      ∑ a ∈ (R e).select H, ‖(R e).coefficient a‖ₑ) ≤ ENNReal.ofReal C) →
    ‖X - W‖ ≤ C := by
  intro F R hY hP hcutoff
  let w (e : Fin (m + 1) → CoefficientRgEdge) := ‖c * ∏ i, A i (e i)‖ₑ
  have hR (e : Fin (m + 1) → CoefficientRgEdge) : (R e).Nested :=
    Item5Observation.nested_addressChronological P.toPrimitive Y.toPrimitive j _
  obtain ⟨htotal, _, hterm⟩ :=
    Item5AddressFamily.supportedMass_le_of_bounded_cutoffs R hR w (ENNReal.ofReal C) hcutoff
  have hread (e : Fin (m + 1) → CoefficientRgEdge) :
      (∑' a : (R e).Supported, (R e).coefficient a.val) =
        Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 -
          P.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 := by
    have hsum := hmarks (.scalar (e 0, List.ofFn (e ∘ Fin.succ))) (by simp [Item5Observation.atOrder])
    simpa [R, Item5Observation.production, Item5PrescribedExpansion.connectedOutput, sourceRGRawSector,
      List.ofFn_succ, Function.comp_def] using hsum.tsum_eq
  have hrow (e : Fin (m + 1) → CoefficientRgEdge) :
      ‖F Y e - F P e‖ₑ ≤ w e * (∑' a : (R e).Supported, ‖(R e).coefficient a.val‖ₑ) := by
    have hf : F Y e - F P e =
        (c * ∏ i, A i (e i)) * (∑' a : (R e).Supported, (R e).coefficient a.val) := by
      rw [hread]
      dsimp only [F]
      ring
    rw [hf, enorm_mul]
    exact mul_le_mul_right (hterm e) _
  have hbound := (enorm_tsum_le_tsum_enorm (f := fun e => F Y e - F P e)).trans
    ((ENNReal.tsum_le_tsum hrow).trans htotal)
  rw [(hY.sub hP).tsum_eq, ← ofReal_norm] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hbound

/-- If the fully tested chronological vacuum mass has the restart decay,
the signed readouts give the fourth period-bound conjunct. The period
error uses the reference shell limit at the very same profiles. -/
theorem packet9RouteB_tailPeriod_of_cutoffVacuumMass
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    {G : KernelChart} (Y P : Item5PrescribedExpansion G) (J m : ℕ)
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+) {lam C : ℝ} (hC : 0 ≤ C) :
    let A := packet9LatticeProfiles a k
    let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
    let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
    let z := ((m + 1).factorial : ℂ) * (((lam ^ (m + 1))⁻¹ : ℝ) : ℂ)
    let F := fun (Z : Item5PrescribedExpansion G) j (e : Fin (m + 1) → CoefficientRgEdge) =>
      z * Z.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)
    let R := fun j (e : Fin (m + 1) → CoefficientRgEdge) =>
      Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j
        (.scalar (e 0, List.ofFn (e ∘ Fin.succ)))
    let E := fun l : ℕ => C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * (2 : ℝ) ^ (-(l : ℝ) / 4)
    (∀ j, P.MarkedHasSum Y (m + 1) j) →
    (∀ j, HasSum (F Y j) (X j) ∧ HasSum (F P j) (packet9PlaneShell D u Jp j)) →
    Packet9PlaneShellLimits D u Jp →
    (∀ l : ℕ, ∀ H : Item5Cutoff, (∑' e, ‖z * ∏ i, A i (e i)‖ₑ *
      ∑ v ∈ (R (J + l) e).select H, ‖(R (J + l) e).coefficient v‖ₑ) ≤ ENNReal.ofReal (E l)) →
    ∀ l : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
      ‖X (J + l) - packet9ShellScalarAt D u Jp (J + l) L‖ ≤ E l + η := by
  intro A Jp X z F R E hmarks hread hlimits hmass l η hη
  have hE : 0 ≤ E l := by dsimp [E]; positivity
  have hplane := packet9RouteB_signedVacuum_le_of_cutoffMass Y P (J + l) m A z hE
    (hmarks _) (hread _).1 (hread _).2 (hmass l)
  filter_upwards [Metric.tendsto_nhds.mp (hlimits (J + l)) η hη] with L hL
  have herror : ‖packet9PlaneShell D u Jp (J + l) - packet9ShellScalarAt D u Jp (J + l) L‖ ≤ η := by
    simpa [dist_eq_norm, norm_sub_rev] using hL.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hplane herror)

/-- Move the actual signed-cutoff vacuum rows into rooted colour
coordinates with the profile product still evaluated on the restored
word. Arbitrary tests may distinguish repeated slots of a word. -/
theorem packet9_testedWeightedVacuumRow_tsum_eq_rooted
    {G : KernelChart} (X Y : Item5PrimitivePrefix G) (j m : ℕ) (F : Item5Cutoff)
    (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) (test : PosWord → ENNReal) :
    (∑' u : Pt, ∑' p : Item5PinnedSources m u, ∑' v,
      test (item5VacuumPinnedWord p) *
        Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord p) v) =
      ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' u : Pt,
        ∑' v : Item5VacuumRootedLabel d m,
          let w := (item5VacuumRootedLabelEquiv d u).symm v
          let e := item5VacuumPinnedWord w.1
          test e * Item5Observation.weightedVacuumRow X Y j F κ τ tag tags e ⟨⟨r, d⟩, w.2⟩ := by
  let row (u : Pt) (p : Item5PinnedSources m u) (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
      (z : Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) :=
    test (item5VacuumPinnedWord p) *
      Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord p) ⟨⟨r, d⟩, z⟩
  calc
    _ = ∑' u : Pt, ∑' p : Item5PinnedSources m u, ∑' r, ∑' d, ∑' z, row u p r d z := by
      refine tsum_congr fun u => tsum_congr fun p => ?_
      rw [ENNReal.tsum_sigma']
      exact ENNReal.tsum_sigma' _
    _ = ∑' r, ∑' d, ∑' u : Pt, ∑' p : Item5PinnedSources m u, ∑' z, row u p r d z := by
      conv_lhs =>
        arg 1
        intro u
        rw [ENNReal.tsum_comm]
        arg 1
        intro r
        rw [ENNReal.tsum_comm]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun r => ENNReal.tsum_comm
    _ = _ := by
      refine tsum_congr fun r => tsum_congr fun d => tsum_congr fun u => ?_
      let f (w : Σ p : Item5PinnedSources m u,
          Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) :=
        row u w.1 r d w.2
      exact (ENNReal.tsum_sigma' f).symm.trans ((item5VacuumRootedLabelEquiv d u).symm.tsum_eq f).symm

/-- Bound the coefficients on the original chronological cutoff by the
complete scalar rows at each actual prefix switch. Both sides use the
same source word and the same cutoff on the child occurrences. -/
theorem packet9_chronologicalScalarCutoffMass_le_weightedRows
    {G : KernelChart} (P Y : Item5PrimitivePrefix G) (j : ℕ)
    (F : Item5Cutoff) (e : PosWord) :
    let R := Item5Observation.addressChronological P Y j (.scalar e)
    let row : Option (Fin (j + 1)) → Item5VacuumRootAddress (e.1 :: e.2) → ENNReal
      | none => Item5Observation.weightedVacuumRow P (P.replaceBefore Y 0) j F 0 0 false ∅ e
      | some t => Item5Observation.weightedVacuumRow (P.replaceBefore Y t.val)
          (P.replaceBefore Y (t.val + 1)) j F 0 0 false ∅ e
    (∑ v ∈ R.select F, ‖R.coefficient v‖ₑ) ≤ ∑ t, ∑' v, row t v := by
  classical
  intro R row
  have hScalar (X Z : Item5PrimitivePrefix G) :
      (Item5Observation.addressScalar X Z j e).cutoffMass F (fun _ _ _ => 1) ≤
        ∑' v, Item5Observation.weightedVacuumRow X Z j F 0 0 false ∅ e v := by
    unfold Item5Observation.addressScalar
    rw [Item5AddressFamily.cutoffMass_bind]
    refine (Finset.sum_le_sum fun v hv => ?_).trans (ENNReal.sum_le_tsum _)
    have hw : v.2 ∈ Item5CenteredAddress.window ((F.1.lattice j).internal (vacuumPairs v.1.2))
        (Item5CenteredState.selection G j) :=
      (Finset.mem_sigma.mp hv).2
    have hc : Item5Observation.vacuumComponentsSelected G j e v :=
      ((Item5CenteredAddress.mem_window _ _ _).mp hw).2
    have hb := Item5Observation.cutoffMass_vacuumAddr_le_weightedVacuumRow_of_selected X Z j F
      (κ := 0) le_rfl 0 false ∅ e v hc
    have hw' : Item5AddressFamily.allSegmentsWeight G 0 (fun _ => True) = fun _ _ _ => 1 := by
      funext ts lines edges
      simp [Item5AddressFamily.allSegmentsWeight]
    simpa [hw'] using hb
  have hnorm : (∑ v ∈ R.select F, ‖R.coefficient v‖ₑ) =
      R.cutoffMass F (fun _ _ _ => 1) := by
    simp [Item5AddressFamily.cutoffMass]
  rw [hnorm]
  unfold R Item5Observation.addressChronological
  rw [Item5AddressFamily.cutoffMass_bind]
  exact Finset.sum_le_sum fun t _ => by
    cases t with
    | none => exact hScalar P (P.replaceBefore Y 0)
    | some t => exact hScalar (P.replaceBefore Y t.val) (P.replaceBefore Y (t.val + 1))

/-- The fully tested absolute chronological scalar mass is bounded by the
rooted sums at each prefix switch, with the tests on the restored
word. This is the mass used in the signed scalar exit. -/
theorem packet9_testedChronologicalScalarMass_le_rooted
    {G : KernelChart} (P Y : Item5PrimitivePrefix G) (j m : ℕ)
    (F : Item5Cutoff) (test : PosWord → ENNReal) :
    let w (e : Fin (m + 1) → CoefficientRgEdge) : PosWord := (e 0, List.ofFn (e ∘ Fin.succ))
    let R e := Item5Observation.addressChronological P Y j (.scalar (w e))
    let row : Option (Fin (j + 1)) → (e : PosWord) → Item5VacuumRootAddress (e.1 :: e.2) → ENNReal
      | none => Item5Observation.weightedVacuumRow P (P.replaceBefore Y 0) j F 0 0 false ∅
      | some t => Item5Observation.weightedVacuumRow (P.replaceBefore Y t.val)
          (P.replaceBefore Y (t.val + 1)) j F 0 0 false ∅
    (∑' e, test (w e) * ∑ v ∈ (R e).select F, ‖(R e).coefficient v‖ₑ) ≤
      ∑ t, ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' u : Pt,
        ∑' v : Item5VacuumRootedLabel d m,
          let z := (item5VacuumRootedLabelEquiv d u).symm v
          let e := item5VacuumPinnedWord z.1
          test e * row t e ⟨⟨r, d⟩, z.2⟩ := by
  classical
  intro w R row
  let E : (Fin (m + 1) → CoefficientRgEdge) ≃ (Σ u : Pt, Item5PinnedSources m u) :=
    { toFun := fun e => ⟨anchor (e 0), ⟨e, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨u, e, rfl⟩; rfl }
  let M t (e : Fin (m + 1) → CoefficientRgEdge) := test (w e) * ∑' v, row t (w e) v
  calc
    _ ≤ ∑' e, ∑ t, M t e := by
      apply ENNReal.tsum_le_tsum
      intro e
      rw [← Finset.mul_sum]
      refine (mul_le_mul_right
        (packet9_chronologicalScalarCutoffMass_le_weightedRows P Y j F (w e)) (test (w e))).trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun t _ => by cases t <;> rfl
    _ = ∑ t, ∑' e, M t e := Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← E.symm.tsum_eq (M t), ENNReal.tsum_sigma']
      have hr :
          (∑' u : Pt, ∑' p : Item5PinnedSources m u, M t p.val) =
          ∑' u : Pt, ∑' p : Item5PinnedSources m u, ∑' v,
            test (item5VacuumPinnedWord p) * row t (item5VacuumPinnedWord p) v := by
        refine tsum_congr fun u => tsum_congr fun p => ?_
        exact ENNReal.tsum_mul_left.symm
      change (∑' u : Pt, ∑' p : Item5PinnedSources m u, M t p.val) = _
      rw [hr]
      cases t with
      | none =>
        exact packet9_testedWeightedVacuumRow_tsum_eq_rooted P (P.replaceBefore Y 0)
          j m F 0 0 false ∅ test
      | some t =>
        exact packet9_testedWeightedVacuumRow_tsum_eq_rooted
          (P.replaceBefore Y t.val) (P.replaceBefore Y (t.val + 1)) j m F 0 0 false ∅ test

end TiltedIsing.Impl.RG.Weak51
end
