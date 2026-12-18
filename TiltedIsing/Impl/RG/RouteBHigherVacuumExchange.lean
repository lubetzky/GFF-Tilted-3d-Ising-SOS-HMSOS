-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.RouteBCalibrationAllocationExchange
import TiltedIsing.Impl.RG.RouteBCalibrationFieldAllocation
import TiltedIsing.Impl.RG.RouteBCalibrationAllocationMass
import TiltedIsing.Impl.RG.RouteBProjectedVacuumTestReplacement
import TiltedIsing.Impl.RG.RouteBCalibrationPreparedStep
import all TiltedIsing.Impl.RG.RouteBSourceScale
import TiltedIsing.Impl.RG.RouteBVacuumAllocationSum
import TiltedIsing.Impl.RG.RouteBReferenceTestedAllocationNormalization
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalMarks
import TiltedIsing.Impl.RG.RouteBReferenceTestedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import TiltedIsing.Impl.RG.RouteBProjectedVacuumForestMass
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexSymbols
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity

namespace TiltedIsing.Impl.RG

open Packet3 Weak51

/-- Independently summing the children commutes with the actual signed
vacuum forest at any labelled allocation. -/
private theorem vacuumContraction_tsum_children_of_jointForestMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : SourceRGVacuumColorDatum r) {I : Fin r → Type*}
    (V : (i : Fin r) → I i → Raw)
    (hChild : ∀ i (a : Fin (d.family.words i).length → JetLeg) x,
      Summable (fun u => ‖V i u (d.family.words i).length a x‖))
    (hMass : Summable (fun z : BulkVacuumOccurrences d × ((i : Fin r) → I i) =>
      ‖sourceRGVacuumForestRow g d (fun i => V i (z.2 i)) z.1‖)) :
    sourceRGVacuumContraction g r d (fun i n a x => ∑' u, V i u n a x) =
      ∑' u : (i : Fin r) → I i, sourceRGVacuumContraction g r d (fun i => V i (u i)) := by
  let W : Fin r → Raw := fun i n a x => ∑' u, V i u n a x
  let A (z : BulkVacuumOccurrences d) (u : (i : Fin r) → I i) :=
    sourceRGVacuumForestRow g d (fun i => V i (u i)) z
  have hRow (z : BulkVacuumOccurrences d) :
      sourceRGVacuumForestRow g d W z = ∑' u, A z u := by
    let y := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let a (i : Fin r) (l : Fin (d.family.words i).length) :=
      (y ((d.family.words i).get l)).1
    let x (i : Fin r) (l : Fin (d.family.words i).length) :=
      (y ((d.family.words i).get l)).2
    let f (i : Fin r) (u : I i) :=
      sourceRGRawMaskedInput d.family d.mask (fun _ => V i u) i (a i) (x i)
    have hf (i : Fin r) : Summable (fun u => ‖f i u‖) := by
      by_cases hi : d.mask i (a i)
      · simpa only [f, sourceRGRawMaskedInput, ite_eq_left hi] using hChild i (a i) (x i)
      · simp [f, sourceRGRawMaskedInput, hi]
    have hRead (i : Fin r) :
        sourceRGRawMaskedInput d.family d.mask W i (a i) (x i) = ∑' u, f i u := by
      by_cases hi : d.mask i (a i)
      · simp only [W, f, sourceRGRawMaskedInput, ite_eq_left hi]
      · simp [f, sourceRGRawMaskedInput, hi]
    unfold A sourceRGVacuumForestRow
    change (∏ i, sourceRGRawMaskedInput d.family d.mask W i (a i) (x i)) * _ =
      ∑' u : (i : Fin r) → I i, (∏ i, f i (u i)) * _
    simp only [hRead, tsum_mul_right, reference_tsum_fin_prod I f hf]
  let C := jetKernelOneStepDatumNormalization d.family
  change sourceRGVacuumContraction g r d W = _
  calc
    _ = C * (∑' z, ∑' u, A z u) := by
      rw [sourceRGVacuumContraction_eq_forest]
      exact congrArg (C * ·) (tsum_congr hRow)
    _ = C * (∑' u, ∑' z, A z u) := congrArg (C * ·) (sourceWick_tsum_comm A hMass)
    _ = _ := by
      rw [← tsum_mul_left]
      exact tsum_congr fun u => (sourceRGVacuumContraction_eq_forest g d (fun i => V i (u i))).symm

/-- Group the signed BBF rows by the original allocation at each point
of the parameter space. Each fibre retains its source and sibling factorials. -/
private theorem vacuumAllocation_relativeMass_of_BBFRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {X : Type*} (w : X → SourceWord) (hw : ∀ z, w z ≠ [])
    (hRows : Summable (fun z : Σ z : X, BulkVacuumRowIndex (w z).length =>
      ‖bulkVacuumBBFRow g U (w z.1) z.2‖)) :
    let I (z : X) := Σ r : ℕ, Σ _d : SourceRGVacuumColorDatum (r + 1),
      Fin (w z).length → Fin (r + 1)
    let f (z : X) (i : I z) :=
      let ⟨r,d,owner⟩ := i
      (((r + 1).factorial : ℂ)⁻¹ * ((w z).length.factorial : ℂ)⁻¹ *
        ∏ l, (((subword (w z) owner l).length.factorial : ℕ) : ℂ)) *
        sourceRGVacuumContraction g (r + 1) d (fun l => U (subword (w z) owner l))
    (Summable (fun z : Σ z : X, I z => ‖f z.1 z.2‖)) ∧
      ∀ z, connectedScalar g U (w z) = ∑' i, f z i := by
  intro I f
  let T (v : Σ z : X, I z) := BulkVacuumOccurrences v.2.2.1 ×
    JetKernelOneStepWickHistories v.2.2.1.family.blackVertex v.2.2.1.family.whiteVertex
  let E : (Σ v : Σ z : X, I z, T v) ≃ (Σ z : X, BulkVacuumRowIndex (w z).length) :=
    ⟨fun ⟨⟨z,r,d,o⟩,y,h⟩ => ⟨z,r,d,o,y,h⟩,
     fun ⟨z,r,d,o,y,h⟩ => ⟨⟨z,r,d,o⟩,y,h⟩,
     by rintro ⟨⟨z,r,d,o⟩,y,h⟩; rfl,
     by rintro ⟨z,r,d,o,y,h⟩; rfl⟩
  let row (v : Σ z : X, I z) (t : T v) :=
    bulkVacuumBBFRow g U (w v.1) ⟨v.2.1,v.2.2.1,v.2.2.2,t.1,t.2⟩
  have hSigma : Summable (fun v : Σ z, T z => ‖row v.1 v.2‖) :=
    (hRows.comp_injective E.injective).congr (by rintro ⟨⟨z,r,d,o⟩,y,h⟩; rfl)
  have hFiber := (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hSigma
  have hFibre (v : Σ z : X, I z) : HasSum (row v) (f v.1 v.2) := by
    rcases v with ⟨z,r,d,o⟩
    exact bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable g U
      (w z) r d o (hFiber.1 ⟨z,r,d,o⟩)
  refine ⟨hFiber.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun v =>
    (hFibre v).norm_le_of_bounded (hFiber.1 v).hasSum (fun _ => le_rfl), ?_⟩
  intro z
  have hz := ((summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hRows).1 z
  let Ez : (Σ i : I z, T ⟨z,i⟩) ≃ BulkVacuumRowIndex (w z).length :=
    ⟨fun ⟨⟨r,d,o⟩,y,h⟩ => ⟨r,d,o,y,h⟩,
     fun ⟨r,d,o,y,h⟩ => ⟨⟨r,d,o⟩,y,h⟩,
     by rintro ⟨⟨r,d,o⟩,y,h⟩; rfl,
     by rintro ⟨r,d,o,y,h⟩; rfl⟩
  let F (v : Σ i : I z, T ⟨z,i⟩) := row ⟨z,v.1⟩ v.2
  have hSum : Summable F := ((hz.comp_injective Ez.injective).congr
    (show ∀ v, ‖bulkVacuumBBFRow g U (w z) (Ez v)‖ = ‖F v‖ by
      rintro ⟨⟨r,d,o⟩,y,h⟩; rfl)).of_norm
  calc
    _ = ∑' v, bulkVacuumBBFRow g U (w z) v :=
      (bulkVacuumBBFRows_hasSum_of_summable g U (hw z) hz).tsum_eq.symm
    _ = ∑' v, F v := by
      refine (Ez.tsum_eq (bulkVacuumBBFRow g U (w z))).symm.trans ?_
      apply tsum_congr
      rintro ⟨⟨r,d,o⟩,y,h⟩
      rfl
    _ = ∑' i, f z i := by
      rw [hSum.tsum_sigma]
      exact tsum_congr fun i => (hFibre ⟨z,i⟩).tsum_eq

private theorem vacuumAllocation_smear_of_childPositionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (P : SourceWord → Raw)
    (K : JetKernel p) (hK : K.FiniteAt κ ρ s) (hOrd : P [] = K.value)
    (owner : Fin (m + 1) → Fin (r + 1)) (A : Fin (m + 1) → Pt → ℂ)
    (c : Fin (m + 1) → Fin 3) :
    let l (i : Fin (r + 1)) := (item5AllocationSlots owner i).length
    let e (i : Fin (r + 1)) := item5AllocationSlotsEquiv owner i
    let V (i : Fin (r + 1)) (u : Fin (l i) → Pt) : Raw := fun n b y =>
      (∏ j, A (e i j).val (u j)) * P (List.ofFn (fun j => (u j, c (e i j).val))) n b y
    (∀ i, 0 < l i → Summable (fun z : (Fin (l i) → Pt) ×
        (Fin (d.family.words i).length → JetLeg × Pt) =>
      ‖V i z.1 (d.family.words i).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) →
    let F (u : Fin (m + 1) → Pt) :=
      (∏ j, A j (u j)) * sourceRGVacuumContraction g (r + 1) d
        (fun i => P (sourceAllocatedDirections owner (fun j => (u j, c j)) i))
    Summable (fun u => ‖F u‖) ∧
      (∑' u, F u) = sourceRGVacuumContraction g (r + 1) d
        (fun i n b y => ∑' u, V i u n b y) := by
  classical
  intro l e V hPos F
  let I (i : Fin (r + 1)) := Fin (l i) → Pt
  let E : (Fin (m + 1) → Pt) ≃ ((i : Fin (r + 1)) → I i) :=
    Equiv.piCongrFiberwise (fun i => Equiv.arrowCongr (e i).symm (Equiv.refl Pt))
  let marked := Finset.univ.filter (fun i => 0 < l i)
  have hRoot : owner 0 ∈ marked := by
    simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and]
    exact List.length_pos_of_mem (item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩)
  have hEmpty (i : Fin (r + 1)) (hi : i ∉ marked) : l i = 0 := by
    simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hi
    exact hi
  have hOrdRow (i : Fin (r + 1)) (hi : l i = 0) (u : I i) : V i u = P [] := by
    let : IsEmpty (Fin (l i)) := ⟨fun j => Nat.not_lt_zero j.val (hi ▸ j.isLt)⟩
    have hw : (List.ofFn (fun j => ((u j, c (e i j).val) : CoefficientRgEdge))) = [] :=
      List.length_eq_zero_iff.mp (by simpa only [List.length_ofFn] using hi)
    funext n b y
    simp [V, hw]
  have hOrdSum (i : Fin (r + 1)) (hi : l i = 0) (b : Fin (d.family.words i).length → JetLeg) y :
      Summable (fun u => ‖V i u (d.family.words i).length b y‖) ∧
        (∑' u, ‖V i u (d.family.words i).length b y‖) = ‖K.value (d.family.words i).length b y‖ := by
    let : IsEmpty (Fin (l i)) := ⟨fun j => Nat.not_lt_zero j.val (hi ▸ j.isLt)⟩
    let : Unique (I i) := ⟨⟨fun _ => 0⟩, fun _ => funext fun j => isEmptyElim j⟩
    exact ⟨Summable.of_finite, by rw [tsum_fintype]; simp [hOrdRow i hi, hOrd]⟩
  have hMark i (hi : i ∈ marked) := hPos i (Finset.mem_filter.mp hi).2
  have hChild (i : Fin (r + 1)) (b : Fin (d.family.words i).length → JetLeg) y :
      Summable (fun u => ‖V i u (d.family.words i).length b y‖) := by
    by_cases hi : i ∈ marked
    · let pack (u : I i) : I i × (Fin (d.family.words i).length → JetLeg × Pt) :=
        (u, fun j => (b j, y j))
      have hPack : Function.Injective pack := fun _ _ eq => congrArg Prod.fst eq
      have h := (hMark i hi).comp_injective hPack
      change Summable (fun u : I i =>
        ‖V i u (d.family.words i).length (fun j => b j) (fun j => y j)‖) at h
      exact h
    · exact (hOrdSum i (hEmpty i hi) b y).1
  have hLen (i : Fin (r + 1)) : 2 ≤ (d.family.words i).length := by
    rw [d.length]
    omega
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external
  have hMass := sourceRGRawCompleteMajorant_joint_of_childPositionMass
    (q := q) (n := n) G hs hρ d.family hLen d.mask V (fun _ => K.value) marked (owner 0)
    hRoot (Real.sqrt (cΓ * s)) (Real.sqrt_nonneg _)
    (fun _ _ => ⟨K, hK, rfl⟩) hMark (fun i hi => hOrdSum i (hEmpty i hi))
  let J := (i : Fin (r + 1)) → I i
  let read (u : J) := sourceRGVacuumContraction g (r + 1) d (fun i => V i (u i))
  let row (u : J) (z : BulkVacuumOccurrences d) :=
    sourceRGVacuumForestRow g d (fun i => V i (u i)) z
  have hOrdered := hMass.comp_injective
    (Equiv.prodComm J (Fin (q + q + n) → JetLeg × Pt)).injective
  have hForest := sourceRGVacuumForestRow_joint_summable_of_completeMajorant
    G hs d (fun u : J => fun i => V i (u i)) hOrdered
  have hSwap := vacuumContraction_tsum_children_of_jointForestMass g d V hChild hForest
  have hMajor : Summable (fun u : J =>
      ‖jetKernelOneStepDatumNormalization d.family‖ * ∑' z, ‖row u z‖) :=
    hForest.prod_symm.prod.mul_left _
  have hAbs : Summable (fun u : J => ‖read u‖) := by
    refine hMajor.of_nonneg_of_le (fun _ => norm_nonneg _) fun u => ?_
    unfold read
    rw [sourceRGVacuumContraction_eq_forest, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hForest.prod_symm.prod_factor u))
      (norm_nonneg _)
  have hRead (u : Fin (m + 1) → Pt) : read (E u) = F u := by
    obtain ⟨hw, hword⟩ := routeB_allocationPositions_transport owner A c u
    change (∏ i, ∏ j, A (e i j).val (E u i j)) = ∏ j, A j (u j) at hw
    change ∀ i, sourceAllocatedDirections owner (fun j => (u j, c j)) i =
      List.ofFn (fun j => (E u i j, c (e i j).val)) at hword
    simp only [read, F, V, ← hword]
    let b (i : Fin (r + 1)) := ∏ j, A (e i j).val (E u i j)
    let W (i : Fin (r + 1)) : Raw := P (sourceAllocatedDirections owner (fun j => (u j, c j)) i)
    have hMult : sourceRGVacuumContraction g (r + 1) d (fun i => routeBRawMul (b i) (W i)) =
        (∏ i, b i) * sourceRGVacuumContraction g (r + 1) d W :=
      routeB_alternatingContraction_mul (q := q) (n := n) d.family g.value d.mask W b _ _
    exact hMult.trans (congrArg (fun z : ℂ => z * sourceRGVacuumContraction g (r + 1) d W) hw)
  refine ⟨(hAbs.comp_injective E.injective).congr (fun u => congrArg norm (hRead u)), ?_⟩
  rw [hSwap, ← E.tsum_eq read]
  exact tsum_congr fun u => (hRead u).symm

/-- Each allocated source slot uses its own profile and colour in the
signed vacuum replacement. -/
private theorem vacuumAllocation_tested_eq_of_childTests
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (U V : SourceWord → Raw) (K : JetKernel D.shell.p)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hU : U [] = K.value) (hV : V [] = K.value)
    (owner : Fin (m + 1) → Fin (r + 1)) (A : Fin (m + 1) → Pt → ℂ)
    (c : Fin (m + 1) → Fin 3) :
    let l (i : Fin (r + 1)) := (item5AllocationSlots owner i).length
    let e (i : Fin (r + 1)) := item5AllocationSlotsEquiv owner i
    let P (i : Fin (r + 1)) (W : SourceWord → Raw) :=
      routeBSmearWord (fun t => A (e i t).val) (fun t => c (e i t).val) W
    (∀ W ∈ ({U,V} : Set _), ∀ i, 0 < l i →
      Summable (fun z : (Fin (l i) → Pt) × (Fin (d.family.words i).length → JetLeg × Pt) =>
        ‖(∏ t, A (e i t).val (z.1 t)) *
          W (List.ofFn (fun t => (z.1 t,c (e i t).val))) (d.family.words i).length
            (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) →
    (∀ i, 0 < l i →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words i).length (P i U) (P i V)) →
    let g := sourceRGPairing D shells j
    let F (W : SourceWord → Raw) (u : Fin (m + 1) → Pt) :=
      (∏ t, A t (u t)) * sourceRGVacuumContraction g (r + 1) d
        (fun i => W (sourceAllocatedDirections owner (fun t => (u t,c t)) i))
    (∀ W ∈ ({U,V} : Set _), Summable (fun u => ‖F W u‖)) ∧
      (∑' u, F U u) = ∑' u, F V u := by
  classical
  intro l e P hPos hTest g F
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hData (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _)) :
      Summable (fun u => ‖F W u‖) ∧ (∑' u, F W u) =
        sourceRGVacuumContraction g (r + 1) d (fun i => P i W) := by
    have hOrd : W [] = K.value := by
      rcases Set.mem_insert_iff.mp hW with rfl | h
      · exact hU
      · rw [Set.mem_singleton_iff.mp h]
        exact hV
    exact vacuumAllocation_smear_of_childPositionMass G hs hρ d W K hK hOrd
      owner A c (hPos W hW)
  have hu : U ∈ ({U,V} : Set _) := Set.mem_insert _ _
  have hv : V ∈ ({U,V} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  let marked := Finset.univ.filter (fun i => 0 < l i)
  have hOrd (i : Fin (r + 1)) (hi : i ∉ marked) (W : SourceWord → Raw) :
      P i W = W [] := by
    have hz : l i = 0 := by
      simpa only [marked, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero]
        using hi
    let : IsEmpty (Fin (l i)) := ⟨fun t => Nat.not_lt_zero t.val (hz ▸ t.isLt)⟩
    let : Unique (Fin (l i) → Pt) := ⟨⟨fun _ => 0⟩, fun _ => funext fun t => isEmptyElim t⟩
    funext n a x
    unfold P routeBSmearWord
    rw [tsum_fintype, Fintype.sum_unique]
    have hWord (u : Fin (l i) → Pt) :
        (List.ofFn (fun t => ((u t,c (e i t).val) : CoefficientRgEdge))) = [] :=
      List.length_eq_zero_iff.mp (by simpa only [List.length_ofFn] using hz)
    simp only [Finset.prod_of_isEmpty, one_mul]
    exact congrArg (fun w : SourceWord => W w n a x) (hWord default)
  refine ⟨fun W hW => (hData W hW).1, ?_⟩
  rw [(hData U hu).2, (hData V hv).2]
  exact sourceRGVacuumContraction_eq_of_markedChildren D shells j H d
    (fun i => P i U) (fun i => P i V) marked hs hρ
    (fun i hi => ⟨K,hK,(hOrd i hi U).trans hU,
      (hOrd i hi V).trans (hV.trans (hU.symm.trans (hOrd i hi U).symm))⟩)
    (fun i hi => hTest i (Finset.mem_filter.mp hi).2)

/-- Equality after testing every labelled vacuum allocation gives the
signed full-minus-projected sum in the unscaled physical units. -/
private theorem testedVacuumCancellation_of_allocationSums {D : KernelChart}
    (U : Item5PrescribedExpansion D) {m : ℕ} (hm : 0 < m)
    (A : Fin m → CoefficientRgEdge → ℂ) (j : ℕ) :
    let I := Σ e : Fin m → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let weight (e : Fin m → CoefficientRgEdge) := ∏ i, A i (e i)
    let g := U.toPrimitive.paired j
    let P := U.toPrimitive.sourcePrepared j
    let Q := U.withoutLocalMass.toPrimitive.sourcePrepared j
    let row (K : SourceWord → Raw) (z : I) :=
      bulkVacuumBBFRow g K (List.ofFn z.1) z.2
    let tested (K : SourceWord → Raw) (z : I) := (m.factorial : ℂ) * weight z.1 * row K z
    (∀ K ∈ ({P,Q} : Set _),
      (∀ e, Summable (fun b => ‖row K ⟨e,b⟩‖)) ∧
        Summable (fun b => ‖tested K b‖)) →
    (∀ (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (o : Fin m → Fin (r + 1)),
      let alloc (K : SourceWord → Raw) (e : Fin m → CoefficientRgEdge) :=
        weight e * sourceRGVacuumContraction g (r + 1) d
          (fun i => K (subword (List.ofFn e) (o ∘ Fin.cast List.length_ofFn) i))
      (∑' e, alloc P e) = ∑' e, alloc Q e) →
    HasSum (fun e : Fin m → CoefficientRgEdge =>
      (U.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 -
        U.withoutLocalMass.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0) * weight e) 0 := by
  intro I weight g P Q row tested hAbs hAlloc
  let Alloc := Σ r : ℕ, SourceRGVacuumColorDatum (r + 1) × (Fin m → Fin (r + 1))
  let root (z : I) : Alloc :=
    ⟨z.2.1,z.2.2.1,z.2.2.2.1 ∘ Fin.cast List.length_ofFn.symm⟩
  have hP : P ∈ ({P,Q} : Set _) := Set.mem_insert _ _
  have hQ : Q ∈ ({P,Q} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hEqual (a : Alloc) :
      (∑' z : {z // root z = a}, tested P z.val) =
        ∑' z : {z // root z = a}, tested Q z.val := by
    rcases a with ⟨r,d,o⟩
    rw [Weak51.FiniteWindow.TwoRun.packet9RouteB_testedAllocation_fibre_normalized
      g P d o weight (hAbs P hP).1 (hAbs P hP).2,
      Weak51.FiniteWindow.TwoRun.packet9RouteB_testedAllocation_fibre_normalized
        g Q d o weight (hAbs Q hQ).1 (hAbs Q hQ).2,
      hAlloc r d o]
  have hTot :=
    (((hAbs P hP).2.of_norm.hasSum.tsum_fiberwise root).congr_fun (fun a => (hEqual a).symm)).unique
      ((hAbs Q hQ).2.of_norm.hasSum.tsum_fiberwise root)
  have hRead (K : SourceWord → Raw) (hK : K ∈ ({P,Q} : Set _)) :
      HasSum (fun e : Fin m → CoefficientRgEdge =>
        (m.factorial : ℂ) * weight e * connectedScalar g K (List.ofFn e))
        (∑' b, tested K b) := by
    refine (hAbs K hK).2.of_norm.hasSum.sigma fun e => ?_
    have he : List.ofFn e ≠ [] := by
      intro h
      have hz := congrArg List.length h
      simp only [List.length_ofFn, List.length_nil] at hz
      exact hm.ne' hz
    exact (bulkVacuumBBFRows_hasSum_of_summable g K he ((hAbs K hK).1 e)).mul_left _
  have h := (hRead P hP).sub (hRead Q hQ)
  rw [hTot, sub_self] at h
  have hm₀ : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h' := h.mul_left (m.factorial : ℂ)⁻¹
  rw [mul_zero] at h'
  refine h'.congr_fun fun e => ?_
  symm
  simp only [Item5PrescribedExpansion.connectedOutput, sourceRGRawSector, dite_true,
    U.withoutLocalMass_ordinaryInputs j |>.1]
  rw [← mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hm₀, one_mul, mul_comm]


/-- Absolute BBF mass and the prepared band tests give the scalar
cancellation before any comparison with the reference run. -/
private theorem testedVacuumCancellation_of_preparedTests {G : KernelChart}
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ r : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (X : Item5PrescribedExpansion G)
    (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hRow : ∀ W w b, bulkVacuumBBFRow (X.toPrimitive.paired j) W w b =
      bulkVacuumBBFRow (sourceRGPairing D shells j) W w b)
    (hContraction : ∀ k (d : SourceRGVacuumColorDatum k) U,
      sourceRGVacuumContraction (X.toPrimitive.paired j) k d U =
        sourceRGVacuumContraction (sourceRGPairing D shells j) k d U)
    (hOrd : X.toPrimitive.sourcePrepared j [] = K.value)
    {m : ℕ} (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (hA : ∀ i t, RouteBBandProfile r (fun z => A i (z,t))) :
    let P := X.toPrimitive.sourcePrepared j
    let Q := X.withoutLocalMass.toPrimitive.sourcePrepared j
    let g := sourceRGPairing D shells j
    (∀ W ∈ ({P,Q} : Set _), ∃ C : ℝ, ∀ e : Fin (m + 1) → CoefficientRgEdge,
      let row (u : BulkVacuumRowIndex (List.ofFn e).length) :=
        ‖bulkVacuumBBFRow g W (List.ofFn e) u‖
      Summable row ∧ (∑' u, row u) ≤ C) →
    (∀ W ∈ ({P,Q} : Set _), ∀ (l q : ℕ), 0 < l → 2 ≤ q →
      ∀ (B : Fin l → Pt → ℂ) (c : Fin l → Fin 3), (∀ i, RouteBBandProfile r (B i)) →
        Summable (fun z : (Fin l → Pt) × (Fin q → JetLeg × Pt) =>
          ‖(∏ t, B t (z.1 t)) * W (List.ofFn (fun t => (z.1 t,c t))) q
            (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) →
    (∀ (l q : ℕ), 0 < l → 2 ≤ q →
      ∀ (B : Fin l → Pt → ℂ) (c : Fin l → Fin 3), (∀ i, RouteBBandProfile r (B i)) →
        RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) q
          (routeBSmearWord B c P) (routeBSmearWord B c Q)) →
    HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      (X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 -
        X.withoutLocalMass.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0) *
          ∏ i, A i (e i)) 0 := by
  intro P Q g hMass hPos hTest
  let Z := Fin (m + 1) → CoefficientRgEdge
  let B (i : Fin (m + 1)) (e : CoefficientRgEdge) := ‖A i e‖
  have hB (i : Fin (m + 1)) : Summable (B i) := by
    let E : Fin 3 × Pt ≃ CoefficientRgEdge := Equiv.prodComm _ _
    exact E.summable_iff.mp ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun t => (hA i t).1, Summable.of_finite⟩)
  let C := Fin (m + 1) → Fin 3
  let Y := Fin (m + 1) → Pt
  let E : C × Y ≃ Z :=
    ⟨fun z i => (z.2 i,z.1 i), fun e => (fun i => (e i).2, fun i => (e i).1),
      fun _ => rfl, fun _ => rfl⟩
  apply testedVacuumCancellation_of_allocationSums X (Nat.succ_pos m) A j
  · intro W hW
    obtain ⟨C₀,hRows⟩ := hMass W hW
    simp only [hRow]
    refine ⟨fun e => (hRows e).1, ?_⟩
    let price (e : Z) := ((m + 1).factorial : ℝ) * ∏ i, B i (e i)
    have hp : Summable price :=
      (TiltedIsing.Impl.Reference.Packet7R1.summable_prod_pi_of_summable B hB).mul_left _
    simp only [norm_mul, norm_prod, Complex.norm_natCast]
    apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
    refine ⟨fun e => (hRows e).1.mul_left (price e), ?_⟩
    apply (hp.mul_right C₀).of_nonneg_of_le (fun _ => by positivity)
    intro e
    change (∑' z, price e * ‖bulkVacuumBBFRow g W (List.ofFn e) z‖) ≤ _
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hRows e).2 (by positivity)
  · intro k d o alloc
    have hColor (c : C) :
        (∀ W ∈ ({P,Q} : Set _), Summable (fun y : Y => ‖alloc W (E (c,y))‖)) ∧
          (∑' y : Y, alloc P (E (c,y))) = ∑' y : Y, alloc Q (E (c,y)) := by
      have hφ (i : Fin (k + 1)) : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
      let l (i : Fin (k + 1)) := (item5AllocationSlots o i).length
      let e (i : Fin (k + 1)) := item5AllocationSlotsEquiv o i
      let B' (i : Fin (k + 1)) (t : Fin (l i)) (x : Pt) := A (e i t).val (x,c (e i t).val)
      let c' (i : Fin (k + 1)) (t : Fin (l i)) := c (e i t).val
      have hA' (i : Fin (k + 1)) (t : Fin (l i)) : RouteBBandProfile r (B' i t) :=
        hA (e i t).val (c' i t)
      have hPos' (W : SourceWord → Raw) (hW : W ∈ ({P,Q} : Set _))
          (i : Fin (k + 1)) (hi : 0 < l i) :
          Summable (fun z : (Fin (l i) → Pt) × (Fin (d.family.words i).length → JetLeg × Pt) =>
            ‖(∏ t, B' i t (z.1 t)) * W (List.ofFn (fun t => (z.1 t,c' i t)))
              (d.family.words i).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) :=
        hPos W hW (l i) (d.family.words i).length hi (hφ i) (B' i) (c' i) (hA' i)
      have hTest' (i : Fin (k + 1)) (hi : 0 < l i) :
          RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words i).length
            (routeBSmearWord (B' i) (c' i) P) (routeBSmearWord (B' i) (c' i) Q) :=
        hTest (l i) (d.family.words i).length hi (hφ i) (B' i) (c' i) (hA' i)
      have h := vacuumAllocation_tested_eq_of_childTests D shells j H hs hρ d P Q K hK hOrd
        ((X.withoutLocalMass_ordinaryInputs j).2.trans hOrd) o (fun i x => A i (x,c i)) c
        hPos' hTest'
      have hEq (W : SourceWord → Raw) (y : Y) :
          alloc W (E (c,y)) = (∏ i, A i (y i,c i)) *
            sourceRGVacuumContraction g (k + 1) d
              (fun i => W (sourceAllocatedDirections o (fun t => (y t,c t)) i)) := by
        simp only [alloc, hContraction]
        exact congrArg (fun L => (∏ i, A i (y i,c i)) *
          sourceRGVacuumContraction g (k + 1) d L)
          (funext fun i => congrArg W (emittedNative_subword_ofFn (E (c,y)) o i))
      simpa only [hEq] using h
    have hSum (W : SourceWord → Raw) (hW : W ∈ ({P,Q} : Set _)) :
        Summable (fun z : C × Y => alloc W (E z)) := by
      apply Summable.of_norm
      exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun c => (hColor c).1 W hW, Summable.of_finite⟩
    have sumByColour (W : SourceWord → Raw) (hW : W ∈ ({P,Q} : Set _)) :
        (∑' z, alloc W z) = ∑' c : C, ∑' y : Y, alloc W (E (c,y)) :=
      (E.tsum_eq (alloc W)).symm.trans (hSum W hW).tsum_prod
    exact (sumByColour P (Set.mem_insert _ _)).trans
      ((tsum_congr fun c => (hColor c).2).trans
        (sumByColour Q (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))).symm)


end TiltedIsing.Impl.RG
