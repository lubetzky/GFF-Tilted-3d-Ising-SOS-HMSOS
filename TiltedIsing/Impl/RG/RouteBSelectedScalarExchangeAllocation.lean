-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarExchangeShape
public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedOrders
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationAlternated
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationFinite
import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarExchangedCut
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The two-source cut and the complete scalar allocation fibre -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- The finite cut labels enumerate the scalar shapes at the same
complete valences and ordered source owners. -/
@[expose] noncomputable def routeBScalarCutAllocationEquiv {n : ℕ} (d : Fin (n+1) → ℕ)
    (owner : Fin 2 → Fin (n+1)) :
    RouteBScalarCutLabels d ≃ {s : SelectedP180ScalarShape //
      routeBMarkedScalarAllocation s = ⟨n, (fun v => d v+2), owner⟩} := by
  classical
  let key (s : SelectedP180ScalarShape) :=
    (⟨s.r, packet9RouteBVacuumDatum s, fun l => (s.sourceSlots l).1⟩ :
      Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1)))
  let deg (x : Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1))) :=
    (⟨x.1, (fun v => x.2.1.degree v+2), x.2.2⟩ :
      Σ a : ℕ, (Fin (a+1) → ℕ) × (Fin 2 → Fin (a+1)))
  have hKey (s : SelectedP180ScalarShape) : deg (key s) = routeBMarkedScalarAllocation s := by
    unfold deg key routeBMarkedScalarAllocation
    exact congrArg (fun f => (⟨s.r, f, fun l => (s.sourceSlots l).1⟩ :
      Σ a : ℕ, (Fin (a+1) → ℕ) × (Fin 2 → Fin (a+1))))
      (funext (packet9RouteBVacuumDatum_degree s))
  let mk (a : RouteBScalarCutLabels d) :
      {s : SelectedP180ScalarShape // routeBMarkedScalarAllocation s = ⟨n, (fun v => d v+2), owner⟩} :=
    ⟨routeBScalarCutShape owner a, by
      rw [← hKey]
      have h := ((packet9RouteBVacuumShapeFibreEquiv a.1.val owner) a.2).property
      change key (routeBScalarCutShape owner a) = ⟨n,a.1.val,owner⟩ at h
      rw [h]
      simp only [deg, a.1.property]⟩
  refine Equiv.ofBijective mk ⟨?_, ?_⟩
  · rintro ⟨⟨a,ha⟩,l⟩ ⟨⟨b,hb⟩,k⟩ h
    have hv := congrArg Subtype.val h
    have hk := congrArg key hv
    change key (((packet9RouteBVacuumShapeFibreEquiv a owner) l).val) =
      key (((packet9RouteBVacuumShapeFibreEquiv b owner) k).val) at hk
    have hka := ((packet9RouteBVacuumShapeFibreEquiv a owner) l).property
    have hkb := ((packet9RouteBVacuumShapeFibreEquiv b owner) k).property
    change key _ = ⟨n,a,owner⟩ at hka
    change key _ = ⟨n,b,owner⟩ at hkb
    rw [hka, hkb] at hk
    have hab : a = b := congrArg Prod.fst ((Sigma.mk.inj_iff.mp hk).2.eq)
    subst b
    have hlabel := (packet9RouteBVacuumShapeFibreEquiv a owner).injective (Subtype.ext hv)
    change l = k at hlabel
    subst k
    rfl
  · rintro ⟨s,hs⟩
    have hr : s.r = n := congrArg Sigma.fst hs
    subst n
    have hs' : (s.fields, fun l => (s.sourceSlots l).1) = ((fun v => d v+2),owner) :=
      (Sigma.mk.inj_iff.mp hs).2.eq
    have hd : (packet9RouteBVacuumDatum s).degree = d := by
      funext v
      apply Nat.add_right_cancel
      rw [packet9RouteBVacuumDatum_degree]
      exact congrFun (congrArg Prod.fst hs') v
    have ho : (fun l => (s.sourceSlots l).1) = owner := congrArg Prod.snd hs'
    let e := packet9RouteBVacuumShapeFibreEquiv (packet9RouteBVacuumDatum s) owner
    let k : {t : SelectedP180ScalarShape // key t = ⟨s.r, packet9RouteBVacuumDatum s, owner⟩} :=
      ⟨s, by unfold key; rw [ho]⟩
    refine ⟨⟨⟨packet9RouteBVacuumDatum s, hd⟩,e.symm k⟩, Subtype.ext ?_⟩
    change (e (e.symm k)).val = s
    exact congrArg (fun t => t.val) (e.apply_symm_apply k)

/-- The cut enumeration has the stated scalar shape as its underlying value. -/
theorem routeBScalarCutAllocationEquiv_apply {n : ℕ} (d : Fin (n+1) → ℕ)
    (owner : Fin 2 → Fin (n+1)) (a : RouteBScalarCutLabels d) :
    (routeBScalarCutAllocationEquiv d owner a).val = routeBScalarCutShape owner a := rfl

/-- The exchanged read of a cut is the ordinary allocation read after
complementing charges on the coefficient table and averaging the field orders. -/
theorem routeB_scalarDegreeOwnerExchangedSum_eq_alternatedAllocation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (W : SelectedPlaneWords) (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)) :
    let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
    let κ : Slots 0 2 → ReferenceSamplingPlane := Sum.elim Fin.elim0 ![p,-p]
    let key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin 2 → Fin (r+1)) := ⟨n, (fun v => d v+2), owner⟩
    let A := {s : SelectedP180ScalarShape // routeBMarkedScalarAllocation s = key}
    ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      routeB_scalarDegreeOwnerExchangedSum D g j W col q d owner =
      ∑' s : A, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ 1
        (selectedPlaneVertexInput s.val (routeBReceiverAlternated W) col) σ := by
  classical
  intro p κ key A
  letI : Finite A := routeB_markedScalarAllocation_finite key
  letI : Fintype A := Fintype.ofFinite A
  let cut : RouteBScalarCutLabels d ≃ A := routeBScalarCutAllocationEquiv d owner
  let flip : A ≃ A :=
    { toFun := fun s => ⟨s.val.exchangeScalarBlocks, s.property⟩
      invFun := fun s => ⟨s.val.exchangeScalarBlocks, s.property⟩
      left_inv := fun s => Subtype.ext s.val.exchangeScalarBlocks_exchangeScalarBlocks
      right_inv := fun s => Subtype.ext s.val.exchangeScalarBlocks_exchangeScalarBlocks }
  let Wflip : SelectedPlaneWords := fun f n β co =>
    W f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co
  have hκ : ∑ a, κ a = 0 := by
    simp [κ, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hAvg := routeB_scalarProfileAllocation_eq_alternated D g j hz key κ hκ 1 Wflip col
  have hW : (fun f n β co =>
      Wflip f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co) = W := by
    funext f n β co
    simp only [Wflip, Bool.not_not, Prod.eta]
  simp only [hW] at hAvg
  let F (s : A) := ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ 1
    (selectedPlaneVertexInput s.val Wflip col) σ
  refine Eq.trans (b := ∑' s : A, F s) ?_ hAvg
  rw [routeB_scalarDegreeOwnerExchangedSum_eq_cutRows, tsum_fintype (β := A), Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Eq.trans ?_ ((cut.trans flip).sum_comp F)
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = F (flip (cut a))
  change _ = ∑ σ, routeBScalarProfileMatchingRow D g j (cut a).val.exchangeScalarBlocks κ 1
    (selectedPlaneVertexInput (cut a).val.exchangeScalarBlocks Wflip col) σ
  have hCut : (cut a).val = routeBScalarCutShape owner a :=
    routeBScalarCutAllocationEquiv_apply d owner a
  cases hCut
  exact Finset.sum_congr rfl fun σ _ => routeB_scalarCutRow_eq_profileMatching_exchangeBlocks
    D g j q (routeBScalarCutShape owner a) W col σ

/-- The two Wick orientations give the same scalar allocation for an
integrable coefficient table. The neutral momenta keep the source pin fixed. -/
theorem routeB_scalarDegreeOwnerExchangedSum_eq_allocation_of_integrable
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (W : SelectedPlaneWords) (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1))
    (hInt : ∀ s : SelectedP180ScalarShape, routeBReceiverHistoryIntegrable D g j W s col) :
    let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
    let κ : Slots 0 2 → ReferenceSamplingPlane := Sum.elim Fin.elim0 ![p,-p]
    let key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin 2 → Fin (r+1)) := ⟨n, (fun v => d v+2), owner⟩
    let A := {s : SelectedP180ScalarShape // routeBMarkedScalarAllocation s = key}
    ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      routeB_scalarDegreeOwnerExchangedSum D g j W col q d owner =
      ∑' s : A, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ 1
        (selectedPlaneVertexInput s.val W col) σ := by
  classical
  intro p κ key A
  letI : Finite A := routeB_markedScalarAllocation_finite key
  letI : Fintype A := Fintype.ofFinite A
  let cut : RouteBScalarCutLabels d ≃ A := routeBScalarCutAllocationEquiv d owner
  have hκ : ∑ a, κ a = 0 := by
    simp [κ, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [routeB_scalarDegreeOwnerExchangedSum_eq_cutRows, tsum_fintype, Finset.mul_sum]
  let F (s : A) := ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ 1
    (selectedPlaneVertexInput s.val W col) σ
  refine Eq.trans ?_ (cut.sum_comp F)
  refine Finset.sum_congr rfl fun a _ => ?_
  let s := routeBScalarCutShape owner a
  change _ = F (cut a)
  have hCut : (cut a).val = s := routeBScalarCutAllocationEquiv_apply d owner a
  have hF (t : A) : F t =
      ∑ σ, routeBScalarProfileMatchingRow D g j t.val κ 1
        (selectedPlaneVertexInput t.val W col) σ := rfl
  rw [hF, hCut]
  let (v : Fin (s.r+1)) : IsFiniteMeasure (selectedPlaneVertexInput s W col v).variation :=
    complexMeasure_isFiniteMeasure_variation _
  have hE := routeB_vacuumFourier_at_exchanged_cut D g j hz s W col (.inr 1) κ hκ (hInt s)
  have hA := packet9ReferenceOccurrenceFourier_of_historyIntegrability D g j hz s W col
    (.inr 1) κ hκ (hInt s)
  have h := hE.symm.trans hA
  simpa only [routeBScalarCutRow, routeBScalarProfileMatchingRow, one_mul, ← Finset.mul_sum,
    mul_assoc, κ, p, Function.comp_def, s] using
      congrArg (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ·) h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
