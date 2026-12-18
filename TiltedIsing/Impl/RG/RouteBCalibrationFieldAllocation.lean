-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationAllocationPositions
public import TiltedIsing.Impl.RG.RouteBProjectedJointContractionMass
import TiltedIsing.Impl.RG.RouteBCalibrationFieldChildren
import TiltedIsing.Impl.RG.RouteBCalibrationAllocationMass
import all TiltedIsing.Impl.RG.RouteBSourceScale

/-! # Absolute signed smearing of a complete field allocation -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- For a fixed colour datum and ordered allocation, independently smearing
each child gives the signed global smeared field contraction. Only the
nonempty children require unpinned position mass at their allocated degrees. -/
theorem routeB_fieldAllocation_smear_of_childPositionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (P : SourceWord → Raw)
    (K : JetKernel p) (hK : K.FiniteAt κ ρ s) (hOrd : P [] = K.value)
    (owner : Fin (m + 1) → Fin (r + 1)) (A : Fin (m + 1) → Pt → ℂ)
    (c : Fin (m + 1) → Fin 3) (a : Fin d.external → JetLeg) :
    let l (i : Fin (r + 1)) := (item5AllocationSlots owner i).length
    let e (i : Fin (r + 1)) := item5AllocationSlotsEquiv owner i
    let V (i : Fin (r + 1)) (u : Fin (l i) → Pt) : Raw := fun n b y =>
      (∏ j, A (e i j).val (u j)) * P (List.ofFn (fun j => (u j, c (e i j).val))) n b y
    (∀ i, 0 < l i → Summable (fun z : (Fin (l i) → Pt) ×
        (Fin (d.family.words i).length → JetLeg × Pt) =>
      ‖V i z.1 (d.family.words i).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) →
    let F (u : Fin (m + 1) → Pt) (x : Fin d.external → Pt) :=
      (∏ j, A j (u j)) * sourceRGRawColorContraction g (r + 1) d
        (fun i => P (sourceAllocatedDirections owner (fun j => (u j, c j)) i)) d.external a x
    Summable (fun z : (Fin d.external → Pt) × (Fin (m + 1) → Pt) => ‖F z.2 z.1‖) ∧
    ∀ x, (∑' u, F u x) = sourceRGRawColorContraction g (r + 1) d
      (fun i n b y => ∑' u, V i u n b y) d.external a x := by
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
    letI : IsEmpty (Fin (l i)) := ⟨fun j => Nat.not_lt_zero j.val (hi ▸ j.isLt)⟩
    have hw : (List.ofFn (fun j => ((u j, c (e i j).val) : CoefficientRgEdge))) = [] :=
      List.length_eq_zero_iff.mp (by simpa only [List.length_ofFn] using hi)
    funext n b y
    simp [V, hw]
  have hOrdSum (i : Fin (r + 1)) (hi : l i = 0) (b : Fin (d.family.words i).length → JetLeg) y :
      Summable (fun u => ‖V i u (d.family.words i).length b y‖) ∧
        (∑' u, ‖V i u (d.family.words i).length b y‖) = ‖K.value (d.family.words i).length b y‖ := by
    letI : IsEmpty (Fin (l i)) := ⟨fun j => Nat.not_lt_zero j.val (hi ▸ j.isLt)⟩
    letI : Unique (I i) := ⟨⟨fun _ => 0⟩, fun _ => funext fun j => isEmptyElim j⟩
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
  have hMass := sourceRGRawCompleteMajorant_joint_of_childPositionMass
    (q := d.pairs) (n := d.external) G hs hρ d.family hLen d.mask V (fun _ => K.value) marked (owner 0)
    hRoot (Real.sqrt (cΓ * s)) (Real.sqrt_nonneg _)
    (fun _ _ => ⟨K, hK, rfl⟩) hMark (fun i hi => hOrdSum i (hEmpty i hi))
  obtain ⟨hAbs, hEq⟩ := sourceRGRawColorContraction_joint_read_of_childMajorant G hs d V
    hChild hMass a
  have hRead (u : Fin (m + 1) → Pt) (x : Fin d.external → Pt) :
      sourceRGRawColorContraction g (r + 1) d (fun i => V i (E u i)) d.external a x =
        F u x := by
    obtain ⟨hw, hword⟩ := routeB_allocationPositions_transport owner A c u
    change (∏ i, ∏ j, A (e i j).val (E u i j)) = ∏ j, A j (u j) at hw
    change ∀ i, sourceAllocatedDirections owner (fun j => (u j, c j)) i =
      List.ofFn (fun j => (E u i j, c (e i j).val)) at hword
    simp only [F, V, ← hword]
    let b (i : Fin (r + 1)) := ∏ j, A (e i j).val (E u i j)
    let W (i : Fin (r + 1)) : Raw := P (sourceAllocatedDirections owner (fun j => (u j, c j)) i)
    exact (routeB_colorContraction_mul g d W b d.external a x).trans
      (congrArg (fun z : ℂ => z * sourceRGRawColorContraction g (r + 1) d W d.external a x) hw)
  refine ⟨(hAbs.comp_injective (Equiv.prodCongr (Equiv.refl _) E).injective).congr
    (fun z => congrArg norm (hRead z.2 z.1)), fun x => ?_⟩
  rw [← hEq x, ← E.tsum_eq]
  exact tsum_congr fun u => (hRead u x).symm

end TiltedIsing.Impl.RG.Packet3
end
