-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffRows
import Mathlib.Tactic

/-! # The order-summed difference of two tagged colour contractions, as a row mass

`uvPlaneDatum_taggedColor_sub_sum_enorm_le` is `uvPlaneDatum_taggedColor_sub_enorm_le` summed over
the total primitive orders `k ≤ K`: the sum over `k ≤ K` of the norms of the difference of the two
`physicalT3NativeUVPlanarTaggedColor` contractions at total order `k` is at most `(r+1)!` times the
same sum of telescoped row masses, with no dependence on `K`. The sets of order tuples of total
order `k` are pairwise disjoint, so that every address tuple is counted once.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- Order tuples of total order `k` read in `Fin (K+1)` or `Fin (k+1)`. -/
theorem uvPlane_sum_filter_fin_reindex {M : Type*} [AddCommMonoid M] {r k K : ℕ} (hk : k ≤ K)
    (f : (Fin (r+1) → ℕ) → M) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) => ∑ j, (z j).val = k),
        f (fun j => (z j).val) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (r+1) → Fin (K+1) => ∑ j, (z j).val = k),
        f (fun j => (z j).val) := by
  have hle {m : ℕ} (z : Fin (r+1) → Fin (m+1)) (h : ∑ j, (z j).val = k) (j : Fin (r+1)) :
      (z j).val ≤ k := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => (z j).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  refine Finset.sum_bij' (fun z hz j => (⟨(z j).val, Nat.lt_succ_of_le
      ((hle z (Finset.mem_filter.mp hz).2 j).trans hk)⟩ : Fin (K+1)))
    (fun z hz j => (⟨(z j).val, Nat.lt_succ_of_le (hle z (Finset.mem_filter.mp hz).2 j)⟩ :
      Fin (k+1))) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simpa using (Finset.mem_filter.mp hz).2
  · intro z hz
    simpa using (Finset.mem_filter.mp hz).2
  · intro z hz
    funext j
    rfl
  · intro z hz
    funext j
    rfl
  · intro z hz
    rfl

/-- A sum over the order tuples of total order `k ≤ K`, then over `k`, is at most the sum over all
order tuples. -/
theorem uvPlane_sum_range_filter_le {r K : ℕ} (F : (Fin (r+1) → Fin (K+1)) → ℝ≥0∞) :
    ∑ k ∈ Finset.range (K+1), ∑ z ∈ Finset.univ.filter
        (fun z : Fin (r+1) → Fin (K+1) => ∑ j, (z j).val = k), F z ≤ ∑ z, F z := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

/-- **Order-summed pointwise difference of two tagged colour contractions of restricted
children.** -/
theorem uvPlaneDatum_taggedColor_sub_sum_enorm_le {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (V : Finset Pt) (K : ℕ) {H : Type} [Fintype H] (ord : H → ℕ) (hord : ∀ j, ord j ≤ K)
    (good : H → Prop)
    (rowV : H → (m : ℕ) → (Fin m → JetLeg) → (Fin m → Pt) → ℂ)
    (Ka Kb : ℕ → SourceRGRawKernel)
    (hKa : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Ka z m α x else 0) =
        ∑ j, if ord j = z ∧ good j then rowV j m α x else 0)
    (hKb : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Kb z m α x else 0) =
        ∑ j, if ord j = z then rowV j m α x else 0)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    ∑ k ∈ Finset.range (K+1), ‖physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external a x -
      physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external a x‖ₑ ≤
      ((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external),
        ∑ u : ↥(uvPlaneInternalWords d.pairs V),
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            ∑ l : Fin (r+1),
              let v : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V) :=
                ⟨Fin.elim0, σ, u, h⟩
              let w := physicalT3PlaneChildWord a x v
              if ∀ i, d.mask i (Prod.fst ∘ w i) then
                ∑ j : Fin (r+1) → H, ‖physicalT3PlaneVertexFactor g.value v *
                  ∏ i, uvPlaneSlotMaskedRow good rowV l i (j i) (d.family.words i).length
                    (Prod.fst ∘ w i) (Prod.snd ∘ w i)‖ₑ
              else 0 := by
  classical
  set B : Finset (Fin (r+1) → Fin (K+1)) := Finset.univ with hB
  set SV := uvPlaneInternalWords d.pairs V with hSV
  -- the triple-sum form of one tagged colour contraction at total order `k ≤ K`
  have hTC (Kf : ℕ → SourceRGRawKernel) (k : ℕ) (hk : k ≤ K) :
      physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then Kf z m α z' else 0) k d.external a x =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (r+1) → Fin (K+1) => ∑ j, (z j).val = k),
        ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z' => if ∀ t, z' t ∈ V then Kf (z i).val m α z' else 0)) a x
            (σ, u.val, h) := by
    rw [← uvPlane_sum_filter_fin_reindex hk (fun w =>
      ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z' => if ∀ t, z' t ∈ V then Kf (w i) m α z' else 0)) a x
            (σ, u.val, h))]
    unfold physicalT3NativeUVPlanarTaggedColor
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [uvPlaneDatum_contraction_restrict_eq_sum g d V (fun i => Kf (z i).val) a x]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (Finset.sum_coe_sort SV _).symm
  let AltD (z : Fin (r+1) → Fin (K+1)) (σ : Equiv.Perm (Fin d.external)) (u : ↥SV)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℂ :=
    correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput d.family d.mask
        (fun i m α z' => if ∀ t, z' t ∈ V then Kb (z i).val m α z' else 0)) a x (σ, u.val, h) -
    correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput d.family d.mask
        (fun i m α z' => if ∀ t, z' t ∈ V then Ka (z i).val m α z' else 0)) a x (σ, u.val, h)
  have hsub (k : ℕ) (hk : k ≤ K) :
      physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external a x -
      physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external a x =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (r+1) → Fin (K+1) => ∑ j, (z j).val = k),
        ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            AltD z σ u h := by
    rw [hTC Kb k hk, hTC Ka k hk]
    simp only [AltD, ← Finset.sum_sub_distrib]
  calc
    ∑ k ∈ Finset.range (K+1), ‖physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external a x -
      physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external a x‖ₑ
        = ∑ k ∈ Finset.range (K+1), ‖∑ z ∈ Finset.univ.filter
            (fun z : Fin (r+1) → Fin (K+1) => ∑ j, (z j).val = k),
          ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
            ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
              AltD z σ u h‖ₑ :=
      Finset.sum_congr rfl fun k hk => by
        rw [hsub k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    _ ≤ ∑ k ∈ Finset.range (K+1), ∑ z ∈ Finset.univ.filter
            (fun z : Fin (r+1) → Fin (K+1) => ∑ j, (z j).val = k),
          ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
            ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
              ‖AltD z σ u h‖ₑ :=
      Finset.sum_le_sum fun k _ => (enorm_sum_le _ _).trans (Finset.sum_le_sum fun z _ =>
        (enorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => (enorm_sum_le _ _).trans
          (Finset.sum_le_sum fun u _ => enorm_sum_le _ _)))
    _ ≤ ∑ z ∈ B, ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          ‖AltD z σ u h‖ₑ :=
      uvPlane_sum_range_filter_le (fun z => ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          ‖AltD z σ u h‖ₑ)
    _ = ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          ∑ z ∈ B, ‖AltD z σ u h‖ₑ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      let v : PhysicalT3ProductionVertex d.family [] SV := ⟨Fin.elim0, σ, u, h⟩
      let w := physicalT3PlaneChildWord a x v
      let vf := physicalT3PlaneVertexFactor g.value v
      let ac (Kf : ℕ → SourceRGRawKernel) (i : Fin (r+1)) (z0 : ℕ) : ℂ :=
        if d.mask i (Prod.fst ∘ w i) then
          (if ∀ t, (Prod.snd ∘ w i) t ∈ V then Kf z0 (d.family.words i).length (Prod.fst ∘ w i)
            (Prod.snd ∘ w i) else 0) else 0
      have hAlt (Kf : ℕ → SourceRGRawKernel) (z : Fin (r+1) → Fin (K+1)) :
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z' => if ∀ t, z' t ∈ V then Kf (z i).val m α z' else 0)) a x
            (σ, u.val, h) = ((r+1).factorial : ℂ) * (vf * ∏ i, ac Kf i (z i).val) :=
        uvPlaneDatum_alt_eq g d V _ a x v
      have hD (z : Fin (r+1) → Fin (K+1)) : AltD z σ u h =
          ((r+1).factorial : ℂ) * (vf * (∏ i, ac Kb i (z i).val - ∏ i, ac Ka i (z i).val)) := by
        simp only [AltD]
        rw [hAlt Kb z, hAlt Ka z]
        ring
      have hfac : ‖((r+1).factorial : ℂ)‖ₑ = ((r+1).factorial : ℝ≥0∞) := by
        rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
      have hlen2 (i : Fin (r+1)) : 2 ≤ (d.family.words i).length := by
        rw [d.length]; omega
      let base (i : Fin (r+1)) (j : H) : ℂ :=
        if d.mask i (Prod.fst ∘ w i) then
          rowV j (d.family.words i).length (Prod.fst ∘ w i) (Prod.snd ∘ w i) else 0
      have hrep := uvPlane_sum_enorm_prodDiff_le_of_rep (r := r) (k := K) ord good base
        (fun i z0 => ac Ka i z0) (fun i z0 => ac Kb i z0) vf
        (by
          intro i z hz
          simp only [ac, base]
          by_cases hm : d.mask i (Prod.fst ∘ w i)
          · simp only [ite_eq_left hm]
            exact hKa z hz _ (hlen2 i) _ _
          · simp [hm])
        (by
          intro i z hz
          simp only [ac, base]
          by_cases hm : d.mask i (Prod.fst ∘ w i)
          · simp only [ite_eq_left hm]
            exact hKb z hz _ (hlen2 i) _ _
          · simp [hm])
        hord B
      calc
        ∑ z ∈ B, ‖AltD z σ u h‖ₑ
            = ((r+1).factorial : ℝ≥0∞) * ∑ z ∈ B,
                ‖vf * (∏ i, ac Kb i (z i).val - ∏ i, ac Ka i (z i).val)‖ₑ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hD z, enorm_mul, hfac]
        _ ≤ ((r+1).factorial : ℝ≥0∞) * ∑ l : Fin (r+1), ∑ j : Fin (r+1) → H,
              ‖vf * ∏ i : Fin (r+1),
                (if i < l then base i (j i) else if i = l then
                  (if good (j i) then 0 else base i (j i))
                  else (if good (j i) then base i (j i) else 0))‖ₑ :=
          mul_le_mul' le_rfl hrep
        _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only
          by_cases hall : ∀ i, d.mask i (Prod.fst ∘ w i)
          · rw [ite_eq_left hall]
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 2
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [base, ite_eq_left (hall i), uvPlaneSlotMaskedRow]
            rfl
          · obtain ⟨i0, hi0⟩ := not_forall.mp hall
            rw [ite_eq_right hall]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hz : ∏ i : Fin (r+1), (if i < l then base i (j i) else if i = l then
                (if good (j i) then 0 else base i (j i))
                else (if good (j i) then base i (j i) else 0)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [base, hi0])
            rw [hz, mul_zero, enorm_zero]

end TiltedIsing.Impl.RG.Packet3
