-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumContractionRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneTelescopeMass
import Mathlib.Tactic

/-! # Difference of two tagged colour contractions of restricted children, as a row mass

Let the children of a colour datum be `Ka` and `Kb` (one kernel for each primitive order `z ≤ k`),
restricted to positions in a finite set `V`, and suppose that at every word of at least two legs
they are the sums over a common finite carrier `H` of address rows `rowV`: `Kb z` over the addresses
of order `z`, and `Ka z` over those of order `z` satisfying `good`. Then, at every output word, the
norm of the difference of the two `physicalT3NativeUVPlanarTaggedColor` contractions is at most
`(r+1)!` times the sum, over output permutations, internal words in `V` and Wick histories, of
the telescoped masses: at slot `l` the complement of `good`, before `l` all addresses, after `l`
the addresses satisfying `good`. Each term has exactly the shape of the left-hand side of
`uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren` (without the exponential weights, which
are at least one). -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- The slot-`l` masked row of the telescoped difference. -/
@[expose] noncomputable def uvPlaneSlotMaskedRow {r : ℕ} {H : Type*} (good : H → Prop)
    (rowV : H → (m : ℕ) → (Fin m → JetLeg) → (Fin m → Pt) → ℂ) (l i : Fin (r+1)) (j : H)
    (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) : ℂ :=
  if i < l then rowV j m α x else if i = l then (if good j then 0 else rowV j m α x)
    else (if good j then rowV j m α x else 0)

/-- Per-vertex identity: the alternating row is `(r+1)!` times vertex factor times input product. -/
theorem uvPlaneDatum_alt_eq {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r+1)) (V : Finset Pt) (Kc : Fin (r+1) → SourceRGRawKernel)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (v : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) :
    correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask Kc) a x (v.2.1, v.2.2.1.val, v.2.2.2) =
      ((r+1).factorial : ℂ) * (physicalT3PlaneVertexFactor g.value v *
        ∏ i, sourceRGRawMaskedInput d.family d.mask Kc i
          (Prod.fst ∘ physicalT3PlaneChildWord a x v i)
          (Prod.snd ∘ physicalT3PlaneChildWord a x v i)) := by
  have h := physicalT3PlaneVertexFactor_mul_inputProduct_nil (q := d.pairs) (n := d.external)
    d.family (uvPlaneInternalWords d.pairs V) g.value
    (sourceRGRawMaskedInput d.family d.mask Kc) a x v
  have hne : ((r+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  exact ((congrArg (fun t => ((r+1).factorial : ℂ) * t) h).trans (mul_inv_cancel_left₀ hne _)).symm

/-- **Pointwise difference of two tagged colour contractions of restricted children.** -/
theorem uvPlaneDatum_taggedColor_sub_enorm_le {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (V : Finset Pt) (k : ℕ) {H : Type} [Fintype H] (ord : H → ℕ) (hord : ∀ j, ord j ≤ k)
    (good : H → Prop)
    (rowV : H → (m : ℕ) → (Fin m → JetLeg) → (Fin m → Pt) → ℂ)
    (Ka Kb : ℕ → SourceRGRawKernel)
    (hKa : ∀ z ≤ k, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Ka z m α x else 0) =
        ∑ j, if ord j = z ∧ good j then rowV j m α x else 0)
    (hKb : ∀ z ≤ k, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Kb z m α x else 0) =
        ∑ j, if ord j = z then rowV j m α x else 0)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    ‖physicalT3NativeUVPlanarTaggedColor g d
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
  set B := Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) => ∑ j, (z j).val = k) with hB
  set SV := uvPlaneInternalWords d.pairs V with hSV
  -- the triple-sum form of one tagged colour contraction
  have hTC (K : ℕ → SourceRGRawKernel) :
      physicalT3NativeUVPlanarTaggedColor g d
        (fun z m α z' => if ∀ t, z' t ∈ V then K z m α z' else 0) k d.external a x =
      ∑ z ∈ B, ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z' => if ∀ t, z' t ∈ V then K (z i).val m α z' else 0)) a x
            (σ, u.val, h) := by
    unfold physicalT3NativeUVPlanarTaggedColor
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [uvPlaneDatum_contraction_restrict_eq_sum g d V (fun i => K (z i).val) a x]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (Finset.sum_coe_sort SV _).symm
  rw [hTC Kb, hTC Ka]
  let AltD (z : Fin (r+1) → Fin (k+1)) (σ : Equiv.Perm (Fin d.external)) (u : ↥SV)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℂ :=
    correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput d.family d.mask
        (fun i m α z' => if ∀ t, z' t ∈ V then Kb (z i).val m α z' else 0)) a x (σ, u.val, h) -
    correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput d.family d.mask
        (fun i m α z' => if ∀ t, z' t ∈ V then Ka (z i).val m α z' else 0)) a x (σ, u.val, h)
  have hsub : (∑ z ∈ B, ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z' => if ∀ t, z' t ∈ V then Kb (z i).val m α z' else 0)) a x
            (σ, u.val, h)) -
      (∑ z ∈ B, ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z' => if ∀ t, z' t ∈ V then Ka (z i).val m α z' else 0)) a x
            (σ, u.val, h)) =
      ∑ z ∈ B, ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          AltD z σ u h := by
    simp only [AltD, ← Finset.sum_sub_distrib]
  rw [hsub]
  calc
    ‖∑ z ∈ B, ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          AltD z σ u h‖ₑ
        ≤ ∑ z ∈ B, ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          ‖AltD z σ u h‖ₑ :=
      (enorm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (enorm_sum_le _ _).trans
        (Finset.sum_le_sum fun σ _ => (enorm_sum_le _ _).trans
          (Finset.sum_le_sum fun u _ => enorm_sum_le _ _)))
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
      let ac (K : ℕ → SourceRGRawKernel) (i : Fin (r+1)) (z0 : ℕ) : ℂ :=
        if d.mask i (Prod.fst ∘ w i) then
          (if ∀ t, (Prod.snd ∘ w i) t ∈ V then K z0 (d.family.words i).length (Prod.fst ∘ w i)
            (Prod.snd ∘ w i) else 0) else 0
      have hAlt (K : ℕ → SourceRGRawKernel) (z : Fin (r+1) → Fin (k+1)) :
          correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value
            (sourceRGRawMaskedInput d.family d.mask
              (fun i m α z' => if ∀ t, z' t ∈ V then K (z i).val m α z' else 0)) a x
            (σ, u.val, h) = ((r+1).factorial : ℂ) * (vf * ∏ i, ac K i (z i).val) :=
        uvPlaneDatum_alt_eq g d V _ a x v
      have hD (z : Fin (r+1) → Fin (k+1)) : AltD z σ u h =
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
      have hrep := uvPlane_sum_enorm_prodDiff_le_of_rep (r := r) (k := k) ord good base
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
