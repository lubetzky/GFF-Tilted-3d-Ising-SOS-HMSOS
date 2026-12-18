-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffRowsSum
import Mathlib.Tactic

/-! # The order-summed weighted mass of the difference of two tagged colour contractions, with decay

`uvPlaneDatum_diffMass_sum_le_of_geom` is `uvPlaneDatum_diffMass_le_of_geom` summed over the total primitive orders `k ≤ K` (the right-hand side is independent of `K`), and the analogue of `uvPlaneDatum_diffMass_le` with the child caps `N` independent
of the slot `l` and an additional factor `exp (-c sqrt (s R))`. The factor comes from the length
weight of the nested engine: at every nonzero term of the telescoped difference the child at the
slot `l` has an address outside `good`, and the hypothesis `hgeom` says that the total length
(the sum of the child lengths and the selected line length) of such a term is at least `R`.
The hypothesis `hgeom` is a statement on the datum as a whole, not on one child; it is discharged
for the physical datum by `uvPlaneDatum_length_ge_of_far` and `uvPlaneDatum_length_ge_of_oversize`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- **Weighted mass of the difference of two tagged colour contractions, with decay.** -/
theorem uvPlaneDatum_diffMass_sum_le_of_geom
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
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
    (Lh : H → ℝ) (hL : ∀ j, 0 ≤ Lh j) (pin : Fin d.external) (site : Pt)
    (N : Fin (r+1) → ℝ≥0∞)
    (hChild : ∀ l i j t, (∑' v : {v : Fin (d.family.words i).length → JetLeg × Pt // (v j).2 = t},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
        jetPositionWeight κ s (Prod.snd ∘ v.val)) *
          (uvPlaneSlotRows good rowV l i (d.family.words i).length v.val).reservedMass
            Lh s c) ≤ N i)
    (R : ℝ)
    (hgeom : ∀ y : Fin d.external → JetLeg × Pt, (y pin).2 = site →
      ∀ (σ : Equiv.Perm (Fin d.external)) (u : ↥(uvPlaneInternalWords d.pairs V))
        (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
        (l : Fin (r+1)) (j : Fin (r+1) → H), ¬ good (j l) →
        (∀ i, rowV (j i) (d.family.words i).length
          (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y)
            (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) i)
          (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y)
            (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) i) ≠ 0) →
        R ≤ (∑ i, Lh (j i)) + physicalT3PlaneVertexSelectedLength
          (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V))) :
    ∑ k ∈ Finset.range (K+1), (∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = site},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
        jetPositionWeight κ s (Prod.snd ∘ y.val)) *
        ‖physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) -
          physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R))) *
      (((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external),
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          ∑ l : Fin (r+1),
            ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((d.family.words i).length.factorial : ℝ))⁻¹) *
              (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
                ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i)) := by
  classical
  have hs : 0 ≤ s := G.scale_pos.le
  set SV := uvPlaneInternalWords d.pairs V with hSV
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R))) with hE
  -- the engine for every layout and slot
  have hEng (σ : Equiv.Perm (Fin d.external))
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (l : Fin (r+1)) :=
    uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren g G hκ hc d.family h SV σ pin site
      d.mask (fun i v => uvPlaneSlotRows good rowV l i (d.family.words i).length v)
      (fun _ _ j => Lh j) (fun _ _ j => hL j) N (hChild l)
  let T (y : Fin d.external → JetLeg × Pt) (σ : Equiv.Perm (Fin d.external)) (u : ↥SV)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (l : Fin (r+1)) : ℝ≥0∞ :=
    let v : PhysicalT3ProductionVertex d.family [] SV := ⟨Fin.elim0, σ, u, h⟩
    let w := physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y) v
    if ∀ i, d.mask i (Prod.fst ∘ w i) then
      ∑ j : Fin (r+1) → H, ‖physicalT3PlaneVertexFactor g.value v *
        ∏ i, uvPlaneSlotMaskedRow good rowV l i (j i) (d.family.words i).length
          (Prod.fst ∘ w i) (Prod.snd ∘ w i)‖ₑ
    else 0
  let Wy (y : Fin d.external → JetLeg × Pt) : ℝ≥0∞ :=
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y) * jetPositionWeight κ s (Prod.snd ∘ y))
  have hmid (σ : Equiv.Perm (Fin d.external))
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (l : Fin (r+1)) :
      (∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = site},
        ∑ u : ↥SV, Wy y.val * T y.val σ u h l) ≤
        E * (ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((d.family.words i).length.factorial : ℝ))⁻¹) *
          (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
            ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i)) := by
    refine le_trans ?_ (mul_le_mul' (le_refl E) (hEng σ h l))
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    dsimp only [T, Wy]
    split_ifs with h1 h2 h2
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hX : ‖physicalT3PlaneVertexFactor g.value
          (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) *
          ∏ i, uvPlaneSlotMaskedRow good rowV l i (j i) (d.family.words i).length
            (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
              (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) i)
            (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
              (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) i)‖ₑ = 0
      · rw [hX]; simp
      · -- the term is nonzero: the geometric hypothesis applies
        have hne := enorm_eq_zero.not.mp hX
        have hprod := right_ne_zero_of_mul hne
        have hall := Finset.prod_ne_zero_iff.mp hprod
        have hl' : ¬ good (j l) := by
          intro hg
          apply hall l (Finset.mem_univ l)
          simp [uvPlaneSlotMaskedRow, hg]
        have hrow : ∀ i, rowV (j i) (d.family.words i).length
            (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
              (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) i)
            (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
              (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) i) ≠ 0 := by
          intro i hz
          apply hall i (Finset.mem_univ i)
          unfold uvPlaneSlotMaskedRow
          split_ifs <;> simp [hz]
        have hRle := hgeom y.val y.property σ u h l j hl' hrow
        have hsq : Real.sqrt (s * R) ≤ Real.sqrt (s * ((∑ i, Lh (j i)) +
            physicalT3PlaneVertexSelectedLength
              (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hRle hs)
        have h2' : 0 ≤ jetPositionWeight κ s (Prod.snd ∘ y.val) := Real.exp_nonneg _
        have h3 : 0 ≤ s ^ jetWordOrder (Prod.fst ∘ y.val) := pow_nonneg hs _
        have h1' : 1 ≤ Real.exp (-c * Real.sqrt (s * R)) *
            Real.exp (c * Real.sqrt (s * ((∑ i, Lh (j i)) +
              physicalT3PlaneVertexSelectedLength
                (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV)))) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith [mul_le_mul_of_nonneg_left hsq hc]
        have hreal : s ^ jetWordOrder (Prod.fst ∘ y.val) * jetPositionWeight κ s (Prod.snd ∘ y.val) ≤
            Real.exp (-c * Real.sqrt (s * R)) *
              (Real.exp (c * Real.sqrt (s * ((∑ i, Lh (j i)) +
                physicalT3PlaneVertexSelectedLength
                  (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV)))) *
                jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val)) := by
          have hnn : 0 ≤ s ^ jetWordOrder (Prod.fst ∘ y.val) *
              jetPositionWeight κ s (Prod.snd ∘ y.val) := mul_nonneg h3 h2'
          have := mul_le_mul_of_nonneg_right h1' hnn
          nlinarith [this]
        have hcoef : ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
            jetPositionWeight κ s (Prod.snd ∘ y.val)) ≤
            E * ENNReal.ofReal (Real.exp (c * Real.sqrt (s * ((∑ i, Lh (j i)) +
              physicalT3PlaneVertexSelectedLength
                (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV)))) *
                jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val)) := by
          rw [hE, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hreal
        calc _ ≤ (E * ENNReal.ofReal (Real.exp (c * Real.sqrt (s * ((∑ i, Lh (j i)) +
              physicalT3PlaneVertexSelectedLength
                (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV)))) *
                jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val))) *
              ‖physicalT3PlaneVertexFactor g.value
                (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) *
                ∏ i, uvPlaneSlotMaskedRow good rowV l i (j i) (d.family.words i).length
                  (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
                    (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) i)
                  (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
                    (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV) i)‖ₑ :=
              mul_le_mul' hcoef le_rfl
          _ = _ := by rw [mul_assoc]; rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp
  have hB2 (y : Fin d.external → JetLeg × Pt) :
      ∑ k ∈ Finset.range (K+1), ‖physicalT3NativeUVPlanarTaggedColor g d
          (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external
          (Prod.fst ∘ y) (Prod.snd ∘ y) -
        physicalT3NativeUVPlanarTaggedColor g d
          (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external
          (Prod.fst ∘ y) (Prod.snd ∘ y)‖ₑ ≤
        ((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            ∑ l : Fin (r+1), T y σ u h l :=
    uvPlaneDatum_taggedColor_sub_sum_enorm_le g d V K ord hord good rowV Ka Kb hKa hKb
      (Prod.fst ∘ y) (Prod.snd ∘ y)
  have hre (F : Equiv.Perm (Fin d.external) → ↥SV →
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex → Fin (r+1) → ℝ≥0∞) :
      ∑ σ, ∑ u : ↥SV, ∑ h, ∑ l, F σ u h l = ∑ σ, ∑ h, ∑ l, ∑ u : ↥SV, F σ u h l := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
  calc
    _ = ∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = site},
          Wy y.val * ∑ k ∈ Finset.range (K+1), ‖physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) -
          physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ := by
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine tsum_congr fun y => ?_
      rw [Finset.mul_sum]
    _ ≤ ∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = site},
          ((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external),
            ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
              ∑ l : Fin (r+1), ∑ u : ↥SV, Wy y.val * T y.val σ u h l := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      calc
        _ ≤ Wy y.val * (((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
            ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
              ∑ l : Fin (r+1), T y.val σ u h l) := mul_le_mul' le_rfl (hB2 y.val)
        _ = _ := by
          rw [mul_left_comm]
          congr 1
          simp only [Finset.mul_sum]
          exact hre (fun σ u h l => Wy y.val * T y.val σ u h l)
    _ = ((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external),
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            ∑ l : Fin (r+1), ∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = site},
              ∑ u : ↥SV, Wy y.val * T y.val σ u h l := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external),
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            ∑ l : Fin (r+1),
              E * (ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((d.family.words i).length.factorial : ℝ))⁻¹) *
                (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
                  ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i)) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun h _ =>
        Finset.sum_le_sum fun l _ => hmid σ h l)
    _ = _ := by
      rw [mul_left_comm]
      congr 1
      simp only [← Finset.mul_sum]

end TiltedIsing.Impl.RG.Packet3
