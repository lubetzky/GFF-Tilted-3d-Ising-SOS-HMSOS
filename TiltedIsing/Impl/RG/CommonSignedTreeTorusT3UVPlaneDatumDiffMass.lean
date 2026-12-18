-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionNestedMass
import Mathlib.Tactic

/-! # The weighted mass of the difference of two tagged colour contractions

`uvPlaneDatum_diffMass_le` is the general-external-count datum bound for the telescoped
difference of `uvPlaneDatum_taggedColor_sub_enorm_le`: the weighted pinned sum of the norm of
`TC_b - TC_a` is at most `(r+1)!` times the sum over output permutations, Wick histories and
slots `l` of the bound of `uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren`, where slot
`l` of the nested engine is given the rows of `uvPlaneSlotRows`: all addresses before `l`, the
addresses outside `good` at `l`, and the addresses inside `good` after `l`. The caps `N l i` of
the engine are hypotheses; they are supplied from the pinned child bounds. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

theorem uvPlane_weight_aux (E b a : ℝ) (hE : 1 ≤ E) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    a * b ≤ E * b * a := by
  have h := mul_nonneg (sub_nonneg.2 hE) (mul_nonneg hb ha)
  nlinarith [h]

/-- The slot-`l` child rows of the telescoped difference as plane rows over the carrier `H`. -/
@[expose] noncomputable def uvPlaneSlotRows {r : ℕ} {H : Type} [Fintype H] (good : H → Prop)
    (rowV : H → (m : ℕ) → (Fin m → JetLeg) → (Fin m → Pt) → ℂ) (l i : Fin (r+1)) (m : ℕ)
    (v : Fin m → JetLeg × Pt) : PhysicalT3PlaneRows :=
  ⟨H, inferInstance, fun j => uvPlaneSlotMaskedRow good rowV l i j m (Prod.fst ∘ v) (Prod.snd ∘ v)⟩

/-- **Weighted mass of the difference of two tagged colour contractions.** -/
theorem uvPlaneDatum_diffMass_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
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
    (Lh : H → ℝ) (hL : ∀ j, 0 ≤ Lh j) (pin : Fin d.external) (site : Pt)
    (N : Fin (r+1) → Fin (r+1) → ℝ≥0∞)
    (hChild : ∀ l i j t, (∑' v : {v : Fin (d.family.words i).length → JetLeg × Pt // (v j).2 = t},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
        jetPositionWeight κ s (Prod.snd ∘ v.val)) *
          (uvPlaneSlotRows good rowV l i (d.family.words i).length v.val).reservedMass
            Lh s c) ≤ N l i) :
    (∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = site},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
        jetPositionWeight κ s (Prod.snd ∘ y.val)) *
        ‖physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) -
          physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ) ≤
      ((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external),
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          ∑ l : Fin (r+1),
            ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((d.family.words i).length.factorial : ℝ))⁻¹) *
              (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
                ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N l i) := by
  classical
  have hs : 0 ≤ s := G.scale_pos.le
  set SV := uvPlaneInternalWords d.pairs V with hSV
  -- the engine for every layout and slot
  have hEng (σ : Equiv.Perm (Fin d.external))
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (l : Fin (r+1)) :=
    uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren g G hκ hc d.family h SV σ pin site
      d.mask (fun i v => uvPlaneSlotRows good rowV l i (d.family.words i).length v)
      (fun _ _ j => Lh j) (fun _ _ j => hL j) (N l) (hChild l)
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
        ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((d.family.words i).length.factorial : ℝ))⁻¹) *
          (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
            ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N l i) := by
    refine le_trans (ENNReal.tsum_le_tsum fun y => Finset.sum_le_sum fun u _ => ?_) (hEng σ h l)
    dsimp only [T, Wy]
    split_ifs with h1 h2 h2
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have h1' : 1 ≤ Real.exp (c * Real.sqrt (s * ((∑ i, Lh (j i)) +
          physicalT3PlaneVertexSelectedLength
            (⟨Fin.elim0, σ, u, h⟩ : PhysicalT3ProductionVertex d.family [] SV)))) :=
        Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _))
      have h2' : 0 ≤ jetPositionWeight κ s (Prod.snd ∘ y.val) := Real.exp_nonneg _
      have h3 : 0 ≤ s ^ jetWordOrder (Prod.fst ∘ y.val) := pow_nonneg hs _
      exact uvPlane_weight_aux _ _ _ h1' h2' h3
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp
  have hB2 (y : Fin d.external → JetLeg × Pt) :
      ‖physicalT3NativeUVPlanarTaggedColor g d
          (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external
          (Prod.fst ∘ y) (Prod.snd ∘ y) -
        physicalT3NativeUVPlanarTaggedColor g d
          (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external
          (Prod.fst ∘ y) (Prod.snd ∘ y)‖ₑ ≤
        ((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external), ∑ u : ↥SV,
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            ∑ l : Fin (r+1), T y σ u h l :=
    uvPlaneDatum_taggedColor_sub_enorm_le g d V k ord hord good rowV Ka Kb hKa hKb
      (Prod.fst ∘ y) (Prod.snd ∘ y)
  have hre (F : Equiv.Perm (Fin d.external) → ↥SV →
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex → Fin (r+1) → ℝ≥0∞) :
      ∑ σ, ∑ u : ↥SV, ∑ h, ∑ l, F σ u h l = ∑ σ, ∑ h, ∑ l, ∑ u : ↥SV, F σ u h l := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
  calc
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
    _ ≤ _ := by
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun h _ =>
        Finset.sum_le_sum fun l _ => hmid σ h l)

end TiltedIsing.Impl.RG.Packet3
