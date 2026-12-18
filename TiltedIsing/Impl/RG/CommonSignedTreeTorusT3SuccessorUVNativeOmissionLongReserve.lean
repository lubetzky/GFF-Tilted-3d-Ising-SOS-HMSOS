-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeExceptionalBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenMarkov
import Mathlib.Tactic

/-! # Long budgets from an absolute majorant of the omitted histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The long part of the actual omitted native row is bounded from its restricted absolute
history majorant. The reserve is first restricted to histories in the omitted window; the length
Markov step then selects its long subfamily before the chart estimate is applied. -/
theorem uvSectionNativeOmission_longPinnedBudget_of_absoluteReserve
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (κ s Hs a : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hHs : 0 < Hs) (hTShape : rgTorusShapeNorm T ≤ Hs)
    (ha : 0 ≤ a) (hκa : κ * Real.sqrt (48 * Hs ^ 2) ≤ a / 2)
    (hRlong : (T.scale : ℝ) / (24 * Hs) ≤ vacuumTreeSystole T / 4)
    (root : HexCoord) {k n : ℕ} (U V : Finset (UVNativeFieldEndpoint T))
    (i : Fin (n+2)) (B : ℝ) (hB : 0 ≤ B)
    (hLenNonneg : ∀ h : UVNativeFieldHistory T k,
      0 ≤ (uvSectionNativeOmissionLength F hT root i h).getD 0)
    (hReserve : (∑' h : UVNativeFieldHistory T k,
      if uvSectionNativeOmissionSelectedRow U V h ∧
          (uvSectionNativeOmissionLength F hT root i h).any
            (fun L => decide (vacuumTreeSystole T / 4 ≤ L)) = true then
        uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (s * (uvSectionNativeOmissionLength F hT root i h).getD 0)))
      else 0) ≤ ENNReal.ofReal B) :
    (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
      uvChartWordWeight Γ[T] κ s z *
        ‖uvSectionNativeOmissionLongRow F β ξ hT G S O ix cut r root k n U V i z‖ else 0) ≤
      Real.exp (-((a / 2) * Real.sqrt (s * (vacuumTreeSystole T / 4)))) * B := by
  classical
  let Hf := UVNativeFieldHistory T k
  let row (h : Hf) (z : Fin (n+2) → JetLeg × Q[T]) :=
    uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h (fun j => (z j).1) (fun j => (z j).2)
  let len (h : Hf) := uvSectionNativeOmissionLength F hT root i h
  let selected (h : Hf) := uvSectionNativeOmissionSelectedRow U V h
  let long (h : Hf) := selected h ∧ (len h).any
    (fun L => decide (vacuumTreeSystole T / 4 ≤ L)) = true
  let chartExp := Real.exp (κ * Real.sqrt (s * (2 * Hs * (T.scale : ℝ))))
  let mass (h : Hf) := uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h
  let Hlong := {h : Hf // long h}
  letI : Fintype Hf := by
    unfold Hf UVNativeFieldHistory PhysicalTorusOuterHistory
    infer_instance
  letI : Fintype Hlong := by
    unfold Hlong
    infer_instance
  have hrowChart (h : Hf) :
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖row h z‖) else 0) ≤
        ENNReal.ofReal chartExp * mass h := by
    have hReal :
        (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
          uvChartWordWeight Γ[T] κ s z * ‖row h z‖ else 0) ≤
        chartExp * (∑ z : Fin (n+2) → JetLeg × Q[T],
          if (z i).2 = 0 then ‖row h z‖ else 0) := by
      calc
        _ ≤ ∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
              chartExp * ‖row h z‖ else 0 := by
                refine Finset.sum_le_sum fun z _ => ?_
                by_cases hz : (z i).2 = 0
                · simp only [hz, if_true]
                  exact mul_le_mul_of_nonneg_right
                    (uvChartWordWeight_le_exp_torus hκ hs.le hs1 hTShape z)
                    (norm_nonneg _)
                · simp [hz]
        _ = chartExp * (∑ z : Fin (n+2) → JetLeg × Q[T],
              if (z i).2 = 0 then ‖row h z‖ else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                by_cases hz : (z i).2 = 0 <;> simp [hz]
    have hsumENN :
        (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
          ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖row h z‖) else 0) =
        ENNReal.ofReal (∑ z : Fin (n+2) → JetLeg × Q[T],
          if (z i).2 = 0 then uvChartWordWeight Γ[T] κ s z * ‖row h z‖ else 0) := by
      calc
        _ = ∑ z : Fin (n+2) → JetLeg × Q[T],
              ENNReal.ofReal (if (z i).2 = 0 then
                uvChartWordWeight Γ[T] κ s z * ‖row h z‖ else 0) := by
                apply Finset.sum_congr rfl
                intro z _
                split_ifs <;> simp
        _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun z _ => by
              by_cases hz : (z i).2 = 0
              · simpa [hz] using mul_nonneg
                  (uvChartWordWeight_nonneg _ hs.le z) (norm_nonneg (row h z))
              · simp [hz])).symm
    have hmassEq : ENNReal.ofReal chartExp * mass h =
        ENNReal.ofReal (chartExp *
          (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then ‖row h z‖ else 0)) := by
      change ENNReal.ofReal chartExp * ENNReal.ofReal
          (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
            ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h
              (fun j => (z j).1) (fun j => (z j).2)‖ else 0) = _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hsumENN, hmassEq]
    exact ENNReal.ofReal_le_ofReal hReal
  have hMassLong :
      (∑' h : Hlong, mass h.val) ≤
        ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * (vacuumTreeSystole T / 4))))) *
          ENNReal.ofReal B := by
    let w (h : Hf) := if long h then mass h else 0
    let L (h : Hf) := (len h).getD 0
    have hmarkov := uv_extLength_markov_step (ι := Hf) w L (fun _ => 0)
      (vacuumTreeSystole T / 4) ha hs.le hLenNonneg (fun _ => le_rfl)
    have htail :
        (∑' h : Hlong, mass h.val) ≤
          ∑' h : Hf, (if vacuumTreeSystole T / 4 ≤ L h then w h else 0) := by
      calc
        _ = ∑' h : Hlong,
            (if vacuumTreeSystole T / 4 ≤ L h.val then w h.val else 0) := by
              apply tsum_congr
              intro h
              have hlen : vacuumTreeSystole T / 4 ≤ L h.val := by
                cases hl : len h.val with
                | none =>
                    have hh := h.property.2
                    rw [hl] at hh
                    simp at hh
                | some Lh =>
                  have hh := h.property.2
                  rw [hl] at hh
                  have hh' : decide (vacuumTreeSystole T / 4 ≤ Lh) = true := by
                    simpa only [Option.any_some] using hh
                  have hLh : vacuumTreeSystole T / 4 ≤ Lh := decide_eq_true_eq.mp hh'
                  simpa [L, len, hl] using hLh
              simp [w, long, h.property.1, h.property.2, hlen]
        _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective
          Subtype.val_injective (fun h : Hf => if vacuumTreeSystole T / 4 ≤ L h then w h else 0)
    have hreserve' :
        (∑' h : Hf, (w h * ENNReal.ofReal (Real.exp (a * Real.sqrt (s * L h))))) ≤
          ENNReal.ofReal B := by
      simpa [w, L, len, selected, long, mass] using hReserve
    have hmarkov' :
        (∑' h : Hf, (if vacuumTreeSystole T / 4 ≤ L h then w h else 0)) ≤
          ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * (vacuumTreeSystole T / 4))))) *
            ENNReal.ofReal B := by
      calc
        _ ≤ ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * (vacuumTreeSystole T / 4))))) *
              (∑' h : Hf,
                (w h * ENNReal.ofReal (Real.exp (a * Real.sqrt (s * L h))))) := by
                simpa only [L, Function.const_apply, add_zero, Real.sqrt_zero, mul_zero, Real.exp_zero,
                  ENNReal.ofReal_one, mul_one] using hmarkov
        _ ≤ _ := mul_le_mul' le_rfl hreserve'
    exact htail.trans hmarkov'
  have hfamily :
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z *
          ‖∑ h : Hlong, row h.val z‖) else 0) ≤
        ENNReal.ofReal chartExp * (∑' h : Hlong, mass h.val) := by
    let g (z : Fin (n+2) → JetLeg × Q[T]) (h : Hlong) :=
      if (z i).2 = 0 then ENNReal.ofReal
        (uvChartWordWeight Γ[T] κ s z * ‖row h.val z‖) else 0
    let b (h : Hlong) := ENNReal.ofReal chartExp * mass h.val
    let f (z : Fin (n+2) → JetLeg × Q[T]) := if (z i).2 = 0 then
      ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hlong, row h.val z‖) else 0
    have hpt : ∀ z, f z ≤ 1 * ∑' h : Hlong, g z h := by
      intro z
      by_cases hz : (z i).2 = 0
      · have hweighted : ENNReal.ofReal
            (uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hlong, row h.val z‖) ≤
          ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ∑ h : Hlong, ‖row h.val z‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (norm_sum_le Finset.univ (fun h : Hlong => row h.val z))
            (uvChartWordWeight_nonneg _ hs.le z))
        have hsum : ENNReal.ofReal
            (uvChartWordWeight Γ[T] κ s z * ∑ h : Hlong, ‖row h.val z‖) =
            ∑' h : Hlong, g z h := by
          rw [ENNReal.ofReal_mul (uvChartWordWeight_nonneg _ hs.le z)]
          rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => norm_nonneg (row h.val z))]
          rw [tsum_fintype]
          simp only [g, if_pos hz]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← ENNReal.ofReal_mul (uvChartWordWeight_nonneg _ hs.le z)]
        simp only [f, if_pos hz, one_mul]
        exact hweighted.trans (le_of_eq hsum)
      · simp [f, hz]
    have hj : ∀ h : Hlong, ∑ z, g z h ≤ b h := by
      intro h
      change (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖row h.val z‖) else 0) ≤
        ENNReal.ofReal chartExp * mass h.val
      exact hrowChart h.val
    have hswap := uv_pinned_sum_swap (E := (1 : ℝ≥0∞))
      (g := g) (b := b) (f := f) hpt hj
    calc
      _ = ∑ z, f z := by rfl
      _ ≤ 1 * ∑' h : Hlong, b h := hswap
      _ = ENNReal.ofReal chartExp * (∑' h : Hlong, mass h.val) := by
        rw [one_mul, ENNReal.tsum_mul_left]
  have hsumEq :
      uvSectionNativeOmissionLongRow F β ξ hT G S O ix cut r root (k := k) n U V i =
        fun z => ∑ h : Hlong, row h.val z := by
    funext z
    unfold uvSectionNativeOmissionLongRow
    change (∑ h : Hf, if selected h ∧ (len h).any
        (fun L => decide (vacuumTreeSystole T / 4 ≤ L)) = true then row h z else 0) = _
    calc
      _ = ∑ h : Hf, if long h then row h z else 0 := by
        apply Finset.sum_congr rfl
        intro h _
        rfl
      _ = ∑ h ∈ Finset.univ.filter long, row h z := by simp only [Finset.sum_filter]
      _ = ∑ h : Hlong, row h.val z := by
        exact Finset.sum_subtype (p := long) (Finset.univ.filter long)
          (by
            intro h
            constructor
            · intro hh
              exact (Finset.mem_filter.mp hh).2
            · intro hh
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
          (fun h : Hf => row h z)
  have habsorb := uvChartExponent_absorb_torus hHs hκ hs.le
    (D := 2 * Hs * (T.scale : ℝ)) (N := (T.scale : ℝ)) le_rfl hRlong hκa
  have hfinal : ENNReal.ofReal chartExp *
      (ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * (vacuumTreeSystole T / 4))))) *
        ENNReal.ofReal B) ≤
      ENNReal.ofReal
        (Real.exp (-((a / 2) * Real.sqrt (s * (vacuumTreeSystole T / 4)))) * B) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (chartExp * Real.exp (-(a * Real.sqrt
          (s * (vacuumTreeSystole T / 4))))) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa [chartExp] using habsorb) hB
  have hRealNonneg : 0 ≤
      Real.exp (-((a / 2) * Real.sqrt (s * (vacuumTreeSystole T / 4)))) * B :=
    mul_nonneg (Real.exp_nonneg _) hB
  have hENN : ENNReal.ofReal
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hlong, row h.val z‖ else 0) ≤
      ENNReal.ofReal
        (Real.exp (-((a / 2) * Real.sqrt (s * (vacuumTreeSystole T / 4)))) * B) := by
    have hconv : ENNReal.ofReal
        (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
          uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hlong, row h.val z‖ else 0) =
        ∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
          ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hlong, row h.val z‖) else 0 := by
      calc
        _ = ∑ z : Fin (n+2) → JetLeg × Q[T], ENNReal.ofReal
            (if (z i).2 = 0 then
              uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hlong, row h.val z‖ else 0) :=
              ENNReal.ofReal_sum_of_nonneg (fun z _ => by
                by_cases hz : (z i).2 = 0
                · simpa [hz] using mul_nonneg
                    (uvChartWordWeight_nonneg _ hs.le z)
                    (norm_nonneg (∑ h : Hlong, row h.val z))
                · simp [hz])
        _ = _ := by
          apply Finset.sum_congr rfl
          intro z _
          split_ifs <;> simp
    rw [hconv]
    exact le_trans hfamily (le_trans (mul_le_mul' le_rfl hMassLong) hfinal)
  have hReal := (ENNReal.ofReal_le_ofReal_iff hRealNonneg).mp hENN
  rw [hsumEq]
  exact hReal

end TiltedIsing.Impl.RG.Packet3
