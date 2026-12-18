-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceJointFiniteHead
import TiltedIsing.Impl.RG.JetKernelTrimGeometry
import Mathlib.Tactic

/-! # From source-pinned mass to relative lattice sectors -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The positive-source mass with one source pinned controls the
relative sector at the same spatial exponent. The translated first field
recovers the shift, so the change of pin is injective even for repeated
source positions. -/
theorem packet9RouteB_correctionSector_summable_of_jointSeedMass
    (U : SourceWord → Raw) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hTrans : ∀ (v : Pt) w n a z,
      ‖U (w.map (fun e => (e.1 + selectedPatchFourierCoord v,e.2))) n a
        (fun j => z j + v)‖ = ‖U w n a z‖)
    (m : ℕ) (col : Fin (m+1) → Fin 3)
    (hMass : (∑' f, jointSectorMass U κ ρ s f m) < ⊤) :
    Summable (correctionSectorRow U col κ ρ s) := by
  let Z (k : ℕ) := CorrectionPositiveWord k (m+1)
  let E := {e : Fin (m+1) → CoefficientRgEdge // anchor (e 0) = 0}
  let F (n : ℕ) := E × ((Fin n → JetLeg) × (Fin n → Pt))
  let a {k} (z : Z k) := Prod.fst ∘ z.1.val
  let x {k} (z : Z k) := Prod.snd ∘ z.1.val
  let src {k} (z : Z k) (l : Fin (m+1)) := item5SourceAt (z.2 l - z.2 0) (col l)
  let pack (k : ℕ) (z : Z k) : F (k+2) :=
    (⟨src z, by rw [show src z 0 = item5SourceAt (z.2 0 - z.2 0) (col 0) from rfl,
      item5SourceAt_anchor, sub_self]⟩, a z, fun i => x z i - z.2 0)
  have hPack (k : ℕ) : Function.Injective (pack k) := by
    intro z z' he
    have hpos : ∀ (i : Fin (k+2)), x z i - z.2 0 = x z' i - z'.2 0 :=
      fun i => congrArg (fun p : F (k+2) => p.2.2 i) he
    have hshift : z.2 0 = z'.2 0 := by
      have h := hpos 0
      change (z.1.val 0).2 - z.2 0 = (z'.1.val 0).2 - z'.2 0 at h
      simpa only [z.1.property, z'.1.property, zero_sub, neg_inj] using h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      have hxi := hpos i
      rw [hshift] at hxi
      exact Prod.ext (congrArg (fun p : F (k+2) => p.2.1 i) he) (sub_left_injective hxi)
    · funext l
      have h := congrArg (fun p : F (k+2) => anchor (p.1.val l)) he
      change anchor (src z l) = anchor (src z' l) at h
      simp only [src, item5SourceAt_anchor, hshift] at h
      exact sub_left_injective h
  let J (n : ℕ) (v : F n) := ENNReal.ofReal
    (‖U (List.ofFn v.1.val) n v.2.1 v.2.2‖ * (ρ^n / n.factorial) *
      s^(-engineeringDimension n (m+1)) * s^jetWordOrder v.2.1 *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append v.2.2 (anchor ∘ v.1.val))))
  have hJ (n : ℕ) : (∑' v, J n v) ≤ jointSectorMass U κ ρ s n m := by
    rw [ENNReal.tsum_prod' (f := J n), jointSectorMass]
    refine le_trans ?_ (le_iSup (fun y : Pt => _) (0 : Pt))
    exact (tsum_congr fun e => ENNReal.tsum_prod' (f := fun ax => J n (e, ax))).le
  let R (z : Σ k, Z k) := correctionSectorRow U col κ ρ s z
  have hR (z : Σ k, Z k) : 0 ≤ R z := by
    unfold R correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hRow (k : ℕ) (z : Z k) :
      ENNReal.ofReal (R ⟨k,z⟩) ≤ ENNReal.ofReal (s ^ (-((m+1 : ℕ) : ℝ))) * J (k+2) (pack k z) := by
    let e := List.ofFn (fun l => (selectedPatchFourierCoord (z.2 l), col l))
    have he : List.ofFn (pack k z).1.val =
        e.map (fun p => (p.1 + selectedPatchFourierCoord (-z.2 0),p.2)) := by
      rw [List.map_ofFn]
      congr 1
      funext l
      simp [pack, src, item5SourceAt, selectedPatchFourierCoord, sub_eq_add_neg, add_comm]
    have h := hTrans (-z.2 0) e (k+2) (a z) (x z)
    rw [← he] at h
    simp only [← sub_eq_add_neg] at h
    have hNorm : ‖U (List.ofFn (pack k z).1.val) (k+2) (a z) (pack k z).2.2‖ =
        ‖U e (k+2) (a z) (x z)‖ := h
    let X := Set.range (rgIntegerDisplacement ∘ x z) ∪ Set.range (rgIntegerDisplacement ∘ z.2)
    let y := Fin.append (pack k z).2.2 (anchor ∘ (pack k z).1.val)
    let L := conditionalRGPositionTreeLength s y
    have hL : 0 ≤ L := conditionalRGPositionTreeLength_nonneg s y
    have hX (u : ℝ × ℝ) (hu : u ∈ X) :
        ∃ i, u = rgIntegerDisplacement (y i) + rgIntegerDisplacement (z.2 0) := by
      rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · refine ⟨Fin.castAdd _ i,?_⟩
        simp only [Function.comp_apply, y, Fin.append_left, pack, jetIntegerDisplacement_sub,
          sub_add_cancel]
      · refine ⟨Fin.natAdd _ i,?_⟩
        simp only [Function.comp_apply, y, Fin.append_right, pack, src, item5SourceAt_anchor,
          jetIntegerDisplacement_sub, sub_add_cancel]
    have hDiam : Metric.diam X ≤ L^2 / s := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro u hu v hv
      obtain ⟨i,rfl⟩ := hX u hu
      obtain ⟨j,rfl⟩ := hX v hv
      rw [dist_eq_norm, add_sub_add_right_eq_sub, ← jetIntegerDisplacement_sub]
      exact dist_scaled_sites_le_treeLength_sq (by omega) hs y hL le_rfl i j
    have hExp : Real.exp (κ * Real.sqrt (s * Metric.diam X)) ≤ Real.exp (κ * L) := by
      apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨hL,?_⟩) hκ)
      exact (le_div_iff₀' hs).mp hDiam
    unfold R correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight J
    change ENNReal.ofReal (_ * (s^jetWordOrder (a z) * Real.exp (κ * Real.sqrt (s * Metric.diam X)) /
      _ * ‖U e (k+2) (a z) (x z)‖)) ≤ ENNReal.ofReal _ *
      ENNReal.ofReal (‖U (List.ofFn (pack k z).1.val) (k+2) (a z) (pack k z).2.2‖ * _ * _ * _ *
        Real.exp (κ * L))
    rw [hNorm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hScale : s ^ (-((m+1 : ℕ) : ℝ)) * s^(-engineeringDimension (k+2) (m+1)) =
        s^(((k+2 : ℕ) : ℝ)/2 - 2) := by
      rw [← Real.rpow_add hs]
      congr 1
      simp [engineeringDimension]
      ring
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity))
          (norm_nonneg _)) (by positivity)
      _ = _ := by rw [← hScale]; ring
  have hFinite : (∑' z, ENNReal.ofReal (R z)) < ⊤ := by
    rw [ENNReal.tsum_sigma' (fun z => ENNReal.ofReal (R z))]
    let c := ENNReal.ofReal (s ^ (-((m+1 : ℕ) : ℝ)))
    have hBound (k : ℕ) : (∑' z, ENNReal.ofReal (R ⟨k,z⟩)) ≤
        c * jointSectorMass U κ ρ s (k+2) m := by
      refine (ENNReal.tsum_le_tsum (hRow k)).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl ((ENNReal.tsum_comp_le_tsum_of_injective (hPack k) _).trans (hJ _))
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hBound) ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt ?_ hMass)
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + 2)
      (fun _ _ h => Nat.add_right_cancel h) (fun f => jointSectorMass U κ ρ s f m)
  exact (ENNReal.summable_toReal hFinite.ne).congr fun z => ENNReal.toReal_ofReal (hR z)

end TiltedIsing.Impl.RG.Packet3
