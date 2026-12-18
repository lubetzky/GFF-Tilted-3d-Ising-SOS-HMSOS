-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePinExchange
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Raw sectors from a common pinned-source envelope -/

public section

open scoped ENNReal Pointwise

namespace TiltedIsing.Impl.RG.Packet3

/-- The sources in a fixed ordered direction word form a subfamily of the
pinned Item 5 queries. The uniform envelope can be evaluated at the first
source's position to recover the field-pinned raw row. -/
theorem routeB_correctionSector_summable_of_relativeSourceEnvelope
    (U : SourceWord → Raw) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (m : ℕ) (typ : Fin (m+1) → Fin 3) {cap : ENNReal} (hcap : cap < ⊤)
    (h : Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ ρ s s u * ‖U p.word p.degree p.legs p.positions‖ₑ) cap) :
    Summable (correctionSectorRow U typ κ ρ s) := by
  classical
  obtain ⟨B, hB, hsum⟩ := h
  let I := Σ n, CorrectionPositiveWord n (m+1)
  let x (z : I) : Fin (z.1+2) → Pt := Prod.snd ∘ z.2.1.val
  let a (z : I) : Fin (z.1+2) → JetLeg := Prod.fst ∘ z.2.1.val
  let e (z : I) (j : Fin (m+1)) := item5SourceAt (z.2.2 j) (typ j)
  let E (n : ℕ) := item5FieldToSourcePin (n := n+2) (m := m) 0 0
  let F (z : I) : Item5RelativeSourceSlot m := ⟨z.1, (E z.1 (⟨x z, z.2.1.property⟩, e z), a z)⟩
  have hF : Function.Injective F := by
    intro z w hz
    rcases z with ⟨n,z⟩
    rcases w with ⟨k,w⟩
    have hk : n = k := congrArg Sigma.fst hz
    subst k
    have he := Sigma.mk.inj_iff.mp hz
    obtain ⟨hPos,hLeg⟩ := Prod.mk.inj (eq_of_heq he.2)
    obtain ⟨hx,hw⟩ := Prod.mk.inj ((E n).injective hPos)
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      funext j
      exact Prod.ext (congrFun hLeg j) (congrFun (congrArg Subtype.val hx) j)
    · funext j
      simpa only [e, item5SourceAt_anchor] using congrArg anchor (congrFun hw j)
  let C := s ^ (-((m+1 : ℕ) : ℝ))
  have hC : 0 ≤ C := Real.rpow_nonneg hs.le _
  apply ((ENNReal.summable_toReal (hsum.trans_lt hcap).ne).comp_injective hF).mul_left C
    |>.of_nonneg_of_le ?_ ?_
  · intro z
    unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  intro z
  let u := z.2.2 0
  let r := F z
  let P := item5TranslateSourcePlacement (z.1+2) m 0 u r.2.1
  have hx : P.1 = x z := by
    funext j
    change x z j - anchor (e z 0) + (u - 0) = x z j
    rw [item5SourceAt_anchor, sub_zero, sub_add_cancel]
  have he (j : Fin (m+1)) : P.2.val j = e z j := by
    change item5SourceAt (anchor (item5SourceAt (anchor (e z j) - anchor (e z 0))
      (e z j).2) + (u - 0)) (e z j).2 = e z j
    rw [item5SourceAt_anchor, item5SourceAt_anchor (z.2.2 0), sub_zero, sub_add_cancel,
      item5SourceAt_reconstruct]
  have ha (j : Fin (m+1)) : anchor (P.2.val j) = z.2.2 j := by
    rw [he, item5SourceAt_anchor]
  let Y := Set.range (rgIntegerDisplacement ∘ x z) ∪ Set.range (rgIntegerDisplacement ∘ z.2.2)
  have hSites : (wickSpatialSites s (Fin.append P.1 (anchor ∘ P.2.val)) : Set (ℝ × ℝ)) =
      s • Y := by
    simp only [wickSpatialSites, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    change Set.range ((s • ·) ∘ rgIntegerDisplacement ∘ Fin.append P.1 (anchor ∘ P.2.val)) = _
    change _ = (s • ·)  Y
    have hRange : Set.range (rgIntegerDisplacement ∘ Fin.append P.1 (anchor ∘ P.2.val)) = Y := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact Or.inl ⟨j, by simp [Function.comp_apply, hx]⟩
        · exact Or.inr ⟨j, by simp [Function.comp_apply, ha]⟩
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨Fin.castAdd (m+1) j, by simp [Function.comp_apply, hx]⟩
        · exact ⟨Fin.natAdd (z.1+2) j, by simp [Function.comp_apply, ha]⟩
    rw [← hRange]
    exact Set.range_comp _ _
  have hSpatial : Real.sqrt (s * Metric.diam Y) ≤
      wickSpatialLength (wickSpatialSites s (Fin.append P.1 (anchor ∘ P.2.val))) := by
    have hdiam := sqrt_diam_le_wickSpatialLength
      (wickSpatialSites s (Fin.append P.1 (anchor ∘ P.2.val)))
    rwa [hSites, diam_smul₀, Real.norm_of_nonneg hs.le] at hdiam
  have hscale : C * s ^ (-engineeringDimension (z.1+2) (m+1)) =
      s ^ (((z.1+2 : ℕ) : ℝ)/2 - 2) := by
    dsimp only [C]
    rw [← Real.rpow_add hs]
    congr 1
    simp [engineeringDimension]
    ring
  have hAct : ‖U (List.ofFn (P.2.val)) (z.1+2) (a z) P.1‖ =
      ‖U (List.ofFn (fun j => (selectedPatchFourierCoord (z.2.2 j), typ j)))
        (z.1+2) (a z) (x z)‖ := by
    rw [hx, show P.2.val = e z from funext he]
    rfl
  have hRead := hB u r
  change ENNReal.ofReal _ * ‖U (List.ofFn P.2.val) (z.1+2) (a z) P.1‖ₑ ≤ B r at hRead
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), hAct] at hRead
  have hReal := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top (hsum.trans_lt hcap).ne r) hRead
  rw [ENNReal.toReal_ofReal (by positivity)] at hReal
  apply le_trans ?_ (mul_le_mul_of_nonneg_left hReal hC)
  unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
  change (_ * _) * (_ * Real.exp (κ * Real.sqrt (s * Metric.diam Y)) / _ * _) ≤ _
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSpatial hκ)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity))
    (norm_nonneg _)) (by positivity)).trans_eq ?_
  rw [← hscale]
  ring

end TiltedIsing.Impl.RG.Packet3
