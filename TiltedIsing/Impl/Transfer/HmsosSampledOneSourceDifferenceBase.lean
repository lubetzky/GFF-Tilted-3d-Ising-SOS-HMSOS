-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceDatum
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import Mathlib.Tactic

/-! # The ordinary base value of the signed difference quotient -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The ordinary zero-source integrand is absolutely summable at every
fixed retained row. Pin one retained occurrence for the BBF estimate
and translate its absolute row back to the given outgoing position
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledPairing_baseRow_summable_of_pinnedMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (ha : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (pin : Fin n) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hMass : ∀ (i : Fin (r + 1)) (l : Fin (a.words i).length),
      Summable (fun y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y l).2 = 0} =>
        ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖))
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let g' := sourceRGRescaledPairing g s
    Summable (fun z : Fin (q + q) → JetLeg × (ℤ × ℤ) =>
      ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g'.value z)‖) := by
  intro g'
  let o := Fin.natAdd (q + q) pin
  have ho : o ∈ (((Finset.univ.sort (· ≤ ·)).map a.words).flatten) :=
    a.partition.mem_iff.mpr (List.mem_finRange o)
  obtain ⟨w, hw, ho⟩ := List.mem_flatten.mp ho
  obtain ⟨root, _, rfl⟩ := List.mem_map.mp hw
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp ho
  let piv := Function.update pivot root l
  have hl' : (a.words root).get (piv root) = Fin.natAdd (q + q) pin := by
    simpa only [piv, Function.update_self] using hl
  let W (_ : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :=
    (s ^ 2)⁻¹ * jetPositionWeight κ s y
  let b (i : Fin (r + 1)) (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (piv i)).2 = 0}) :=
    (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)
  let N (i : Fin (r + 1)) :=
    ∑' y, b i y * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
  let row h y i := jetKernelOneStepParentRow a g'.value κ s root piv h y i
  have hscale : s ^ 2 * (c₁ / s) = c₁ * s := by field_simp [G.scale_pos.ne']
  have hrow h y i := jetKernelOneStepParentRow_summable a g'.value
    (fun t l m => g'.translate t l m) κ s (c₁ / s)
    (fun l m => (G.rescaledLine_summable l m).1)
    (fun l m => (G.rescaledLine_summable l m).2) root piv h y i
  have hC := jetKernelOneStep_complete_spatial_bound a g'.value K hK (Real.sqrt (cΓ * s))
    (Real.sqrt_nonneg _) W (fun _ _ => by unfold W jetPositionWeight; positivity)
    pin root piv hl' b N
    (fun _ _ => by unfold b jetPositionWeight; positivity)
    (fun i => hMass i (piv i)) (fun _ => le_rfl) row (c₁ * s)
    (mul_nonneg G.line_pos.le G.scale_pos.le)
    (fun _ _ _ _ => by unfold row jetKernelOneStepParentRow jetKernelOneStepLineWeight; positivity)
    (fun h y i => (hrow h y i).1) (fun h y i => by rw [← hscale]; exact (hrow h y i).2)
    (fun h y u => by
      have hp := jetKernelOneStep_parent_rows_product a g'.value
        (fun t l m => g'.translate t l m) κ s root piv h y u
      have hw := jetKernelOneStep_scaled_weight_gluing a κ s G.kappa_nonneg G.scale_pos root piv h y u
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root piv).symm (y, u)).val
      let C := ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g'.value (fun i => z (Fin.castAdd n i))) h.2.val‖
      let M := ∏ i, b i (y i)
      let L := jetKernelOneStepHistoryLineWeight a κ s h z
      refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq
        ((show (M * L) * C = M * (C * L) by ring).trans ?_)
      convert congrArg (M * ·) hp using 1
      dsimp only [M, row]
      congr 1
      apply Finset.prod_congr
      · ext i
        simp
      · intro i _
        rfl)
  let y (i : Fin n) := x i - x pin
  have hY : y pin = 0 := sub_self _
  have hw : 0 < W α y := by unfold W jetPositionWeight; positivity [G.scale_pos]
  have hP := (summable_mul_left_iff hw.ne').mp
    ((jetKernelOneStep_complete_majorant_external_sum a g'.value K
      (Real.sqrt (cΓ * s)) W pin hC.1).1 α ⟨y, hY⟩)
  let Z := Fin (q + q) → JetLeg × (ℤ × ℤ)
  let e : Z ≃ Z := Equiv.piCongrRight fun _ =>
    Equiv.prodCongr (Equiv.refl JetLeg) (Equiv.addRight (x pin))
  have hE (z : Z) (j : Fin (q + q + n)) :
      jetKernelOneStepOccurrences (e z) α x j =
        ((jetKernelOneStepOccurrences z α y j).1, (jetKernelOneStepOccurrences z α y j).2 + x pin) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [jetKernelOneStepOccurrences, Fin.addCases_left, Fin.append_left]
      rfl
    · simp [jetKernelOneStepOccurrences, y]
  have hprod (z : Z) :
      ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences (e z) α x)‖ =
        ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α y)‖ := by
    simp only [jetKernelOneStepInputProduct, norm_prod, hE]
    exact Finset.prod_congr rfl fun i _ => hK i _ _ _
  have hcov (z : Z) : jetKernelOneStepCovariance g'.value (e z) = jetKernelOneStepCovariance g'.value z := by
    funext i j
    exact g'.translate (x pin) _ _
  have hs : Summable (fun z : Z =>
      ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences (e z) α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g'.value (e z))‖) := by
    refine hP.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    rw [norm_mul, hprod, hcov]
    exact mul_le_mul_of_nonneg_left
      (sourceRGRescaledPairing_cumulant_le_WickMajorant G a ha z) (norm_nonneg _)
  exact e.summable_iff.mp hs

end TiltedIsing.Impl.RG
