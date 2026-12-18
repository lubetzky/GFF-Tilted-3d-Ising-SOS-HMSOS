-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAssembledBlockBudget
public import TiltedIsing.Impl.RG.ReferencePlanarShellVariationWeightScale
import TiltedIsing.Impl.RG.ReferencePlanarSourceFreeMass
import Mathlib.Tactic

/-! # Source-free ultraviolet shell variation -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- At nonnegative shell scales, every incoming planar block of the
source-free comparison has finite capped weighted variation.
The shell increment consequently satisfies the explicit block budget. -/
theorem referencePlanar_p115_sourceFree_shellIncrement_weightedVariation_le
    (w : ℝ) (hw : 0 < w) (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < Cmix ∧ 0 < Bmix ∧ 0 < κ₀ ∧
    ∀ {r d : ℕ} [Nonempty (Fin (r+0))]
    (R : ℝ) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (M : ℕ) (h : ℤ) (N : ℕ) (hh : h + (N : ℤ) ≤ M) (hh₀ : 0 ≤ h)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin 0) (δ σw : ℝ) (hσw : 0 < σw),
    let χ : Fin 0 → Bool := Fin.elim0
    let A := referenceUV_incomingFamilies (r := r) (q := 0)
    let L := w * R
    let hL := mul_pos hw hR
    letI : Fact (0 < R) := ⟨hR⟩
    letI : Fact (0 < L) := ⟨hL⟩
    let s := (2 : ℝ)^h
    letI : Fact (0 < σw*L) := ⟨mul_pos hσw hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    let torus := referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+N) j -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h N j
    let plane := referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+N) j -
      referencePlanar_widthCoefficient (r := r) w χ α h N j
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let weight (x : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :=
      referenceUV_torusSteinerWeight (σw*L) δ (fun i => σw • x i)
    1 ≤ L → cstar ≤ L*s → σw ≤ min 1 s → 0 ≤ δ → δ ≤ κ₀ →
    let budget (S : A) := referencePlanar_p115_assembledBlockBudget
      C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val
      (referenceUV_incomingBlockEnumeration (r := r) (q := 0) S.val (referenceUV_incomingFamily_full S))
      (referencePlanar_incomingFamily_nonempty (r := r) (q := 0) S) χ u α
    (∫⁻ x, weight x ∂(torus - wrap plane).variation) ≤ ∑ S ∈ A.attach, budget S := by
  classical
  obtain ⟨κ, hκ, hmass⟩ := referencePlanar_p115_sourceFree_cappedMass_lt_top w hw
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hCmix, hBmix, hκ₀, hblock⟩ :=
    referencePlanar_p115_torusBlockPair_sub_historyPair_le_of_finiteMass cstar (min κ cmax) hcstar (lt_min hκ hcmax)
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, min κ₀ (κ/2),
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap.trans (min_le_right _ _), hC₃, hB₃, hc₃, hCmix, hBmix,
    lt_min hκ₀ (half_pos hκ), ?_⟩
  intro r d instOcc R hR hR₁ M h N hh hh₀ u α j δ σw hσw χ A L hL s v torus plane wrap weight
    hL₁ hstop hσws hδ hδ₀ budget
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  letI : Fact (0 < σw*L) := ⟨mul_pos hσw hL⟩
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hv : Continuous v := (hpot R hR hR₁).continuous
  have hreserve : δ+c₂/2 ≤ κ := by
    have hδκ := hδ₀.trans (min_le_right κ₀ (κ/2))
    have hc₂κ := hcap.trans (min_le_left κ cmax)
    linarith
  have hfinite (r' q' f' : ℕ) (hq' : q' = 0) (χ' : Fin q' → Bool)
      (β : Fin f' → Bool × Bool) (j₀ : Fin f' ⊕ Fin q') :
      (∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2) (fun k => σw • x k)
        ∂(referencePlanar_widthCoefficient (r := r') w χ' β h N j₀).variation) < ⊤ := by
    subst q'
    have hχ : χ' = (Fin.elim0 : Fin 0 → Bool) := Subsingleton.elim _ _
    rw [hχ]
    exact hmass h hh₀ N r' f' β j₀ σw (δ+c₂/2) hσw.le
      (hσws.trans (min_le_left 1 s)) (by linarith) hreserve
  refine referencePlanar_p115_shellIncrement_weightedVariation_le_of_blockBounds_at_weightScale
    (r := r) (q := 0) w R hw hR hR₁ M h N hh χ u α j δ σw hσw budget ?_
  intro S G hG hGw
  let layout := referenceUV_incomingBlockEnumeration (r := r) (q := 0) S.val (referenceUV_incomingFamily_full S)
  have hS := referencePlanar_incomingFamily_nonempty (r := r) (q := 0) S
  have hhM : h ≤ M := (le_add_of_nonneg_right (Int.natCast_nonneg N)).trans hh
  apply hblock (r := r) (q := 0) w L hL M h σw N hL₁ hhM hstop hσw (hσws.trans (min_le_right 1 s)) δ hδ
    (hδ₀.trans (min_le_left κ₀ (κ/2))) v hv S.val layout hS χ u α j ?_ G hG hGw
  intro i β j₀
  let a := (Fintype.equivFin S.val).symm i
  have hq : layout.sourceOrder a = 0 := by
    by_contra hn
    exact Fin.elim0 (layout.sourceLabels a ⟨0, Nat.pos_of_ne_zero hn⟩)
  exact hfinite _ _ _ hq _ β j₀

end TiltedIsing.Impl.RG
