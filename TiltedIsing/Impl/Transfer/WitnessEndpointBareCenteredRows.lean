-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedRows
import Mathlib.Tactic

/-! # A common lift of the first-integrated insertion in source coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Pin the planar lift of an ordered insertion row at the distinguished
source before choosing an occurrence family or its pivot. The signed fibre
sums recover the actual finite-volume insertion, and every pivot can use
the same lift in the anchored norm (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareCenteredRow_of_anchoredNorm
    {T : RGTorusShape} {sites d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra sites) (hY : SpatialKernelColourBalanced out Y)
    (xQ : QuotientHexVertex (rgPeriodLattice T.basis)) (x₀ : HexCoord)
    (hx₀ : (x₀ : HexCoord ⧸ rgPeriodLattice T.basis) = xQ.1)
    (lift : Fin (2 * sites) → HexCoord)
    (hlift : ∀ j, (lift j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (α₀ c₀ cMark κ c s : ℝ) (hcMark : 0 < cMark) (hcm : 2 * cMark ≤ c₀)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s)
    (ha : (2 * κ + c) * Real.sqrt s ≤ α₀)
    (m : ℕ) (hmpos : 0 < m) (hsize : m ≤ 2 * sites) (hroot : Even m) :
    let Γ := torusFirstStepModePeriodLattice T
    let origin := -torusFirstStepModeCoordinates x₀
    let Broot := singleInsertionNorm out α₀ c₀ xQ Y / (s ^ 2 * cMark ^ m)
    ∃ marked : (Fin m → JetLeg) → (Fin m → ℤ × ℤ) → ℂ,
      (∀ v : Fin m → JetLeg × Q[Γ],
        let fibre := {w : Fin m → JetLeg × (ℤ × ℤ) //
          (fun j => ((w j).1, (((w j).2 + origin : ℤ × ℤ) : Q[Γ]))) = v}
        HasSum (fun w : fibre => marked (fun j => (w.val j).1) (fun j => (w.val j).2))
          (∑ i : WitnessBareSiteWords sites, if witnessBareSiteWord out i = List.ofFn v then
            witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
              (Real.sqrt cut.cutoff.d.1) out Y i else 0) ∧
        Summable (fun w : fibre => ‖marked (fun j => (w.val j).1) (fun j => (w.val j).2)‖)) ∧
      ∀ pin : Fin m,
        let mass (v : Fin m → JetLeg × (ℤ × ℤ)) :=
          (s ^ 2)⁻¹ * (jetPositionWeight (κ + c) s (fun i => (v i).2 - (v pin).2) *
            jetKernelOneStepLineWeight κ s (-(v pin).2)) *
            ‖marked (fun i => (v i).1) (fun i => (v i).2)‖
        Summable mass ∧ (∑' v, mass v) ≤ Broot := by
  intro Γ origin Broot
  obtain ⟨row, hrow, hmass⟩ := witnessEndpoint_bareSignedRows_of_anchoredNorm
    y cut out grid p Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark κ c
    s hcMark.le hcm hκ hc hs ha
  let l : Fin (2 * sites) := ⟨m - 1, by omega⟩
  have hl : l.val + 1 = m := by dsimp [l]; omega
  let e := finCongr hl
  let E : (Fin m → JetLeg × (ℤ × ℤ)) ≃ (Fin (l.val + 1) → JetLeg × (ℤ × ℤ)) :=
    { toFun := fun v j => ((v (e j)).1, (v (e j)).2 + origin)
      invFun := fun w j => ((w (e.symm j)).1, (w (e.symm j)).2 - origin)
      left_inv := fun v => funext fun j => by simp
      right_inv := fun w => funext fun j => by simp }
  let marked (α : Fin m → JetLeg) (z : Fin m → ℤ × ℤ) := row l (E fun j => (α j, z j))
  refine ⟨marked, ?_, ?_⟩
  · intro v fibre
    let project (w : Fin (l.val + 1) → JetLeg × (ℤ × ℤ)) :=
      fun j => ((w j).1, ((w j).2 : Q[Γ]))
    let F : fibre ≃ {w // project w = v ∘ e} :=
      { toFun := fun w => ⟨E w.val, congrArg (fun f => f ∘ e) w.property⟩
        invFun := fun w => ⟨E.symm w.val, funext fun j => by
          change ((w.val (e.symm j)).1, (((w.val (e.symm j)).2 - origin + origin :
            ℤ × ℤ) : Q[Γ])) = v j
          simpa only [sub_add_cancel, Function.comp_apply, Equiv.apply_symm_apply]
            using congrFun w.property (e.symm j)⟩
        left_inv := fun _ => Subtype.ext (E.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (E.apply_symm_apply _) }
    have hevenLength : Even (l.val + 1) := hl.symm ▸ hroot
    obtain ⟨hsigned, habs⟩ := hrow l hevenLength (v ∘ e)
    have hword : List.ofFn (v ∘ e) = List.ofFn v := (List.ofFn_congr hl.symm v).symm
    rw [hword] at hsigned
    exact ⟨F.hasSum_iff.mpr hsigned, F.summable_iff.mpr habs⟩
  · intro pin
    let piv (j : Fin (2 * sites)) : Fin (j.val + 1) :=
      if h : j = l then h.symm ▸ e.symm pin else 0
    have hpiv : piv l = e.symm pin := by simp [piv]
    obtain ⟨hsum', hle⟩ := hmass piv
    let W (j : Fin (2 * sites)) (v : Fin (j.val + 1) → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * (jetPositionWeight (κ + c) s (fun i => (v i).2 - (v (piv j)).2) *
        jetKernelOneStepLineWeight κ s (origin - (v (piv j)).2)) * ‖row j v‖
    let mass (v : Fin m → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * (jetPositionWeight (κ + c) s (fun i => (v i).2 - (v pin).2) *
        jetKernelOneStepLineWeight κ s (-(v pin).2)) *
        ‖marked (fun i => (v i).1) (fun i => (v i).2)‖
    have hmass_eq (v : Fin m → JetLeg × (ℤ × ℤ)) : W l (E v) = mass v := by
      let f (i : Fin m) := (v i).2 - (v pin).2
      have hdiam : jetPositionDiameter (f ∘ e) = jetPositionDiameter f := by
        apply le_antisymm (jetPositionDiameter_comap_le f e)
        simpa only [Function.comp_def, Equiv.apply_symm_apply] using
          jetPositionDiameter_comap_le (f ∘ e) e.symm
      simp only [W, E, Equiv.coe_fn_mk, hpiv, Equiv.apply_symm_apply,
        add_sub_add_right_eq_sub, mass, marked]
      rw [show origin - ((v pin).2 + origin) = -(v pin).2 by abel]
      congr 2
      unfold jetPositionWeight
      rw [show jetPositionDiameter (fun i => (v (e i)).2 - (v pin).2) =
        jetPositionDiameter (fun i => (v i).2 - (v pin).2) from hdiam]
    have hW : Summable (W l) := hsum' l
    have hWE : Summable (W l ∘ E) := E.summable_iff.mpr hW
    have habs : Summable mass := hWE.congr hmass_eq
    have hbound : (∑' v, mass v) ≤ Broot := by
      have hpos : 0 < s ^ 2 * cMark ^ m := by positivity
      apply (le_div_iff₀ hpos).mpr
      have heq : (∑' v, mass v) = ∑' v, W l v := by
        simpa only [hmass_eq] using E.tsum_eq (W l)
      rw [← mul_comm, heq, ← hl]
      have hnonneg (j : Fin (2 * sites)) : 0 ≤ (s ^ 2 * cMark ^ (j.val + 1)) * (∑' v, W j v) :=
        mul_nonneg (by positivity) (tsum_nonneg fun _ => by
          unfold W jetPositionWeight jetKernelOneStepLineWeight
          positivity)
      exact (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ l)).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans hle)
    exact ⟨habs, hbound⟩

/-- The same signed row is used for every occurrence selection of this degree.
All inputs to the choice concern the insertion and its anchor. -/
@[expose] noncomputable def witnessEndpointBareCenteredRow
    {T : RGTorusShape} {sites d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra sites) (hY : SpatialKernelColourBalanced out Y)
    (xQ : QuotientHexVertex (rgPeriodLattice T.basis)) (x₀ : HexCoord)
    (hx₀ : (x₀ : HexCoord ⧸ rgPeriodLattice T.basis) = xQ.1)
    (lift : Fin (2 * sites) → HexCoord)
    (hlift : ∀ j, (lift j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (α₀ c₀ cMark κ c s : ℝ) (hcMark : 0 < cMark) (hcm : 2 * cMark ≤ c₀)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s)
    (ha : (2 * κ + c) * Real.sqrt s ≤ α₀)
    (m : ℕ) (hmpos : 0 < m) (hsize : m ≤ 2 * sites) (hroot : Even m)
    (α : Fin m → JetLeg) (z : Fin m → HexCoord) : ℂ :=
  (witnessEndpoint_bareCenteredRow_of_anchoredNorm y cut out grid p Y hY xQ x₀ hx₀
    lift hlift α₀ c₀ cMark κ c s hcMark hcm hκ hc hs ha m hmpos hsize hroot).choose α z

/-- Changing the indexing proof for the ordered marked row preserves its coefficients. -/
theorem witnessEndpointBareCenteredRow_reindex
    {T : RGTorusShape} {sites d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra sites) (hY : SpatialKernelColourBalanced out Y)
    (xQ : QuotientHexVertex (rgPeriodLattice T.basis)) (x₀ : HexCoord)
    (hx₀ : (x₀ : HexCoord ⧸ rgPeriodLattice T.basis) = xQ.1)
    (lift : Fin (2 * sites) → HexCoord)
    (hlift : ∀ j, (lift j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (α₀ c₀ cMark κ c s : ℝ) (hcMark : 0 < cMark) (hcm : 2 * cMark ≤ c₀)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s)
    (ha : (2 * κ + c) * Real.sqrt s ≤ α₀)
    {m m' : ℕ} (h : m = m')
    (hm : 0 < m) (hsize : m ≤ 2 * sites) (heven : Even m)
    (hm' : 0 < m') (hsize' : m' ≤ 2 * sites) (heven' : Even m')
    (α : Fin m → JetLeg) (z : Fin m → HexCoord) :
    witnessEndpointBareCenteredRow y cut out grid p Y hY xQ x₀ hx₀
      lift hlift α₀ c₀ cMark κ c s hcMark hcm hκ hc hs ha m' hm' hsize' heven'
      (α ∘ (finCongr h).symm) (z ∘ (finCongr h).symm) =
    witnessEndpointBareCenteredRow y cut out grid p Y hY xQ x₀ hx₀
      lift hlift α₀ c₀ cMark κ c s hcMark hcm hκ hc hs ha m hm hsize heven α z := by
  subst m'
  rfl

end TiltedIsing.Impl.Transfer
