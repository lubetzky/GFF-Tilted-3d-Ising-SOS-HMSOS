-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceRootGeometry
public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
public import TiltedIsing.Impl.RG.TorusFirstTreesSourceTaylor
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
import Mathlib.Tactic

/-! # Physical source marks and the regular fibre's rooted leg -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- The finite physical source support determines a size threshold for the
joint-chart argument. The distance threshold and injectivity are uniform
in the character and the choice of torus in the admissible shape class
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUVSourceMarks_cutoff
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (E : Finset TorusFirstTreesPlanarSourceEdge) :
    let cells := (E.biUnion (fun e => {e.val.1, e.val.2})).image Prod.fst
    ∃ N : ℕ, ∀ T : RGTorusShape, T ∈ A.tori → N ≤ (T.scale : ℕ) →
      (∀ x ∈ cells, ∀ u ∈ cells, ‖jetShellSite (u - x)‖ <
        (T.scale : ℝ) / (24 * A.shapeConstant)) ∧
      Function.Injective (fun f : E => rgPlanarEdgeOrbit T f.val.val) := by
  intro cells
  let R := ∑ x ∈ cells, ∑ u ∈ cells, ‖jetShellSite (u - x)‖
  obtain ⟨N, hN⟩ := exists_nat_gt ((24 * A.shapeConstant) * R)
  refine ⟨N, ?_⟩
  intro T hT hlarge
  have hpos : 0 < 24 * A.shapeConstant := mul_pos (by norm_num) A.shapeConstant_pos
  have hd (x : HexCoord) (hx : x ∈ cells) (u : HexCoord) (hu : u ∈ cells) :
      ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * A.shapeConstant) := by
    have hR : ‖jetShellSite (u - x)‖ ≤ R :=
      (Finset.single_le_sum (f := fun v => ‖jetShellSite (v - x)‖) (fun _ _ => norm_nonneg _) hu).trans
        (Finset.single_le_sum (f := fun y => ∑ v ∈ cells, ‖jetShellSite (v - y)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx)
    refine hR.trans_lt ((lt_div_iff₀ hpos).mpr ?_)
    rw [mul_comm]
    exact hN.trans_le (by exact_mod_cast hlarge)
  refine ⟨hd, ?_⟩
  intro f g hfg
  have hmem (f : E) : f.val.val.1.1 ∈ cells ∧ f.val.val.2.1 ∈ cells := by
    constructor <;> apply Finset.mem_image_of_mem Prod.fst
    · exact Finset.mem_biUnion.mpr ⟨f.val, f.property, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨f.val, f.property,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord) := by
    intro x hx u hu he
    by_contra hne
    have hper := torusFirstStep_period_jetShellSite_lower A hT (u - x)
      (QuotientAddGroup.eq_iff_sub_mem.mp he.symm) (sub_ne_zero.mpr (Ne.symm hne))
    have hscale : 0 ≤ (T.scale : ℝ) := by positivity
    have h6 : 0 < 6 * A.shapeConstant := mul_pos (by norm_num) A.shapeConstant_pos
    have hcap : (T.scale : ℝ) / (24 * A.shapeConstant) ≤ (T.scale : ℝ) / (6 * A.shapeConstant) :=
      div_le_div_of_nonneg_left hscale h6 (by linarith [A.shapeConstant_pos])
    exact (not_lt_of_ge hper) ((hd x hx u hu).trans_le hcap)
  obtain ⟨h₁, h₂⟩ := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T
    f.val.property.1 g.val.property.1 f.val.property.2 g.val.property.2 hfg
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext
    (Prod.ext (hinj (hmem f).1 (hmem g).1 (congrArg Prod.fst h₁))
      ((quotientHex_eq_iff _ _ _).mp h₁).2)
    (Prod.ext (hinj (hmem f).2 (hmem g).2 (congrArg Prod.fst h₂))
      ((quotientHex_eq_iff _ _ _).mp h₂).2)

/-- A projected physical source occurrence contributes a unit leg to the
regular fibre mass. The contribution is at the black endpoint of the marked
edge, which fixes a single physical root for the bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUVSourceMarks_one_le_legs
    {T : RGTorusShape} {n : ℕ} (E : Finset FirstSourceEdge)
    (p : Fin n → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (root : Fin n) (f : E)
    (hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∈ torusFirstTreesInputSourceEdges (p root)) :
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis) (torusFirstStepSourceEdge e).1)
    let leg (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ := if x ∈ marks then 1 else 0
    1 ≤ ∑ v, ∑ x ∈ torusFirstTreesInputSupport (p v), leg x := by
  intro marks leg
  let e := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val)
  let x := quotientHex (rgPeriodLattice T.basis) (torusFirstStepSourceEdge f.val).1
  have hx₀ : x = e.1.val := rfl
  have hx : x ∈ rgTorusEdgeOrbitSupport e := by rw [hx₀]; exact Finset.mem_insert_self _ _
  have hmark : x ∈ marks := Finset.mem_image.mpr ⟨f.val, f.property, rfl⟩
  have hin : x ∈ torusFirstTreesInputSupport (p root) := by
    cases hp : p root with
    | inl P =>
      have hmem : e ∈ P.val := by simpa only [hp, torusFirstTreesInputSourceEdges] using hf
      rw [torusFirstTreesInputSupport, rgTorusPatternSupport, rgTorusEdgeFamilySupport]
      exact Finset.mem_biUnion.mpr ⟨e, hmem, hx⟩
    | inr q =>
      have he : e = q.val := by simpa only [hp, torusFirstTreesInputSourceEdges, Finset.mem_singleton] using hf
      simpa only [hp, torusFirstTreesInputSupport, ← he] using hx
  rw [← show leg x = 1 from ite_eq_left hmark]
  exact (Finset.single_le_sum (fun _ _ => bot_le) hin).trans
    (Finset.single_le_sum (f := fun v => ∑ u ∈ torusFirstTreesInputSupport (p v), leg u)
      (fun _ _ => bot_le) (Finset.mem_univ root))

end TiltedIsing.Impl.Transfer
