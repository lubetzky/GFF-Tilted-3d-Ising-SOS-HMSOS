-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarIndexComparison
public import TiltedIsing.Impl.RG.TorusFirstTreesCommonIndexLimit
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # The actual local torus coefficient tends to its planar coefficient -/

@[expose] public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

private theorem chartEdgeWeights_eq (w : LiquidHoneycombWeights)
    (p : TorusFirstTreesPlanarInput) (C : Finset HexCoord) (hc : p.support.image Prod.fst ⊆ C) :
    let ix := torusFirstTreesChartCoordinate C
    (((p.edgesInChart C hc).map fun e => (planeEdgeWeight w (ix e.1) (ix e.2) : ℂ))).prod =
      ∏ e ∈ p.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e := by
  intro ix
  have h := congrArg (fun es : List (HexVertex × HexVertex) =>
    (es.map (rgPlanarBerezinEdgeCoefficient w (fun _ => 1))).prod) (p.edgesInChart_recover C hc)
  simp only [List.map_map,Function.comp_def,Finset.prod_map_toList] at h
  rw [← h]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  obtain ⟨j,hj⟩ := (honeycomb_adj_black_iff _ _).mp (p.edgesInChart_adj C hc e he)
  have hh := rgPlanarBerezinEdgeCoefficient_blackNeighbor w (ix e.1) j
  have hz : ix e.2 = honeycombNeighborCoord (ix e.1) j := congrArg Prod.fst hj
  change (planeEdgeWeight w (ix e.1) (ix e.2) : ℂ) =
    rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (blackVertex (ix e.1),whiteVertex (ix e.2))
  rw [hz]
  exact hh.symm

private theorem commonPieceSourceFactor_eq {root : Bool} {rootCoord : HexCoord} (T : RGTorusShape)
    (i : TorusFirstTreesPlanarRootedIndex root rootCoord) (F : Finset TorusFirstTreesPlanarSourceEdge)
    (source : F → ℂ) (v : Fin (i.inputs.1+1))
    (hi : let H := F.biUnion (fun e => {e.val.1,e.val.2})
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (i.positions H : Set HexCoord)) :
    let H := F.biUnion (fun e => {e.val.1,e.val.2})
    let q := (i.projectInputs H T hi).2 v
    let src := torusFirstTreesProjectedSource T F source
    q.elim (fun P => rgTorusPatternSourceMultiplier P src) (fun e => Complex.exp (src e)-1) =
      (i.inputs.2 v).sourceFactor F source := by
  intro H q src
  let Γ := rgPeriodLattice T.basis
  let V := (Finset.univ.biUnion fun k => (i.inputs.2 k).support) ∪ i.output ∪ H
  have hchart : Set.InjOn (quotientHex Γ) (V : Set HexVertex) := by
    intro x hx z hz he
    exact Prod.ext (hi (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hz)
      (congrArg Prod.fst he)) ((quotientHex_eq_iff Γ x z).mp he).2
  have hp : (i.inputs.2 v).support ⊆ V := fun x hx => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hx⟩))
  have hF e (he : e ∈ F) : e.val.1 ∈ V ∧ e.val.2 ∈ V :=
    ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩)⟩
  exact (i.inputs.2 v).project_sourceFactor_eq T F source V hp hF hchart

/-- Planar zero extension preserves the radius of the finite source
polydisc at every original edge. -/
theorem torusFirstTrees_planarSource_norm_le
    (F : Finset TorusFirstTreesPlanarSourceEdge) (A : F → ℂ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ∀ f, ‖A f‖ ≤ ρ)
    (e : HexVertex × HexVertex) :
    ‖torusFirstTreesPlanarSource F A e‖ ≤ ρ := by
  unfold torusFirstTreesPlanarSource
  by_cases hg : ∃ f : F, f.val.val = e
  · obtain ⟨f,hf⟩ := hg
    rw [Finset.sum_eq_single f]
    · simpa [hf] using hA f
    · intro a _ ha
      have hn : a.val.val ≠ e := fun h => ha (Subtype.ext (Subtype.ext (h.trans hf.symm)))
      simp [hn]
    · intro hn
      exact (hn (Finset.mem_univ f)).elim
  · simp only [not_exists] at hg
    simpa [hg] using hρ

/-- The exact complete source factors have a single bound over the
fixed polydisc, separately for each input of the common index. -/
theorem TorusFirstTreesPlanarInput.sourceFactor_norm_le
    (F : Finset TorusFirstTreesPlanarSourceEdge) (A : F → ℂ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ∀ f, ‖A f‖ ≤ ρ)
    (p : TorusFirstTreesPlanarInput) :
    ‖p.sourceFactor F A‖ ≤
      (p.elim (fun P => Real.exp (ρ*(rgPlanarPatternSize P : ℝ)))
        (fun _ => Real.exp ρ + 1)) := by
  cases p with
  | inl P =>
    unfold TorusFirstTreesPlanarInput.sourceFactor
    simp only [Sum.elim_inl,rgPlanarPatternSourceMultiplier,norm_prod,Complex.norm_exp]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : (∑ e ∈ rgPlanarPatternEdges P, (torusFirstTreesPlanarSource F A e).re) ≤
        ∑ _e ∈ rgPlanarPatternEdges P, ρ :=
      Finset.sum_le_sum (fun e _ =>
        (Complex.re_le_norm _).trans (torusFirstTrees_planarSource_norm_le F A ρ hρ hA e))
    simpa [rgPlanarPatternEdges_card,mul_comm] using hsum
  | inr e =>
    change ‖Complex.exp (torusFirstTreesPlanarSource F A e.val) - 1‖ ≤ Real.exp ρ+1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,Complex.norm_exp]
    exact add_le_add (Real.exp_le_exp.mpr
      ((Complex.re_le_norm _).trans (torusFirstTrees_planarSource_norm_le F A ρ hρ hA e.val))) le_rfl

set_option backward.isDefEq.respectTransparency false in
/-- The gauge-removed torus coefficient on each fixed common index
converges uniformly in the twist and source polydisc to the planar combined
cumulant. The formula includes the exact source factors and edge
weights, and is independent of the auxiliary planar fat selection. -/
theorem torusFirstTrees_actualCommonPiece_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (D : TorusFirstStepCutoff) (hprofile : D.profile = firstParametersProfile)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (fat : Fin (i.inputs.1+1) → Bool)
    (hi : let H := F.biUnion (fun e => {e.val.1,e.val.2})
      ∀ m, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T m).basis))
        (i.positions H : Set HexCoord))
    (ε : ℝ) (hε : 0 < ε) :
    let H := F.biUnion (fun e => {e.val.1,e.val.2})
    let R := torusFirstStepModeCoordinates
    let out (j : Fin (2*d)) := let z := torusFirstTreesPlanarChartOutput site j
      (R.symm z.1,z.2)
    let p := i.inputs.2
    let w := D.cutoff.weights
    let rB := c/Real.sqrt D.cutoff.d.1
    let rW := c*Real.sqrt D.cutoff.d.1
    ∃ N : ℕ, ∀ m ≥ N, ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ source : F → ℂ, (∀ f, ‖source f‖ ≤ ρ) →
      let coefficient v := (p v).bareCoefficient A β ξ *
        (∏ e ∈ (p v).edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e) *
          (p v).sourceFactor F source
      let Γ := rgPeriodLattice (T m).basis
      let P v := ((i.projectInputs H (T m) (hi m)).2 v).elim id torusFirstTreesFreeSourcePattern
      let b v := ((i.projectInputs H (T m) (hi m)).2 v).elim
        (fun P => (A.torusCoefficient β ξ (T m) (hT m) P : ℂ)) (fun _ => 1)
      let src := torusFirstTreesProjectedSource (T m) F source
      let q v := ((i.projectInputs H (T m) (hi m)).2 v).elim
        (fun P => rgTorusPatternSourceMultiplier P src) (fun e => Complex.exp (src e)-1)
      let X v := torusFirstTreesPhysicalSiteInput D y rB rW (quotientHex Γ ∘ out)
        (P v) (torusFirstTreesPatchInputSign (P v) * b v *
          (∏ e ∈ (P v).val, rgBerezinEdgeCoefficient (T m) w y e) * q v)
      let phase := (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
        (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j))⁻¹
      ‖phase * (monomialBasis d).coord U (gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalSiteCovariance (T m) D.cutoff y) X) -
        (monomialBasis d).coord U (firstSourceCombinedCumulant L M D.cutoff D.profile.toFun
          D.cutoff.d.1 c site (fun v => (p v).combined (fat v)) coefficient)‖ < ε := by
  intro H R out p w rB rW
  let C := i.positions H
  let ix := torusFirstTreesChartCoordinate C
  have hsub v : (p v).support.image Prod.fst ⊆ C := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨x,Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hx⟩)),rfl⟩
  let edges v := (p v).edgesInChart C (hsub v)
  let K v := ((edges v).map (fun e => (planeEdgeWeight w (ix e.1) (ix e.2) : ℂ))).prod
  have hK v : K v = ∏ e ∈ (p v).edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e :=
    chartEdgeWeights_eq w (p v) C (hsub v)
  let s v := (-1 : ℂ)^(edges v).length
  let bnd (v : Fin (i.inputs.1+1)) :=
    (p v).elim (fun P => Real.exp (ρ*(rgPlanarPatternSize P : ℝ))) (fun _ => Real.exp ρ + 1)
  let Λ : ℝ := ∏ v, bnd v
  have hΛ : 0 < Λ := by
    apply Finset.prod_pos
    intro v _
    unfold bnd
    cases p v <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> positivity
  obtain ⟨N,hN⟩ := torusFirstTrees_commonIndex_localUniform A T hT hscale
    β hβ ξ hξ i H hi D out rB rW s U (ε/Λ) (div_pos hε hΛ)
  refine ⟨N,?_⟩
  intro m hm y hy₀ hy₁ hy₂ source hsource coefficient Γ P b src q X phase
  let scale v := (p v).sourceFactor F source
  have hsourceScale : ‖∏ v, scale v‖ ≤ Λ := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ =>
      (p v).sourceFactor_norm_le F source ρ hρ hsource)
  have hproj v := (p v).edgesInChart_project_perm C (hsub v) (T m)
    (i.inputSupport_injective H Γ (hi m) v)
  have hlen v : torusFirstTreesPatchInputSign (P v) = (-1 : ℂ)^(edges v).length := by
    have h := (hproj v).length_eq
    have hp : P v = ((p v).project (T m) (i.inputSupport_injective H Γ (hi m) v)).elim id
        torusFirstTreesFreeSourcePattern := rfl
    rw [hp]
    simpa only [torusFirstTreesPatchInputSign,rgTorusPatternSize,List.length_map,
      Finset.length_toList,edges] using congrArg (fun k : ℕ => (-1:ℂ)^k) h.symm
  have hsrc v : q v = (p v).sourceFactor F source :=
    commonPieceSourceFactor_eq (T m) i F source v (hi m)
  have htorus := hN m hm y hy₀ hy₁ hy₂
  dsimp only at htorus
  have hplan := torusFirstTrees_planarCombinedCumulant_eq_signedChart L M D hprofile c site C p fat hsub coefficient
  dsimp only at hplan
  have hcg := congrArg ((monomialBasis d).coord U) hplan
  rw [initialEndpoint_diagonal_coordinate] at hcg
  rw [← hcg]
  let ph := ∏ j ∈ U, torusFirstTreesPlanarOutputSign j
  have hunit : ‖ph‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro j _
    unfold torusFirstTreesPlanarOutputSign
    split_ifs <;> simp
  let χ := (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j))⁻¹
  let G := torusFirstTreesPhysicalSiteCovariance (T m) D.cutoff y
  let chart := R ∘ ix
  let g := firstIntegrationFastKernel D.cutoff
  let E := firstIntegrationExternalKernel w D.profile.toFun (2*D.cutoff.d.1) 0
  let word v := (edges v).flatMap fun a => [(a.1,true),(a.2,false)]
  let G' : Matrix (Fin (Fintype.card {x // x ∈ C})) (Fin (Fintype.card {x // x ∈ C})) ℂ :=
    Matrix.of fun j k => g (chart j-chart k)
  let V v := torusFirstTreesPhysicalSiteInput D y rB rW (quotientHex Γ ∘ out) (P v)
    (s v * b v * ∏ e ∈ (P v).val, rgBerezinEdgeCoefficient (T m) w y e)
  let Y v := torusFirstTreesLocalConnectedInput chart (torusFirstTreesPlanarChartOutput site)
    rB rW (word v) ((s v * (p v).bareCoefficient A β ξ)*K v) E
  let Y' v := torusFirstTreesLocalConnectedInput chart (torusFirstTreesPlanarChartOutput site)
    rB rW (word v) (s v * coefficient v) E
  have ht : ‖χ * (monomialBasis d).coord U (gaussianCovarianceJointCumulant G V) -
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant G' Y)‖ < ε/Λ := by
    have hout : (fun j => (R (out j).1,(out j).2)) = torusFirstTreesPlanarChartOutput site := by
      funext j
      exact Prod.ext (R.apply_symm_apply _) rfl
    have hh : ‖χ * (monomialBasis d).coord U (gaussianCovarianceJointCumulant G V) -
        torusFirstTreesLocalConnectedPiece chart (fun j => (R (out j).1,(out j).2)) rB rW
          word (fun v => (s v * (p v).bareCoefficient A β ξ)*K v) g E U‖ < ε/Λ :=
      htorus
    rw [hout] at hh
    exact hh
  have hX : X = fun v => scale v • V v := by
    funext v
    unfold X V torusFirstTreesPhysicalSiteInput
    rw [hlen,hsrc,smul_smul]
    congr 1
    dsimp only [scale,s]
    ring
  have hY : Y' = fun v => scale v • Y v := by
    funext v
    unfold Y' Y torusFirstTreesLocalConnectedInput
    rw [smul_smul]
    congr 1
    dsimp only [coefficient,scale]
    rw [hK]
    ring
  change ‖(ph * χ) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant G X) -
    ph * (monomialBasis d).coord U (gaussianCovarianceJointCumulant G' Y')‖ < ε
  rw [mul_assoc,← mul_sub,norm_mul,hunit,one_mul,hX,hY]
  refine (torusFirstTrees_scaledConnectedDifference_le G G' V Y χ scale U Λ hsourceScale).trans_lt ?_
  exact (mul_lt_mul_of_pos_left ht hΛ).trans_eq (by field_simp)

end TiltedIsing.Impl.RG
