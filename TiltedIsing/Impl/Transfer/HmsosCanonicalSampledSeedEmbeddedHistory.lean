-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedRegularEstimate
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedLiftReadout
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
import Mathlib.Tactic

/-! # The embedding restriction in the signed ultraviolet history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The planar input cells used in the mixed regular-fibre embedding test. -/
@[expose] noncomputable def hmsosSampledUVInputCells {n : ℕ}
    (p : Fin n → TorusFirstTreesPlanarInput) : Finset HexCoord :=
  (Finset.univ.biUnion fun v => (p v).support).image Prod.fst

/-- A lift excluded by the regular-fibre embedding test spends the same
spatial weight as a source-evaluation discrepancy. The test uses only the
input cells. Its rate is fixed by the shape systole (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVInputCollision_le_treeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput) (hp : ∀ v, (p v).support.Nonempty)
    (c : ℝ) (hc : 0 ≤ c)
    (hcoll : ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (hmsosSampledUVInputCells p : Set HexCoord)) :
    let site v := (p v).support.image Prod.fst
    let line l := finsetPairDist torusFirstStepHexNorm (site (src l)) (site (dst l)) 0
    let diam v := finsetDiam torusFirstStepHexNorm (site v)
    Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) ≤
      (∏ l, Real.exp (c * Real.sqrt (line l))) * ∏ v, Real.exp (c * Real.sqrt (diam v)) := by
  intro site line diam
  obtain ⟨x, hx, y, hy, hq, hne⟩ :
      ∃ x ∈ hmsosSampledUVInputCells p, ∃ y ∈ hmsosSampledUVInputCells p,
        QuotientAddGroup.mk' (rgPeriodLattice T.basis) x =
          QuotientAddGroup.mk' (rgPeriodLattice T.basis) y ∧ x ≠ y := by
    by_contra h
    exact hcoll fun x hx y hy he => by
      by_contra hne
      exact h ⟨x, hx, y, hy, he, hne⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
  have hp' : u.1 - v.1 ∈ rgPeriodLattice T.basis := QuotientAddGroup.eq_iff_sub_mem.mp hq
  have hsys := torusFirstStep_systole_momentumNorm F hT _ hp' (sub_ne_zero.mpr hne)
  change (T.scale : ℝ) / (6 * F.shapeConstant) ≤ torusFirstStepHexNorm (u.1 - v.1) at hsys
  have hpath : torusFirstStepHexNorm (u.1 - v.1) ≤ 2 * ((∑ l, line l) + ∑ v, diam v) := by
    simpa only [site, line, diam, sub_zero, add_zero] using
      wickSpanningTree_setPathBound torusFirstStepHexNorm torusFirstStepHexNorm_nonneg
        torusFirstStepHexNorm_add_le torusFirstStepHexNorm_neg S hS src dst hends site
        (fun _ => 0) (fun l => ⟨(hp (src l)).image _, (hp (dst l)).image _⟩)
        i j (Finset.mem_image_of_mem Prod.fst hi) (Finset.mem_image_of_mem Prod.fst hj)
  have hline (l) : 0 ≤ line l := finsetPairDist_nonneg torusFirstStepHexNorm_nonneg _ _ _
  have hdiam (v) : 0 ≤ diam v := finsetDiam_nonneg torusFirstStepHexNorm_nonneg _
  have hscale : (T.scale : ℝ) / (24 * F.shapeConstant) ≤ (∑ l, line l) + ∑ v, diam v := by
    have hshape := F.shapeConstant_pos
    have hfour : (T.scale : ℝ) / (6 * F.shapeConstant) =
        4 * ((T.scale : ℝ) / (24 * F.shapeConstant)) := by ring
    rw [hfour] at hsys
    linarith [show 0 ≤ (T.scale : ℝ) / (24 * F.shapeConstant) by positivity]
  have hsqrt : Real.sqrt ((∑ l, line l) + ∑ v, diam v) ≤
      (∑ l, Real.sqrt (line l)) + ∑ v, Real.sqrt (diam v) :=
    (real_sqrt_add_le_add_sqrt (Finset.sum_nonneg fun l _ => hline l)
      (Finset.sum_nonneg fun v _ => hdiam v)).trans
      (add_le_add (real_sqrt_sum_le_sum_sqrt Finset.univ line hline)
        (real_sqrt_sum_le_sum_sqrt Finset.univ diam hdiam))
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hscale).trans hsqrt) hc)

/-- Translating all lifted inputs by a common period preserves the
regular-fibre embedding test on their uncoloured cells. -/
theorem hmsosSampledUVInputCells_injOn_translate_iff
    (Γ : AddSubgroup HexCoord) {n : ℕ} (p : Fin n → TorusFirstTreesPlanarInput)
    (a : HexCoord) :
    Set.InjOn (QuotientAddGroup.mk' Γ)
      (hmsosSampledUVInputCells (fun v => hmsosSampledUVTranslateInput a (p v)) : Set HexCoord) ↔
    Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells p : Set HexCoord) := by
  have hc : hmsosSampledUVInputCells (fun v => hmsosSampledUVTranslateInput a (p v)) =
      (hmsosSampledUVInputCells p).image (fun x => x + a) := by
    unfold hmsosSampledUVInputCells
    simp only [sampledUVTranslateInput_support, Finset.biUnion_image,
      Finset.image_image, Function.comp_def, translateHex]
  rw [hc]
  constructor
  · intro h x hx y hy hxy
    have he := h (Finset.mem_image_of_mem (fun x => x + a) hx)
      (Finset.mem_image_of_mem (fun x => x + a) hy) (by simp only [map_add, hxy])
    exact add_right_cancel he
  · intro h x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    simp only [map_add, add_right_cancel_iff] at hxy
    exact congrArg (· + a) (h hu hv hxy)

set_option backward.isDefEq.respectTransparency false in
/-- The centered source comparison for one positive-degree history on
the embedded planar fibre. A rejected lift spends the spatial weight
of the original selected tree. The absolute planar row is summed
before the common rate is applied, and the incidence cost remains
linear in the number of vertices (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVEmbeddedOutputRow_le_of_relativeMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r m : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hp : ∀ v, (p v).support.Nonempty)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (root : Fin (r + 1)) (f : E) (hf : torusFirstStepSourceEdge f.val ∈ (p root).edges)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) (c : ℝ) (hc : 0 ≤ c) (K : ℂ) :
    let Γ := rgPeriodLattice T.basis
    let I := (Fin (r + 1) → Γ) × (Fin (m + 1) → Γ)
    ∀ (k : I → ℂ), Summable (fun i => ‖k i‖) →
      let lift (i : I) v := hmsosSampledUVTranslateInput ((i.1 v - i.1 root : Γ).val) (p v)
      let site i v := (lift i v).support.image Prod.fst
      let line i l := finsetPairDist torusFirstStepHexNorm (site i (src l)) (site i (dst l)) 0
      let diam i v := finsetDiam torusFirstStepHexNorm (site i v)
      let cost i := (∏ l, Real.exp (c * Real.sqrt (line i l))) *
        ∏ v, Real.exp (c * Real.sqrt (diam i v))
      let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
      let mass i := cost i * (M * ‖k i‖)
      Summable mass →
      let q v := (p v).project T (hi v)
      let torus (B : CoefficientRgFiniteSource E) := ∏ v, (q v).elim
        (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
        (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
      let row (d : (Fin (r + 1) → Γ) × (Fin (m + 2) → Γ)) :=
        let P v := hmsosSampledUVTranslateInput (d.1 v).val (p v)
        if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
          hmsosSampledUVPlanarSourceIncrement E A P *
            k (fun v => d.1 v - d.2 0, fun j => d.2 j.succ - d.2 0)
        else 0
      let rate := Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
      Summable (fun d => ‖row d‖) ∧
        rate * ‖(torus A - torus 0) * K - ∑' d, row d‖ ≤
          M * (rate * ‖K - ∑' i, k i‖) +
            (((r + 1 : ℕ) : ℝ) * E.card + 2) * ∑' i, mass i := by
  intro Γ I k hk lift site line diam cost M mass hm q torus row rate
  let good (i : I) := Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells (lift i) : Set HexCoord)
  let keep (i : I) := if good i then k i else 0
  let drop (i : I) := if good i then 0 else k i
  have hkeep (i : I) : ‖keep i‖ ≤ ‖k i‖ := by unfold keep; split <;> simp
  have hdrop (i : I) : ‖drop i‖ ≤ ‖k i‖ := by unfold drop; split <;> simp
  have hsKeep : Summable (fun i => ‖keep i‖) := hk.of_nonneg_of_le (fun _ => norm_nonneg _) hkeep
  have hsDrop : Summable (fun i => ‖drop i‖) := hk.of_nonneg_of_le (fun _ => norm_nonneg _) hdrop
  have hM : 0 ≤ M := by
    have := (hmsosSampledUVSourceIncrements_le_projectedMajorant T E ρ hρ A hA p hi).1
    exact (norm_nonneg _).trans this
  let b i := cost i * (M * ‖keep i‖)
  have hb₀ (i : I) : 0 ≤ b i := by unfold b cost; positivity
  have hb (i : I) : b i ≤ mass i := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hkeep i) hM) (by unfold cost; positivity)
  let d i := cost i * (M * ‖drop i‖)
  have hd₀ (i : I) : 0 ≤ d i := by unfold d cost; positivity
  have hd (i : I) : d i ≤ mass i := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hdrop i) hM) (by unfold cost; positivity)
  have hsb := hm.of_nonneg_of_le hb₀ hb
  have hsd := hm.of_nonneg_of_le hd₀ hd
  have hcost (i : I) : M * (rate * ‖drop i‖) ≤ d i := by
    by_cases hg : good i
    · simp only [drop, hg, ite_true, norm_zero, mul_zero]
      exact hd₀ i
    · have hne v : (lift i v).support.Nonempty := by
        unfold lift
        rw [sampledUVTranslateInput_support]
        exact (hp v).image _
      have hw : rate ≤ cost i :=
        hmsosSampledUVInputCollision_le_treeReserve F T hT S hS src dst hends (lift i) hne c hc hg
      rw [mul_left_comm M]
      exact mul_le_mul_of_nonneg_right hw (mul_nonneg hM (norm_nonneg _))
  have hremoved : M * (rate * ‖∑' i, drop i‖) ≤ ∑' i, d i := by
    calc
      _ ≤ M * (rate * ∑' i, ‖drop i‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsDrop) (Real.exp_nonneg _)) hM
      _ = ∑' i, M * (rate * ‖drop i‖) := by simp only [tsum_mul_left]
      _ ≤ _ := ((hsDrop.mul_left rate).mul_left M).tsum_le_tsum hcost hsd
  have hkeepSum : (∑' i, k i) = (∑' i, keep i) + ∑' i, drop i := by
    rw [← hsKeep.of_norm.tsum_add hsDrop.of_norm]
    apply tsum_congr
    intro i
    by_cases hg : good i <;> simp [keep, drop, hg]
  have hwind : M * (rate * ‖K - ∑' i, keep i‖) ≤
      M * (rate * ‖K - ∑' i, k i‖) + ∑' i, d i := by
    rw [show K - (∑' i, keep i) = (K - ∑' i, k i) + ∑' i, drop i by rw [hkeepSum]; ring]
    calc
      _ ≤ M * (rate * (‖K - ∑' i, k i‖ + ‖∑' i, drop i‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)) hM
      _ ≤ _ := by rw [mul_add, mul_add]; exact add_le_add le_rfl hremoved
  have hrow (d : (Fin (r + 1) → Γ) × (Fin (m + 2) → Γ)) :
      row d = hmsosSampledUVPlanarSourceIncrement E A
        (fun v => hmsosSampledUVTranslateInput (d.1 v).val (p v)) *
        keep (fun v => d.1 v - d.2 0, fun j => d.2 j.succ - d.2 0) := by
    let i : I := (fun v => d.1 v - d.2 0, fun j => d.2 j.succ - d.2 0)
    have he (v : Fin (r + 1)) :
        hmsosSampledUVTranslateInput (d.1 root).val (lift i v) =
          hmsosSampledUVTranslateInput (d.1 v).val (p v) := by
      rw [show (d.1 v).val = ((i.1 v - i.1 root : Γ).val) + (d.1 root).val by
        simp only [i, sub_sub_sub_cancel_right, AddSubgroup.coe_sub]; abel]
      exact sampledUVTranslateInput_add _ _ _
    have hi' := hmsosSampledUVInputCells_injOn_translate_iff Γ (lift i) (d.1 root).val
    simp only [he] at hi'
    change row d = _ * keep i
    by_cases hg : good i
    · simp only [row, keep, ite_eq_left hg, ite_eq_left (hi'.mpr hg), i]
    · simp only [row, keep, ite_eq_right hg, ite_eq_right (fun ht => hg (hi'.mp ht)), mul_zero, i]
  obtain ⟨hs, hbound⟩ := hmsosSampledUVRegularOutputRow_le_of_relativeMass F T hT S hS src dst
    hends E A hE p hp hi root f hf ρ hρ hA c hc K keep hsKeep hsb
  simp_rw [← hrow] at hs hbound
  refine ⟨hs, hbound.trans ?_⟩
  let L := (((r + 1 : ℕ) : ℝ) * E.card + 2)
  have hL : 1 ≤ L := by
    have hn : 0 ≤ (((r + 1 : ℕ) : ℝ) * E.card) := by positivity
    dsimp only [L]
    linarith only [hn]
  have hmassSum : (∑' i, d i) + ∑' i, b i = ∑' i, mass i := by
    rw [← hsd.tsum_add hsb]
    apply tsum_congr
    intro i
    by_cases hg : good i <;> simp [d, b, mass, keep, drop, hg]
  calc
    _ ≤ (M * (rate * ‖K - ∑' i, k i‖) + ∑' i, d i) + L * ∑' i, b i :=
      add_le_add hwind le_rfl
    _ ≤ (M * (rate * ‖K - ∑' i, k i‖) + L * ∑' i, d i) + L * ∑' i, b i :=
      add_le_add (add_le_add le_rfl (le_mul_of_one_le_left (tsum_nonneg hd₀) hL)) le_rfl
    _ = _ := by
      change _ = M * (rate * ‖K - ∑' i, k i‖) + L * ∑' i, mass i
      rw [← hmassSum]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- Sum the signed, source-rooted regular comparison over all weighted
output positions of a labelled history, including the embedding
restriction on the planar inputs. There is no output-cardinality
factor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVEmbeddedOutputMass_le_of_relativeMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r m : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    {O : Type*} (outputs : Finset O) (weight : O → ℝ) (hw : ∀ U ∈ outputs, 0 ≤ weight U)
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hp : ∀ v, (p v).support.Nonempty)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (root : Fin (r + 1)) (f : E) (hf : torusFirstStepSourceEdge f.val ∈ (p root).edges)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) (c : ℝ) (hc : 0 ≤ c) (K : O → ℂ) :
    let Γ := rgPeriodLattice T.basis
    let I := (Fin (r + 1) → Γ) × (Fin (m + 1) → Γ)
    ∀ (k : O → I → ℂ), (∀ U ∈ outputs, Summable (fun i => ‖k U i‖)) →
      let lift (i : I) v := hmsosSampledUVTranslateInput ((i.1 v - i.1 root : Γ).val) (p v)
      let site i v := (lift i v).support.image Prod.fst
      let line i l := finsetPairDist torusFirstStepHexNorm (site i (src l)) (site i (dst l)) 0
      let diam i v := finsetDiam torusFirstStepHexNorm (site i v)
      let cost i := (∏ l, Real.exp (c * Real.sqrt (line i l))) *
        ∏ v, Real.exp (c * Real.sqrt (diam i v))
      let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
      let mass U i := cost i * (M * ‖k U i‖)
      (∀ U ∈ outputs, Summable (mass U)) →
      let q v := (p v).project T (hi v)
      let torus (B : CoefficientRgFiniteSource E) := ∏ v, (q v).elim
        (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
        (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
      let row U (d : (Fin (r + 1) → Γ) × (Fin (m + 2) → Γ)) :=
        let P v := hmsosSampledUVTranslateInput (d.1 v).val (p v)
        if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
          hmsosSampledUVPlanarSourceIncrement E A P *
            k U (fun v => d.1 v - d.2 0, fun j => d.2 j.succ - d.2 0)
        else 0
      let rate := Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
      (∀ U ∈ outputs, Summable (fun d => ‖row U d‖)) ∧
      rate * (∑ U ∈ outputs, weight U * ‖(torus A - torus 0) * K U - ∑' d, row U d‖) ≤
        M * (rate * ∑ U ∈ outputs, weight U * ‖K U - ∑' i, k U i‖) +
          (((r + 1 : ℕ) : ℝ) * E.card + 2) * (∑ U ∈ outputs, weight U * ∑' i, mass U i) := by
  intro Γ I k hk lift site line diam cost M mass hm q torus row rate
  have hrow (U : O) (hU : U ∈ outputs) :
      Summable (fun d => ‖row U d‖) ∧
      rate * ‖(torus A - torus 0) * K U - ∑' d, row U d‖ ≤
        M * (rate * ‖K U - ∑' i, k U i‖) +
          (((r + 1 : ℕ) : ℝ) * E.card + 2) * ∑' i, mass U i :=
    hmsosSampledUVEmbeddedOutputRow_le_of_relativeMass F T hT S hS src dst hends E A hE
      p hp hi root f hf ρ hρ hA c hc (K U) (k U) (hk U hU) (hm U hU)
  refine ⟨fun U hU => (hrow U hU).1, ?_⟩
  let Δ U := ‖(torus A - torus 0) * K U - ∑' d, row U d‖
  let wind U := ‖K U - ∑' i, k U i‖
  let planar U := ∑' i, mass U i
  let L := (((r + 1 : ℕ) : ℝ) * E.card + 2)
  change rate * (∑ U ∈ outputs, weight U * Δ U) ≤
    M * (rate * ∑ U ∈ outputs, weight U * wind U) +
      L * (∑ U ∈ outputs, weight U * planar U)
  calc
    _ = ∑ U ∈ outputs, weight U * (rate * Δ U) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun U _ => mul_left_comm rate (weight U) (Δ U)
    _ ≤ ∑ U ∈ outputs, weight U * (M * (rate * wind U) + L * planar U) :=
      Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hrow U hU).2 (hw U hU)
    _ = _ := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro U hU <;> ring

/-- For the actual labelled mixed input tuple, the embedding predicate
in the physical regular projection is exactly the one used by the
signed history estimate. The thin/fat choice affects coefficients.
The free branch uses the two original endpoints of its physical edge. -/
theorem hmsosSampledUVEmbeddedPlanar_iff_of_lifts
    (T : RGTorusShape) (E : Finset CoefficientRgEdge)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput) (b : Fin (i.1 + 1) → Bool)
    (a : Fin (i.1 + 1) → HexCoord)
    (hlift : ∀ v, firstSourceFiniteInputMap E (i.2 v) =
      (hmsosSampledUVTranslateInput (a v) (p v)).combined (b v)) :
    i ∈ hmsosSampledUVEmbeddedPlanarSet T E ↔
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (hmsosSampledUVInputCells (fun v => hmsosSampledUVTranslateInput (a v) (p v)) : Set HexCoord) := by
  let lift v := hmsosSampledUVTranslateInput (a v) (p v)
  have hl (x : TorusFirstTreesPlanarInput) (b : Bool) :
      rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (x.combined b)).1 = x.support := by
    cases x with
    | inl P => exact hmsosSampledUVLabelInput_chart_support (.inl P) b
    | inr e => exact hmsosSampledUVLabelInput_chart_support (.inr e) ()
  have hp (j : FirstSourceFiniteInput E) :
      rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (firstSourceFiniteInputMap E j)).1 =
        hmsosSampledUVPlanarInputSupport j := by
    cases j with
    | inl P => rfl
    | inr e =>
      let f := torusFirstTreesPlanarSourceEquiv.symm e.val
      have h := hmsosSampledUVLabelInput_chart_support (.inr f) ()
      have he : torusFirstTreesPlanarSourceEquiv f = e.val :=
        torusFirstTreesPlanarSourceEquiv.apply_symm_apply e.val
      change rgPlanarPatternSupportFinset
        (hmsosSampledUVSourceChart (Sum.inr (torusFirstTreesPlanarSourceEquiv f))).1 =
          firstSourceFreeSupport e.val at h
      change rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (Sum.inr e.val)).1 =
        firstSourceFreeSupport e.val
      simpa only [he] using h
  have hsupport (v : Fin (i.1 + 1)) : hmsosSampledUVPlanarInputSupport (i.2 v) = (lift v).support := by
    rw [← hp, hlift]
    exact hl (lift v) (b v)
  unfold hmsosSampledUVEmbeddedPlanarSet hmsosSampledUVInputCells
  change Set.InjOn _ (((Finset.univ.biUnion fun v => hmsosSampledUVPlanarInputSupport (i.2 v)).image
    Prod.fst : Finset HexCoord) : Set HexCoord) ↔ Set.InjOn _ _
  simp only [hsupport, lift]

end TiltedIsing.Impl.Transfer

end
