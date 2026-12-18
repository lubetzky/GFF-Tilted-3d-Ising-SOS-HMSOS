-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBoundedIndex
public import TiltedIsing.Impl.RG.TorusFirstTreesActualKernelTails
public import TiltedIsing.Impl.RG.FirstTreesExteriorRestriction
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import Mathlib.Tactic

/-! # The common finite index covers the actual reserved-tail truncation -/

public section

open Classical Filter
open scoped Topology ENNReal
namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

private theorem torusPatternSize_le_support {T : RGTorusShape} (P : RGTorusPattern T) :
    rgTorusPatternSize P ≤ (rgTorusPatternSupport P).card := by
  let black (e : RGTorusEdgeOrbit T) := e.1.val
  have hsub : P.val.image black ⊆ rgTorusPatternSupport P := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨e,he,by simp [black,rgTorusEdgeOrbitSupport]⟩
  have hinj : Set.InjOn black (P.val : Set (RGTorusEdgeOrbit T)) := by
    intro e he f hf h
    by_contra hne
    exact Finset.disjoint_left.mp (P.property.2.1 e he f hf hne)
      (show black e ∈ rgTorusEdgeOrbitSupport e by simp [black,rgTorusEdgeOrbitSupport])
      (show black e ∈ rgTorusEdgeOrbitSupport f by rw [h]; simp [black,rgTorusEdgeOrbitSupport])
  exact (Finset.card_image_of_injOn hinj).ge.trans (Finset.card_le_card hsub)

private theorem one_le_inputSupport_card {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T F) :
    1 ≤ (torusFirstTreesInputSupport p).card := by
  cases p with
  | inl P =>
    have h : 1 ≤ rgTorusPatternSize P := Nat.succ_le_iff.mpr (Finset.card_pos.mpr P.property.1)
    exact h.trans (torusPatternSize_le_support P)
  | inr e =>
    exact Finset.card_pos.mpr ⟨e.val.1.val, by
      simp [torusFirstTreesInputSupport,rgTorusEdgeOrbitSupport]⟩

/-- Forgetting the membership proof for a free-source edge preserves
its label. The common planar index always contains an input with that
same label when the tuple is within the size and footprint cutoffs. -/
theorem torusFirstTrees_actualTruncation_eventually_covered
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    {rootCoord : HexCoord} (rootColor : Bool) (source : Finset HexVertex)
    (R : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ S : Finset (TorusFirstTreesPlanarRootedIndex rootColor rootCoord),
      ∀ᶠ n : ℕ in atTop,
        let Γ := rgPeriodLattice (T n).basis
        let π := quotientHex Γ
        let V := QuotientHexVertex Γ
        ∃ hi : ∀ i ∈ S, Set.InjOn (QuotientAddGroup.mk' Γ) (i.positions source : Set HexCoord),
          Function.Injective (fun i : {i // i ∈ S} => i.val.project source (T n) (hi i.val i.property)) ∧
          ∀ (F : Finset (RGTorusEdgeOrbit (T n))) (d : ℕ) (out : Fin (2*d) ≃ V)
            (i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) F)) (U : Finset (Fin (2*d))),
            out.symm (π (rootCoord, rootColor)) ∈ U →
            (∑ j, (torusFirstTreesInputSupport (i.2 j)).card) < R →
            torusFirstTreesQuotientTreeLength Γ Prod.fst
              ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out) < L →
            ∃ p : {p // p ∈ S}, p.val.project source (T n) (hi p.val p.property) =
              (⟨i.1,fun j => (i.2 j).map id Subtype.val⟩, U.image out) := by
  obtain ⟨S,hS⟩ := torusFirstTrees_boundedRootedIndex_eventually_covered
    D T hT hscale (rootCoord := rootCoord) rootColor source R R L hL
  refine ⟨S,?_⟩
  filter_upwards [hS] with n hn
  intro Γ π V
  dsimp only at hn
  obtain ⟨hi,hinj,cover⟩ := hn
  refine ⟨hi,hinj,?_⟩
  intro F d out i U hroot hsize hL'
  let j : FirstTreeInputTupleIndex (RGTorusPattern (T n) ⊕ RGTorusEdgeOrbit (T n)) :=
    ⟨i.1,fun v => (i.2 v).map id Subtype.val⟩
  have horder : i.1+1 ≤ ∑ v, (torusFirstTreesInputSupport (i.2 v)).card := by
    simpa using (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      one_le_inputSupport_card (i.2 v))
  have hP v P (he : j.2 v = Sum.inl P) : rgTorusPatternSize P ≤ R := by
    have hs : (torusFirstTreesInputSupport (i.2 v)).card ≤
        ∑ k, (torusFirstTreesInputSupport (i.2 k)).card :=
      Finset.single_le_sum (f := fun k => (torusFirstTreesInputSupport (i.2 k)).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    cases hp : i.2 v with
    | inl Q =>
      have hpq : Q = P := by simpa [j,hp] using he
      subst Q
      exact (torusPatternSize_le_support P).trans (by simpa [hp,torusFirstTreesInputSupport] using hs.trans hsize.le)
    | inr e => simp [j,hp] at he
  have hroot' : π (rootCoord, rootColor) ∈ U.image out := by
    exact Finset.mem_image.mpr ⟨out.symm (π (rootCoord, rootColor)),hroot,out.apply_symm_apply _⟩
  have hs (v : Fin (i.1+1)) :
      (match j.2 v with
        | .inl P => rgTorusPatternSupport P
        | .inr e => rgTorusEdgeOrbitSupport e) = torusFirstTreesInputSupport (i.2 v) := by
    cases hp : i.2 v <;> simp [j,hp,torusFirstTreesInputSupport]
  refine cover j (U.image out) (by dsimp [j]; omega) hroot' hP ?_
  change torusFirstTreesQuotientTreeLength Γ Prod.fst
    ((Finset.univ.biUnion fun v => match j.2 v with
      | .inl P => rgTorusPatternSupport P
      | .inr e => rgTorusEdgeOrbitSupport e) ∪ U.image out) ≤ L
  have hu := congrArg (fun s : Fin (i.1+1) → Finset V => Finset.univ.biUnion s ∪ U.image out)
    (funext hs)
  rw [hu]
  exact hL'.le

set_option backward.isDefEq.respectTransparency false in
/-- Restricting to a finite ordered output chart preserves the actual
connected coefficient. The fast covariance and every source label
remain fixed. Only the spatial output legs are restricted. -/
theorem torusFirstTrees_actualSiteTupleCoefficient_restrict {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {d e r : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2*e) → QuotientHexVertex (rgPeriodLattice T.basis))
    (f : Fin (2*d) ↪o Fin (2*e))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2*d))) :
    torusFirstTreesActualSiteTupleCoefficient cut y c (out ∘ f) p base A U =
      torusFirstTreesActualSiteTupleCoefficient cut y c out p base A (U.image f) := by
  let G := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
  let L := firstTreeOrderedRestriction f
  let rB := c / Real.sqrt cut.cutoff.d.1
  let rW := c * Real.sqrt cut.cutoff.d.1
  let X v := torusFirstTreesPhysicalSiteInput cut y rB rW out
    (torusFirstTreesInputPattern (p v)) (base (p v) * torusFirstTreesInputSourceFactor A (p v))
  let Y v := torusFirstTreesPhysicalSiteInput cut y rB rW (out ∘ f)
    (torusFirstTreesInputPattern (p v)) (base (p v) * torusFirstTreesInputSourceFactor A (p v))
  change (monomialBasis d).coord U (gaussianCovarianceJointCumulant G Y) =
    (monomialBasis e).coord (U.image f) (gaussianCovarianceJointCumulant G X)
  rw [← firstTreeOrderedRestriction_coordinate f U (gaussianCovarianceJointCumulant G X)]
  have h := torusFirstStep_fastCumulant_naturality_of_external G L X
  rw [← h]
  apply congrArg ((monomialBasis d).coord U)
  apply congrArg (gaussianCovarianceJointCumulant G)
  funext v
  unfold X Y torusFirstTreesPhysicalSiteInput
  rw [map_smul,map_list_prod]
  simp only [List.map_map,Function.comp_def,ExteriorAlgebra.map_apply_ι]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  congr 1
  apply Prod.ext
  · by_cases hq : q.2 = 0 <;> simp [torusFirstTreesPhysicalSiteVector,hq]
  · funext j
    simp only [L,firstTreeOrderedRestriction,LinearMap.prodMap_apply,LinearMap.coe_mk,
      AddHom.coe_mk,Function.comp_def,Prod.snd]
    by_cases hq : q.2 = 0 <;> simp [torusFirstTreesPhysicalSiteVector,hq]

/-- Any finite truncation containing the bounded pieces inherits the
same uniform absolute tail estimate. Extra items in the common finite
carrier can only decrease the discarded mass. -/
theorem torusFirstTrees_actualChartTail_le_of_coverage
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a s η ρ R L : ℝ)
    (ha : 0 ≤ a) (hspatial : 0 ≤ s-2*a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (C : Finset (FirstTreeInputTupleIndex (TorusFirstTreesInput T F) × Finset (Fin (2*d)))) :
    let Γ := rgPeriodLattice T.basis
    let ell := torusFirstTreesQuotientTreeLength Γ Prod.fst
    let size (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
      ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ)
    let support (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F))
      (U : Finset (Fin (2*d))) := (Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out
    (∀ i U, out.symm root ∈ U → size i < R → ell (support i U) < L → (i,U) ∈ C) →
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑ U : Finset (Fin (2*d)),
        if out.symm root ∈ U ∧ (i,U) ∉ C then
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U‖ *
            Real.exp (a * ell (U.image out))) else 0) / ((i.1+1).factorial : ℝ≥0∞)) ≤
      (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-(s-2*a)*L))) *
        torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
  intro Γ ell size support cover
  refine le_trans ?_ (torusFirstTrees_actualKernelTail_le_of_reservedMass cut y c a s η ρ R L
    ha hspatial hη hρ out base root A hA)
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.div_le_div_right
  apply Finset.sum_le_sum
  intro U _
  by_cases h : out.symm root ∈ U ∧ (i,U) ∉ C
  · have hfail : R ≤ size i ∨ L ≤ ell (support i U) := by
      by_contra h'
      push_neg at h'
      exact h.2 (cover i U h.1 h'.1 h'.2)
    change (if out.symm root ∈ U ∧ (i,U) ∉ C then
        ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U‖ *
          Real.exp (a * ell (U.image out))) else 0) ≤
      (if out.symm root ∈ U ∧ (R ≤ size i ∨ L ≤ ell (support i U)) then
        ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U‖ *
          Real.exp (a * ell (U.image out))) else 0)
    rw [if_pos h,if_pos ⟨h.1,hfail⟩]
  · rw [if_neg h]
    exact bot_le

/-- Keeping a strictly smaller source polydisc gives a geometric
Taylor-degree tail in the same marked spatial norm. The power counts
the total degree after regrouping repeated edges. -/
theorem torusFirstTrees_actualMarkedDegreeTail_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a r R : ℝ)
    (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≤ R)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (M : ℕ) :
    let Γ := rgPeriodLattice T.basis
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)),
        let footprint := rgTorusEdgeFamilySupport m.support ∪ U.image out
        let deg := m.sum fun _ k => k
        if root ∈ footprint ∧ M ≤ deg then ENNReal.ofReal
          (torusFirstTreesSourceCoefficient i.2 m * r^deg *
            ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖ *
            Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst footprint))
        else 0) / ((i.1+1).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal ((r/R)^M) *
        torusFirstTreesActualMarkedTaylorMass cut y c a R out base root := by
  intro Γ
  let q := (r/R)^M
  have hq : 0 ≤ q := pow_nonneg (div_nonneg hr hR.le) _
  have hp (k : ℕ) (hk : M ≤ k) : r^k ≤ q * R^k := by
    have hb : r/R ≤ 1 := (div_le_one hR).mpr hrR
    calc
      r^k = (r/R)^k * R^k := by rw [← mul_pow,div_mul_cancel₀ _ hR.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (div_nonneg hr hR.le) hb hk) (pow_nonneg hR.le _)
  change _ ≤ ENNReal.ofReal q * _
  unfold torusFirstTreesActualMarkedTaylorMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [div_eq_mul_inv, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro m
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U _
  let footprint := rgTorusEdgeFamilySupport m.support ∪ U.image out
  let deg := m.sum fun _ k => k
  by_cases h : root ∈ footprint ∧ M ≤ deg
  · have hh := hp deg h.2
    simp only [footprint,deg] at h ⊢
    rw [if_pos h,if_pos h.1,← ENNReal.ofReal_mul hq]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ torusFirstTreesSourceCoefficient i.2 m * (q * R^deg) *
          ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst footprint) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh (torusFirstTrees_sourceCoefficient_nonneg _ _))
          (norm_nonneg _)) (Real.exp_nonneg _)
      _ = _ := by ring
  · simp only [footprint,deg] at h
    rw [if_neg h]
    exact bot_le

/-- An injective listing of a finite local output window extends to a
listing of all quotient fields without changing the local order. -/
theorem torusFirstTrees_extend_ordered_output {V : Type*} [Fintype V] {a b : ℕ}
    (i : Fin a → V) (hi : Function.Injective i) (hcard : Fintype.card V = b) :
    ∃ out : Fin b ≃ V, ∃ f : Fin a ↪o Fin b, out ∘ f = i := by
  classical
  let S : Set V := Set.range i
  let q := Fintype.card (Sᶜ : Set V)
  let e : Fin a ⊕ Fin q ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective i hi) (Fintype.equivFin (Sᶜ : Set V)).symm).trans
      (Equiv.Set.sumCompl S)
  let g : Fin (a+q) ≃ V := finSumFinEquiv.symm.trans e
  have h : a+q = b := by simpa using (Fintype.card_congr g).trans hcard
  let out : Fin b ≃ V := (finCongr h.symm).trans g
  let f : Fin a ↪o Fin b := Fin.castLEOrderEmb (by omega)
  refine ⟨out,f,?_⟩
  funext j
  have hh : finCongr h.symm (f j) = Fin.castAdd q j := Fin.ext rfl
  change g (finCongr h.symm (f j)) = i j
  rw [hh]
  simp [g,e,S,finSumFinEquiv_symm_apply_castAdd]

/-- A uniform positive reserve on the finite tori passes to the
planar series by testing finite parts of the common index. The finite
projection may depend on the finite part and on the torus. -/
theorem torusFirstTrees_limitMass_le_of_finiteParts {I : Type*}
    (f : ℕ → I → ℝ≥0∞) (g : I → ℝ≥0∞) (B : ℝ≥0∞)
    (hlocal : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (hfinite : ∀ S : Finset I, ∀ᶠ n : ℕ in atTop, (∑ i ∈ S, f n i) ≤ B) :
    (∑' i, g i) ≤ B := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  apply le_of_tendsto (tendsto_finset_sum S (fun i _ => hlocal i)) (hfinite S)

end TiltedIsing.Impl.RG
