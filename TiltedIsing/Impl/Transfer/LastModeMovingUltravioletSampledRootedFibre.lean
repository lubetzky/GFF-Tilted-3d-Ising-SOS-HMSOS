-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFibreMass
import Mathlib.Tactic
import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarSplit
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletEndpoints
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceRoot
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedMixedTuple
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFibreGeometry
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFibreIndex
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport

/-! # The sampled ultraviolet fibre rooted at a physical source mark -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Dimers Lozenge
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledUVRegularFibre_exists_periodInputs
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ F.tori)
    (E : Finset CoefficientRgEdge) (a : ℝ) (i : hmsosSampledUVRegularTorusSet T E a)
    (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v))
    (hsmall : ∀ v P, p v = Sum.inl P →
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}) :
    let tuple := j.val.val.val
    ∃ (hn : tuple.1 = i.val.1) (d : Fin (i.val.1 + 1) → rgPeriodLattice T.basis)
      (b : Fin (i.val.1 + 1) → Bool), ∀ v,
      firstSourceFiniteInputMap E (tuple.2 (Fin.cast (congrArg (· + 1) hn.symm) v)) =
        (hmsosSampledUVTranslateInput (d v).val (p v)).combined (b v) := by
  intro tuple
  have h : (hmsosSampledUVRegularProjection T E a j.val).val = i.val :=
    congrArg Subtype.val (Set.mem_singleton_iff.mp j.property)
  have hn : tuple.1 = i.val.1 := congrArg Sigma.fst h
  let t (v : Fin (i.val.1 + 1)) := Fin.cast (congrArg (· + 1) hn.symm) v
  let hj (v : Fin (i.val.1 + 1)) := hmsosSampledUVEmbeddedPlanar_input_injOn j.val.val.property (t v)
  have hq (v : Fin (i.val.1 + 1)) :
      hmsosSampledUVProjectInput T E (tuple.2 (t v)) (hj v) = i.val.2 v := by
    have he := (Sigma.mk.inj_iff.mp h).2
    let g := (hmsosSampledUVRegularProjection T E a j.val).val.2
    change HEq g i.val.2 at he
    have ht (k k' : ℕ) (hkk' : k = k')
        (f : Fin (k + 1) → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
        (g : Fin (k' + 1) → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
        (hfg : HEq f g) (v : Fin (k' + 1)) :
        f (Fin.cast (congrArg (· + 1) hkk'.symm) v) = g v := by
      subst k'
      exact congrFun (eq_of_heq hfg) v
    exact ht tuple.1 i.val.1 hn g i.val.2 he v
  have hlocal v := hmsosSampledUVProjectInput_existsUnique_periodLift hT E (p v) (hi v)
    (hsmall v) (tuple.2 (t v)) (hj v) (by rw [hq v]; exact hproj v)
  have hex (v : Fin (i.val.1 + 1)) : ∃ d : rgPeriodLattice T.basis, ∃ b : Bool,
      firstSourceFiniteInputMap E (tuple.2 (t v)) =
        (hmsosSampledUVTranslateInput d.val (p v)).combined b := (hlocal v).exists
  choose d b hdb using hex
  exact ⟨hn, d, b, hdb⟩

private theorem finiteInput_lift_support
    (E : Finset CoefficientRgEdge) (p : TorusFirstTreesPlanarInput) (b : Bool)
    (h : hmsosSampledUVFiniteInputEligible E (p.combined b)) :
    hmsosSampledUVPlanarInputSupport (hmsosSampledUVFiniteInput E (p.combined b) h) = p.support := by
  cases p with
  | inl P => rfl
  | inr e =>
    have hEdge : torusFirstStepSourceEdge (torusFirstTreesPlanarSourceEquiv e) = e.val :=
      congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e)
    change firstSourceFreeSupport (torusFirstTreesPlanarSourceEquiv e) = _
    change {(torusFirstStepSourceEdge (torusFirstTreesPlanarSourceEquiv e)).1,
      (torusFirstStepSourceEdge (torusFirstTreesPlanarSourceEquiv e)).2} = {e.val.1, e.val.2}
    rw [hEdge]

private theorem finiteInput_lift_projection
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (p : TorusFirstTreesPlanarInput) (b : Bool)
    (h : hmsosSampledUVFiniteInputEligible E (p.combined b))
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (hmsosSampledUVPlanarInputSupport (hmsosSampledUVFiniteInput E (p.combined b) h) : Set HexVertex)) :
    Sum.map id Subtype.val (hmsosSampledUVProjectInput T E (hmsosSampledUVFiniteInput E (p.combined b) h) hj) =
      p.project T hi := by
  cases p with
  | inl P => rfl
  | inr e =>
    exact congrArg (Sum.inr ∘ rgPlanarEdgeOrbit T)
      (congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e))

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledUVRegularFibre_contains_periodInputs
    {T : RGTorusShape}
    (E : Finset CoefficientRgEdge) (a : ℝ) (i : hmsosSampledUVRegularTorusSet T E a)
    (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v))
    (d : Fin (i.val.1 + 1) → rgPeriodLattice T.basis) (b : Fin (i.val.1 + 1) → Bool) :
    let lift v := hmsosSampledUVTranslateInput (d v).val (p v)
    let k v := (lift v).combined (b v)
    ∀ (eligible : ∀ v, hmsosSampledUVFiniteInputEligible E (k v)),
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((Finset.univ.biUnion fun v => (lift v).support).image Prod.fst : Set HexCoord) →
    ∃ j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i},
      j.val.val.val = ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E (k v) (eligible v)⟩ := by
  intro lift k eligible hEmb
  let tuple : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) :=
    ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E (k v) (eligible v)⟩
  have hsup (v : Fin (i.val.1 + 1)) : hmsosSampledUVPlanarInputSupport (tuple.2 v) = (lift v).support :=
    finiteInput_lift_support E (lift v) (b v) (eligible v)
  have hemb : tuple ∈ hmsosSampledUVEmbeddedPlanarSet T E := by
    change Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((Finset.univ.biUnion fun v => hmsosSampledUVPlanarInputSupport (tuple.2 v)).image Prod.fst : Set HexCoord)
    simp only [hsup]
    exact hEmb
  let J : hmsosSampledUVEmbeddedPlanarSet T E := ⟨tuple, hemb⟩
  let hJ (v : Fin (i.val.1 + 1)) := hmsosSampledUVEmbeddedPlanar_input_injOn J.property v
  let q v := hmsosSampledUVProjectInput T E (tuple.2 v) (hJ v)
  have hnode (v : Fin (i.val.1 + 1)) : q v = i.val.2 v := by
    let hi' := sampledUVTranslateInput_injective T (d v) (p v) (hi v)
    have hh := finiteInput_lift_projection T E (lift v) (b v) (eligible v) hi' (hJ v)
    change Sum.map id Subtype.val (q v) = (lift v).project T hi' at hh
    rw [sampledUVTranslateInput_project T (d v) (p v) (hi v), hproj v] at hh
    have hi₀ : Function.Injective (Sum.map (id : RGTorusPattern T → RGTorusPattern T)
        (Subtype.val : ↥(E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → RGTorusEdgeOrbit T)) := by
      rintro (P | e) (Q | f) h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
    exact hi₀ hh
  have htag (j : FirstSourceFiniteInput E) (hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (hmsosSampledUVPlanarInputSupport j : Set HexVertex)) (P : FirstTreeCanonicalInput)
      (he : j = Sum.inl P) : ∃ P' : RGTorusPattern T, hmsosSampledUVProjectInput T E j hj = Sum.inl P' := by
    subst j
    exact ⟨_, rfl⟩
  have hsmallJ : tuple ∈ hmsosSampledUVSmallPlanarSet T E a := by
    intro v P hv
    obtain ⟨P', h'⟩ := htag (tuple.2 v) (hJ v) P hv
    have hs := i.property v P' ((hnode v).symm.trans h')
    obtain ⟨W, hW, hw⟩ := hmsosSampledUVProjectInput_size T E (tuple.2 v) (hJ v) P' h'
    have hPW := Sum.inl.inj (hv.symm.trans hW)
    simpa only [← hPW, hw] using hs
  let small : {j : hmsosSampledUVEmbeddedPlanarSet T E // j.val ∈ hmsosSampledUVSmallPlanarSet T E a} :=
    ⟨J, hsmallJ⟩
  have hπ : hmsosSampledUVRegularProjection T E a small = i := by
    apply Subtype.ext
    exact congrArg (Sigma.mk i.val.1) (funext hnode)
  exact ⟨⟨small, hπ⟩, rfl⟩

private theorem finiteInputMap_injective (E : Finset CoefficientRgEdge) :
    Function.Injective (firstSourceFiniteInputMap E) := by
  intro x y h
  cases x <;> cases y
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

private theorem finiteInput_eligible (E : Finset CoefficientRgEdge) (j : FirstSourceFiniteInput E) :
    hmsosSampledUVFiniteInputEligible E (firstSourceFiniteInputMap E j) := by
  cases j with
  | inl P => trivial
  | inr e => exact e.property

private theorem tuple_eq_of_cast
    {U : Type} {j : FirstTreeInputTupleIndex U} {n : ℕ} {p : Fin (n + 1) → U}
    (hn : j.1 = n) (h : ∀ v, j.2 (Fin.cast (congrArg (· + 1) hn.symm) v) = p v) :
    j = ⟨n, p⟩ := by
  rcases j with ⟨r, q⟩
  dsimp only at hn
  subst n
  exact congrArg (Sigma.mk r) (funext h)

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledUVRegularFibre_periodEquiv
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ F.tori)
    (E : Finset CoefficientRgEdge) (a : ℝ) (i : hmsosSampledUVRegularTorusSet T E a)
    (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v))
    (hsmall : ∀ v P, p v = Sum.inl P →
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let Lift := (V → Γ) × (V → Bool)
    let lift (z : Lift) v := hmsosSampledUVTranslateInput (z.1 v).val (p v)
    let raw (z : Lift) v := (lift z v).combined (z.2 v)
    let Eligible (z : Lift) := ∀ v, hmsosSampledUVFiniteInputEligible E (raw z v)
    let Emb (z : Lift) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (lift z v).support).image Prod.fst : Set HexCoord)
    let Tag (z : Lift) := ∀ v e, p v = Sum.inr e → z.2 v = false
    let Index := {z : Lift // Eligible z ∧ Emb z ∧ Tag z}
    let Tuple (z : Index) : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) :=
      ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E (raw z.val v) (z.property.1 v)⟩
    ∃ e : Index ≃ (hmsosSampledUVRegularProjection T E a) ⁻¹' {i},
      ∀ z, (e z).val.val.val = Tuple z := by
  intro Γ V Lift lift raw Eligible Emb Tag Index Tuple
  let Fib := (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}
  have hmap (z : Index) : ∃ j : Fib, j.val.val.val = Tuple z :=
    hmsosSampledUVRegularFibre_contains_periodInputs E a i p hi hproj
      z.val.1 z.val.2 z.property.1 z.property.2.1
  let map (z : Index) := (hmap z).choose
  have hspec (z : Index) : (map z).val.val.val = Tuple z := (hmap z).choose_spec
  have hmap' (z : Index) (v : V) :
      firstSourceFiniteInputMap E ((Tuple z).2 v) = raw z.val v :=
    sampledUVFiniteInputMap_input E _ _
  have hinj : Function.Injective map := by
    intro z z' h
    have ht : Tuple z = Tuple z' := (hspec z).symm.trans
      ((congrArg (fun j : Fib => j.val.val.val) h).trans (hspec z'))
    have hxy := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
    have hr (v : V) : raw z.val v = raw z'.val v :=
      (hmap' z v).symm.trans ((congrArg (firstSourceFiniteInputMap E) (congrFun hxy v)).trans (hmap' z' v))
    have hd (v : V) : z.val.1 v = z'.val.1 v := by
      let j := (Tuple z).2 v
      let il := sampledUVTranslateInput_injective T (z.val.1 v) (p v) (hi v)
      have hj : Set.InjOn (quotientHex Γ) (hmsosSampledUVPlanarInputSupport j : Set HexVertex) := by
        change Set.InjOn (quotientHex Γ) (hmsosSampledUVPlanarInputSupport
          (hmsosSampledUVFiniteInput E ((lift z.val v).combined (z.val.2 v)) (z.property.1 v)) : Set HexVertex)
        rw [finiteInput_lift_support]
        exact il
      have hq : (p v).project T (hi v) = Sum.map id Subtype.val (hmsosSampledUVProjectInput T E j hj) :=
        (sampledUVTranslateInput_project T (z.val.1 v) (p v) (hi v)).symm.trans
          (finiteInput_lift_projection T E (lift z.val v) _ _ il hj).symm
      have hex := hmsosSampledUVProjectInput_existsUnique_periodLift hT E (p v) (hi v)
        (hsmall v) j hj hq
      exact hex.unique ⟨z.val.2 v, hmap' z v⟩ ⟨z'.val.2 v, (hmap' z v).trans (hr v)⟩
    have hb (v : V) : z.val.2 v = z'.val.2 v := by
      cases hv : p v with
      | inl P =>
        have H := hr v
        dsimp only [raw, lift] at H
        simp only [hv, hmsosSampledUVTranslateInput, TorusFirstTreesPlanarInput.combined, Sum.elim_inl] at H
        exact congrArg Prod.snd (Sum.inl.inj H)
      | inr e => exact (z.property.2.2 v e hv).trans (z'.property.2.2 v e hv).symm
    exact Subtype.ext (Prod.ext (funext hd) (funext hb))
  have hsurj : Function.Surjective map := by
    intro j
    obtain ⟨hn, d, b, hdb⟩ := hmsosSampledUVRegularFibre_exists_periodInputs hT E a i p hi hproj hsmall j
    let b' (v : V) := (p v).elim (fun _ => b v) (fun _ => false)
    let y : Lift := (d, b')
    let t (v : V) := Fin.cast (congrArg (· + 1) hn.symm) v
    let tuple := j.val.val.val
    have hy (v : V) : firstSourceFiniteInputMap E (tuple.2 (t v)) = raw y v := by
      have H := hdb v
      change _ = (lift (d, b) v).combined (b v) at H
      dsimp only [raw, lift, y, b']
      cases hv : p v <;>
        simpa only [lift, hv, hmsosSampledUVTranslateInput, TorusFirstTreesPlanarInput.combined,
          Sum.elim_inl, Sum.elim_inr] using H
    have hE : Eligible y := fun v =>
      (hy v) ▸ finiteInput_eligible E (tuple.2 (t v))
    have hTag : Tag y := fun v e hv => by simp [y, b', hv]
    have htup : tuple = ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E (raw y v) (hE v)⟩ := by
      apply tuple_eq_of_cast hn
      intro v
      apply finiteInputMap_injective E
      exact (hy v).trans (sampledUVFiniteInputMap_input E _ _).symm
    have hEmb : Emb y := by
      have h' := j.val.val.property
      change tuple ∈ hmsosSampledUVEmbeddedPlanarSet T E at h'
      rw [htup] at h'
      change Set.InjOn (QuotientAddGroup.mk' Γ) ((Finset.univ.biUnion fun v =>
        hmsosSampledUVPlanarInputSupport (hmsosSampledUVFiniteInput E ((lift y v).combined (b' v))
          (hE v))).image Prod.fst : Set HexCoord) at h'
      simp only [finiteInput_lift_support] at h'
      exact h'
    let y' : Index := ⟨y, hE, hEmb, hTag⟩
    refine ⟨y', Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    exact (hspec y').trans htup.symm
  exact ⟨Equiv.ofBijective map ⟨hinj, hsurj⟩, hspec⟩

private theorem tsum_masked_prod {B G J : Type} [Fintype B]
    (U : Set (B × G)) (e : U ≃ J) (f : J → ℂ) (g : B × G → ℂ)
    (hs : Summable (fun j => ‖f j‖)) (he : ∀ u : U, f (e u) = g u.val)
    (hzero : ∀ u : B × G, u ∉ U → g u = 0) :
    Summable (fun u => ‖g u‖) ∧ (∑' j : J, f j) = ∑ b : B, ∑' x : G, g (b, x) := by
  have hs' : Summable (fun u : U => ‖g u.val‖) :=
    (e.summable_iff.mpr hs).congr fun u => congrArg norm (he u)
  have hsg : Summable (fun u : B × G => ‖g u‖) := by
    have h : Summable (U.indicator (fun u => ‖g u‖)) :=
      summable_subtype_iff_indicator.mp hs'
    refine h.congr ?_
    intro u
    by_cases hu : u ∈ U
    · exact Set.indicator_of_mem hu _
    · rw [Set.indicator_of_notMem hu, hzero u hu, norm_zero]
  refine ⟨hsg, ?_⟩
  calc
    _ = ∑' u : U, g u.val := (e.tsum_eq f).symm.trans (tsum_congr he)
    _ = ∑' u : B × G, g u := by
      rw [tsum_subtype]
      apply tsum_congr
      intro u
      by_cases hu : u ∈ U
      · exact Set.indicator_of_mem hu _
      · rw [Set.indicator_of_notMem hu, hzero u hu]
    _ = _ := by rw [hsg.of_norm.tsum_prod, tsum_fintype]

private theorem tsum_prod_lifts_pinned {B : Type} [Fintype B]
    {Γ : AddSubgroup HexCoord} {n : ℕ} (root : Fin n) (cells : Finset HexCoord)
    (x : HexCoord) (hi : Set.InjOn (QuotientAddGroup.mk' Γ) (cells : Set HexCoord))
    (hx : QuotientAddGroup.mk' Γ x ∈ cells.image (QuotientAddGroup.mk' Γ))
    (f : B × (Fin n → Γ) → ℂ) (hs : Summable (fun p => ‖f p‖)) :
    let Rooted := {Z : Fin n → Γ //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    (∑ b : B, ∑' d, f (b, d)) =
      ∑ b : B, ∑' Z : Rooted, ∑' τ : Γ, f (b, fun v => Z.val v + τ) := by
  intro Rooted
  apply Finset.sum_congr rfl
  intro b _
  let pick (d : Fin n → Γ) := (b, d)
  have hpick : Function.Injective pick := fun _ _ h => congrArg Prod.snd h
  exact lastModeUV_fibre_tsum_eq_rootedPeriods root cells x hi hx
    (fun d => f (b, d)) (hs.comp_injective hpick)

private theorem hmsosSampledUVRegularFibre_tsum_eq_pinned
    {F : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ F.tori)
    (E : Finset CoefficientRgEdge) (a : ℝ) (i : hmsosSampledUVRegularTorusSet T E a)
    (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v))
    (hsmall : ∀ v P, p v = Sum.inl P →
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (plane : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) → ℂ)
    (hs : Summable (fun j => ‖plane j‖))
    (root : Fin (i.val.1 + 1)) (x : HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let cells := (p root).support.image Prod.fst
    Set.InjOn (QuotientAddGroup.mk' Γ) (cells : Set HexCoord) →
    QuotientAddGroup.mk' Γ x ∈ cells.image (QuotientAddGroup.mk' Γ) →
    let Rooted := {Z : V → Γ //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    let B := {b : V → Bool // ∀ v e, p v = Sum.inr e → b v = false}
    let lift (d : V → Γ) v := hmsosSampledUVTranslateInput (d v).val (p v)
    let raw (d : V → Γ) (b : B) v := (lift d v).combined (b.val v)
    let Eligible (d : V → Γ) (b : B) :=
      ∀ v, hmsosSampledUVFiniteInputEligible E (raw d b v)
    let Emb (d : V → Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (lift d v).support).image Prod.fst : Set HexCoord)
    let term (b : B) (d : V → Γ) :=
      if h : Eligible d b ∧ Emb d then
        plane ⟨i.val.1, fun v => hmsosSampledUVFiniteInput E (raw d b v) (h.1 v)⟩
      else 0
    (∑' j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}, plane j.val.val.val) =
      ∑ b : B, ∑' Z : Rooted, ∑' τ : Γ, term b (fun v => Z.val v + τ) := by
  intro Γ V cells hcells hx Rooted B lift raw Eligible Emb term
  let Fib := (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}
  obtain ⟨e, hE⟩ := hmsosSampledUVRegularFibre_periodEquiv hT E a i p hi hproj hsmall
  let good : Set (B × (V → Γ)) := {b | Eligible b.2 b.1 ∧ Emb b.2}
  let e' : good ≃ Fib := Equiv.trans
    { toFun := fun b => ⟨(b.val.2, b.val.1.val), b.property.1, b.property.2, b.val.1.property⟩
      invFun := fun b => ⟨(⟨b.val.2, b.property.2.2⟩, b.val.1), b.property.1, b.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } e
  let f (b : B × (V → Γ)) := term b.1 b.2
  have he (b : good) : plane (e' b).val.val.val = f b.val := by
    rw [show f b.val = plane ⟨i.val.1, fun v =>
      hmsosSampledUVFiniteInput E (raw b.val.2 b.val.1 v) (b.property.1 v)⟩ from dite_eq_left b.property]
    exact congrArg plane (hE _)
  have hsFib : Summable (fun j : Fib => ‖plane j.val.val.val‖) :=
    hs.comp_injective (Subtype.val_injective.comp
      (Subtype.val_injective.comp Subtype.val_injective))
  have hzero (b : B × (V → Γ)) (hb : b ∉ good) : f b = 0 := dite_eq_right hb
  obtain ⟨hsg, hsum⟩ := tsum_masked_prod good e' (fun j => plane j.val.val.val) f hsFib he hzero
  exact hsum.trans (tsum_prod_lifts_pinned root cells x hcells hx f hsg)

private theorem sampledUV_cellImage_injOn_iff
    (Γ : AddSubgroup HexCoord) (C : Finset HexCoord) (t : HexCoord) :
    Set.InjOn (QuotientAddGroup.mk' Γ) ((C.image (· + t)) : Set HexCoord) ↔
      Set.InjOn (QuotientAddGroup.mk' Γ) (C : Set HexCoord) := by
  constructor
  · intro h x hx y hy hxy
    apply add_right_cancel (b := t)
    apply h (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
    simpa only [map_add] using congrArg (· + QuotientAddGroup.mk' Γ t) hxy
  · intro h x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    apply congrArg (· + t)
    apply h ha hb
    exact add_right_cancel (by simpa only [map_add] using hxy)

private theorem sampledUV_shiftedCells
    {r : ℕ} (p : Fin (r + 1) → TorusFirstTreesPlanarInput) (a : Fin (r + 1) → HexCoord)
    (t : HexCoord) :
    (Finset.univ.biUnion (fun v => (hmsosSampledUVTranslateInput (a v + t) (p v)).support)).image Prod.fst =
      ((Finset.univ.biUnion fun v => (hmsosSampledUVTranslateInput (a v) (p v)).support).image
        Prod.fst).image (· + t) := by
  simp only [sampledUVTranslateInput_support, Finset.biUnion_image, Finset.image_image]
  apply Finset.biUnion_congr rfl
  intro v _
  apply Finset.image_congr
  intro u _
  change u.1 + (a v + t) = (u.1 + a v) + t
  exact (add_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledUVRegularPlanarPeriodFold_of_patchDet
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    {r : ℕ} (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (b : Fin (r + 1) → Bool) (a : Fin (r + 1) → HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let lift (t : Γ) v := hmsosSampledUVTranslateInput (a v + t.val) (p v)
    let eligible : Set Γ := fun t => ∀ v, hmsosSampledUVFiniteInputEligible E ((lift t v).combined (b v))
    let emb (t : Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (lift t v).support).image Prod.fst : Set HexCoord)
    let term (t : Γ) :=
      if h : eligible t ∧ emb t then
        hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅
          ⟨r, fun v => hmsosSampledUVFiniteInput E ((lift t v).combined (b v)) (h.1 v)⟩
      else 0
    let q v := (p v).combined (b v)
    let patch v := (firstSourceCombinedData L M (q v)).2.2
    let coeff v := hmsosSampledUVPlanarBase Q D.weights (q v)
    let bare := hmsosSampledUVSelectedPlanarScalar D z L M q a coeff
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let source (B : CoefficientRgFiniteSource E) (t : Γ) :=
      ∏ v, (lift t v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    let increment (t : Γ) := source A t - source 0 t
    (∀ v, coeff v ≠ 0 → (selectedPatchMatrix (patch v) D.weights).det ≠ 0) →
    (∑' t, term t) = if emb 0 then (∑' t, increment t) * bare else 0 := by
  intro Γ lift eligible emb term q patch coeff bare Eₚ source increment hdet
  have hemp (t : Γ) : emb t ↔ emb 0 := by
    unfold emb lift
    simp only [AddSubgroup.coe_zero, add_zero]
    rw [sampledUV_shiftedCells]
    exact sampledUV_cellImage_injOn_iff Γ _ _
  by_cases h0 : emb 0
  · rw [ite_eq_left h0]
    let row (t : eligible) := hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅
      ⟨r, fun v => hmsosSampledUVFiniteInput E ((lift t.val v).combined (b v)) (t.property v)⟩
    let ext (t : Γ) := if h : eligible t then row ⟨t, h⟩ else 0
    have hr : (∑' t, term t) = ∑' t : eligible, row t := by
      calc
        _ = ∑' t, eligible.indicator ext t := by
          apply tsum_congr
          intro t
          by_cases h : eligible t
          · rw [Set.indicator_of_mem (show t ∈ eligible from h), show ext t = row ⟨t, h⟩ from dite_eq_left h]
            exact dite_eq_left ⟨h, (hemp t).mpr h0⟩
          · rw [Set.indicator_of_notMem (show t ∉ eligible from h)]
            exact dite_eq_right (fun ht => h ht.1)
        _ = ∑' t : eligible, ext t.val := (tsum_subtype eligible ext).symm
        _ = _ := tsum_congr fun t => dite_eq_left t.property
    exact hr.trans (hmsosSampledUVRegularPlanarCommonPeriod_eq_sourceSum_mul_of_patchDet
      Q (T := T) D z L M sites E A p b a hdet)
  · rw [ite_eq_right h0]
    have hzero (t : Γ) : term t = 0 :=
      dite_eq_right (fun h => h0 ((hemp t).mp h.2))
    simp only [hzero, tsum_zero]

private theorem sampledUVTranslate_add (a t : HexCoord) (p : TorusFirstTreesPlanarInput) :
    lastModeUVTranslateInput t (hmsosSampledUVTranslateInput a p) =
      hmsosSampledUVTranslateInput (a + t) p := by
  cases p with
  | inl P =>
    change Sum.inl (firstBulkTranslatePattern t (firstBulkTranslatePattern a P)) =
      Sum.inl (firstBulkTranslatePattern (a + t) P)
    apply congrArg Sum.inl
    apply Subtype.ext
    apply Subtype.ext
    rw [firstBulkTranslatePattern_set, firstBulkTranslatePattern_set, firstBulkTranslatePattern_set,
      Set.image_image]
    apply congrArg (fun f => f '' P.val.val)
    funext e
    rcases e with ⟨⟨x, c⟩, ⟨y, d⟩⟩
    simp only [rgTranslatePlanarEdge, translateHex, add_assoc]
  | inr e =>
    apply congrArg Sum.inr
    apply Subtype.ext
    change rgTranslatePlanarEdge t (rgTranslatePlanarEdge a e.val) =
      rgTranslatePlanarEdge (a + t) e.val
    simp [rgTranslatePlanarEdge, translateHex, add_assoc]

private theorem sampledUVCommonPeriodSource_eq_literal
    (E : Finset CoefficientRgEdge) (B : CoefficientRgFiniteSource E)
    {r : ℕ} (p : Fin (r + 1) → TorusFirstTreesPlanarInput) (a : Fin (r + 1) → HexCoord)
    (t : HexCoord) :
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    lastModeUVCommonPeriodSource (fun v => hmsosSampledUVTranslateInput (a v) (p v))
      Eₚ (B ∘ (Finset.equivMap _ E).symm) t =
      ∏ v, (hmsosSampledUVTranslateInput (a v + t) (p v)).sourceFactor
        Eₚ (B ∘ (Finset.equivMap _ E).symm) := by
  intro Eₚ
  simp only [lastModeUVCommonPeriodSource_eq_translate, sampledUVTranslate_add]

/-- The relabelled planar source has the physical torus projection. -/
theorem hmsosSampledUVProjectedSource_eq_literal
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (B : CoefficientRgFiniteSource E) :
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    torusFirstTreesProjectedSource T Eₚ (B ∘ (Finset.equivMap _ E).symm) =
      torusFirstStepProjectSources T E B :=
  sampledUVSourceReindex_project T E B

private def sampledUVLabelBitEquiv (p : TorusFirstTreesPlanarInput) :
    HmsosSampledUVLabel p ≃ {b : Bool // ∀ e, p = Sum.inr e → b = false} := by
  cases p with
  | inl P =>
    exact
      { toFun := fun b => ⟨b, fun _ h => by cases h⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
  | inr e =>
    exact
      { toFun := fun _ => ⟨false, fun _ _ => rfl⟩
        invFun := fun _ => ()
        left_inv := fun u => by cases u; rfl
        right_inv := fun b => Subtype.ext ((b.property e rfl).symm) }

private def sampledUVRegularLabelEquiv {r : ℕ} (p : Fin (r + 1) → TorusFirstTreesPlanarInput) :
    (∀ v, HmsosSampledUVLabel (p v)) ≃
      {b : Fin (r + 1) → Bool // ∀ v e, p v = Sum.inr e → b v = false} :=
  (Equiv.piCongrRight fun v => sampledUVLabelBitEquiv (p v)).trans
    { toFun := fun b => ⟨fun v => (b v).val, fun v => (b v).property⟩
      invFun := fun b v => ⟨b.val v, b.property v⟩
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }

private theorem sampledUVRegularLabelEquiv_combined {r : ℕ} (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (b : ∀ v, HmsosSampledUVLabel (p v)) (v : Fin (r + 1)) :
    (p v).combined ((sampledUVRegularLabelEquiv p b).val v) = hmsosSampledUVLabelInput (p v) (b v) := by
  change (p v).combined (sampledUVLabelBitEquiv (p v) (b v)).val = _
  have h (q : TorusFirstTreesPlanarInput) (b : HmsosSampledUVLabel q) :
      q.combined (sampledUVLabelBitEquiv q b).val = hmsosSampledUVLabelInput q b := by
    cases q <;> rfl
  exact h (p v) (b v)

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledUVRegularFibre_tsum_eq_selectedLabels_of_patchDet
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (a : ℝ)
    (i : hmsosSampledUVRegularTorusSet T E a)
    (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hproj : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v))
    (hsmall : ∀ v P, p v = Sum.inl P →
      (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hs : Summable (fun j => ‖hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅ j‖))
    (root : Fin (i.val.1 + 1)) (x : HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let cells := (p root).support.image Prod.fst
    Set.InjOn (QuotientAddGroup.mk' Γ) (cells : Set HexCoord) →
    QuotientAddGroup.mk' Γ x ∈ cells.image (QuotientAddGroup.mk' Γ) →
    let Rooted := {Z : V → Γ //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    let I := ∀ v, HmsosSampledUVLabel (p v)
    let input (b : I) v := hmsosSampledUVLabelInput (p v) (b v)
    let planarCoef (b : I) v := hmsosSampledUVPlanarBase Q D.weights (input b v)
    let pLift (Z : Rooted) v := hmsosSampledUVTranslateInput (Z.val v).val (p v)
    let embedded (Z : Rooted) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (pLift Z v).support).image Prod.fst : Set HexCoord)
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let transported (Z : Rooted) := if embedded Z then
      ∑' t : Γ, (lastModeUVCommonPeriodSource (pLift Z) Eₚ
        (A ∘ (Finset.equivMap _ E).symm) t.val -
          lastModeUVCommonPeriodSource (pLift Z) Eₚ
            ((0 : CoefficientRgFiniteSource E) ∘ (Finset.equivMap _ E).symm) t.val)
      else 0
    (∀ b v, planarCoef b v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input b v)).2.2 D.weights).det ≠ 0) →
    (∑' j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i},
      hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅ j.val.val.val) =
      ∑ b : I, ∑' Z : Rooted, transported Z *
        hmsosSampledUVSelectedPlanarScalar D z L M (input b)
          (fun v => (Z.val v).val) (planarCoef b) := by
  intro Γ V cells hcells hx Rooted I input planarCoef pLift embedded Eₚ transported hdet
  have h := hmsosSampledUVRegularFibre_tsum_eq_pinned hT E a i p hi hproj hsmall
    (hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅) hs root x hcells hx
  dsimp only at h
  rw [h]
  let e := sampledUVRegularLabelEquiv p
  refine (Fintype.sum_equiv e _ _ ?_).symm
  intro b
  apply tsum_congr
  intro Z
  have heb : (fun v => (p v).combined ((e b).val v)) = input b :=
    funext (sampledUVRegularLabelEquiv_combined p b)
  have hd (v : V) :
      hmsosSampledUVPlanarBase Q D.weights ((p v).combined ((e b).val v)) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M ((p v).combined ((e b).val v))).2.2 D.weights).det ≠ 0 := by
    rw [congrFun heb v]
    exact hdet b v
  have H := hmsosSampledUVRegularPlanarPeriodFold_of_patchDet Q (T := T) D z L M sites E A p
    (e b).val (fun v => (Z.val v).val) hd
  dsimp only at H
  simp only [congrFun heb, AddSubgroup.coe_zero, add_zero] at H
  simp only [AddSubgroup.coe_add]
  rw [H]
  unfold transported
  by_cases hE : embedded Z
  · rw [ite_eq_left hE, ite_eq_left hE]
    congr 1
    apply tsum_congr
    intro t
    rw [sampledUVCommonPeriodSource_eq_literal, sampledUVCommonPeriodSource_eq_literal]
  · rw [ite_eq_right hE, ite_eq_right hE, zero_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledUVRegularFibre_eq_of_noSourceMark
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    {Cf : FirstStepFamilyConstants}
    (Kf : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) Cf)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (a : ℝ) (A : CoefficientRgFiniteSource E)
    (i : hmsosSampledUVRegularTorusSet T E a) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis) (torusFirstStepSourceEdge e).1)
    let support := torusFirstTreesInputSupport (T := T) (F := S)
    (∀ v x, x ∈ support (i.val.2 v) → x ∉ marks) →
    (hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A) -
      hmsosSampledUVTupleSource i.val.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i.val ∅ =
      ∑' j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i},
        hmsosMovingFirstStepSourceSummand Q Kf L packing sites z E A ∅ j.val.val.val := by
  intro S marks support hno
  have hno' (v : Fin (i.val.1 + 1)) (e : E) :
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val ∉ support (i.val.2 v) := by
    intro hm
    exact hno v _ hm (Finset.mem_image_of_mem _ e.property)
  have hoff (v : Fin (i.val.1 + 1)) (e : RGTorusEdgeOrbit T)
      (he : e ∈ torusFirstTreesInputSourceEdges (i.val.2 v)) : torusFirstStepProjectSources T E A e = 0 := by
    unfold torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro f _
    have hne : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ≠ e :=
      fun hf => hno' v f (hf ▸ lastModeUV_sourceOrbit_black_mem_support _ he)
    exact ite_eq_right hne
  have hz : hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A) =
      hmsosSampledUVTupleSource i.val.2 0 := by
    unfold hmsosSampledUVTupleSource
    exact Finset.prod_congr rfl fun v _ =>
      lastModeUV_torusSourceFactor_congr (i.val.2 v) (hoff v)
  rw [hz, sub_self, zero_mul]
  let Fibre := (hmsosSampledUVRegularProjection T E a) ⁻¹' {i}
  have hzsum : (∑' _ : Fibre, (0 : ℂ)) = 0 := tsum_zero
  refine (Eq.trans (tsum_congr ?_) hzsum).symm
  intro j
  rw [hmsosMovingFirstStepSourceSummand_empty_eq_source_mul]
  let I := j.val.val.val
  let k (v : Fin (I.1 + 1)) := hmsosSampledUVProjectInput T E (I.2 v)
    (hmsosSampledUVEmbeddedPlanar_input_injOn j.val.val.property v)
  have hI : (⟨I.1, k⟩ : HmsosSampledUVTorusTuple T E) = i.val :=
    congrArg Subtype.val (Set.mem_singleton_iff.mp j.property)
  let Miss (j : HmsosSampledUVTorusTuple T E) := ∀ v (f : E),
    (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val)).1.val ∉ support (j.2 v)
  have hn : Miss ⟨I.1, k⟩ := hI.symm ▸ (show Miss i.val from hno')
  have hlocal (u : FirstSourceFiniteInput E)
      (hu : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (hmsosSampledUVPlanarInputSupport u : Set HexVertex))
      (hm : ∀ f : E, (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val)).1.val ∉
        support (hmsosSampledUVProjectInput T E u hu)) :
      hmsosSampledUVPlanarSource E A (firstSourceFiniteInputMap E u) =
        hmsosSampledUVPlanarSource E 0 (firstSourceFiniteInputMap E u) := by
    cases u with
    | inl P =>
      let J : TorusFirstTreesPlanarInput := .inl P.1
      have habs : ∀ f ∈ E, torusFirstStepSourceEdge f ∉ J.edges := by
        intro f hf hmem
        let q := hmsosSampledUVProjectInput T E (.inl P) hu
        have horb : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f) ∈ torusFirstTreesInputSourceEdges q := by
          have hproj : J.project T hu = Sum.map id Subtype.val q := rfl
          rw [← lastModeUV_projectInput_sourceEdges J q hu hproj]
          exact Finset.mem_image_of_mem _ hmem
        exact hm ⟨f, hf⟩ (lastModeUV_sourceOrbit_black_mem_support q horb)
      change hmsosSampledUVPlanarSource E A (J.combined P.2) =
        hmsosSampledUVPlanarSource E 0 (J.combined P.2)
      rw [hmsosSampledUVPlanarSource_combined, hmsosSampledUVPlanarSource_combined]
      exact sampledUV_planarSource_eq_zero_of_absent E A J habs
    | inr e =>
      exact (hm e (Finset.mem_insert_self _ _)).elim
  have he : (∏ v, hmsosSampledUVPlanarSource E A (firstSourceFiniteInputMap E (I.2 v))) =
      ∏ v, hmsosSampledUVPlanarSource E 0 (firstSourceFiniteInputMap E (I.2 v)) :=
    Finset.prod_congr rfl fun v _ => hlocal (I.2 v)
      (hmsosSampledUVEmbeddedPlanar_input_injOn j.val.val.property v) (hn v)
  dsimp only
  rw [show (∏ v, hmsosSampledUVPlanarSource E A (firstSourceFiniteInputMap E (j.val.val.val.2 v))) =
    _ from he, sub_self, zero_mul]

private theorem selectedPlanarScalar_chartData
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput) (a : Fin (r + 1) → HexCoord)
    (coeff : Fin (r + 1) → ℂ) :
    let q v := hmsosSampledUVSourceChart (p v)
    let patch v := (firstTreeCanonicalInputData L M (q v)).2.2
    let n v := (firstTreeCanonicalInputData L M (q v)).1
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    hmsosSampledUVSelectedPlanarScalar D z L M p a coeff =
      ((r + 1).factorial : ℂ)⁻¹ *
        ((∏ v, hmsosSampledUVSourceWordPhase L M (p v) *
            (coeff v / (selectedPatchMatrix (patch v) D.weights).det)) *
          torusFirstStepBBFCoordinateSum (d := 0)
            (firstStepFamilyPatchCovariance (fun v => (patch v).translate (a v)) D z)
            (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (fun _ => 0) ∅) := by
  intro q patch n words label idx
  let read (s : Fin (r + 1) → Σ n t, SelectedPatchSupport n t) :=
    let size v := (s v).1
    let patch v := (s v).2.2
    let words := firstTreePatchWord size
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex size
    ((r + 1).factorial : ℂ)⁻¹ *
      ((∏ v, hmsosSampledUVSourceWordPhase L M (p v) *
          (coeff v / (selectedPatchMatrix (patch v) D.weights).det)) *
        torusFirstStepBBFCoordinateSum (d := 0)
          (firstStepFamilyPatchCovariance (fun v => (patch v).translate (a v)) D z)
          (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (fun _ => 0) ∅)
  exact congrArg read (funext fun v => (hmsosSampledUVSourceChart_data L M (p v)).symm)

private theorem selectedVacuumScalar_fullHistories {m : ℕ} (n : Fin (m + 1) → ℕ)
    (C : Matrix (Fin (Fintype.card (Σ v, Fin (n v)))) (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ)
    (source prefactor : ℂ) :
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    let role := firstTreeChoiceRole (fun j => (label j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let row i := idx (firstTreeRoleBlackSlot role hbal i)
    let col j := idx (firstTreeRoleWhiteSlot role hbal j)
    let H (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex
    source * (((m + 1).factorial : ℂ)⁻¹ *
      (prefactor * torusFirstStepBBFCoordinateSum (d := 0) C
        (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (fun _ => 0) ∅)) =
      (source * prefactor * ∑ S ∈ wickSpanningTrees, ∑ h ∈ H S,
        torusFirstStepBBFCoordinateSummand (d := 0) vacuum (C.submatrix row col)
          Fin.elim0 ∅ S h Fin.elim0) / ((m + 1).factorial : ℂ) := by
  intro words label idx role q counts hbal f vacuum row col H
  have he := (lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := 0) n C idx idx (fun _ => 0)).2.2
  rw [he]
  simp only [div_eq_mul_inv]
  ac_rfl

set_option backward.isDefEq.respectTransparency false in
private theorem mixedRootedSelectedRows_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {A : RGAdmissible (ℝ × ℝ)} {T : RGTorusShape} (hT : T ∈ A.tori)
      {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : ℝ × ℝ} {hξ : ξ ∈ A.parameterRange}
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (input : Fin (m + 1) → FirstSourceCombinedInput),
      let p v := hmsosSampledUVSourceChart (input v)
      ∀
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let _words := firstTreePatchWord n
    let w := cut.cutoff.weights
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let phase v := hmsosSampledUVSourceWordPhase L M (input v)
    let coeff v := (input v).elim (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
    let _ΦT := ∏ v, phase v * (coeff v / (K v).det)
    let _ΦP := ∏ v, phase v * (hmsosSampledUVPlanarBase Q w (input v) /
      (selectedPatchMatrix (patch v) w).det)
    ∀ (root : Fin (m + 1)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    ∀ (physical : Fin (m + 1) → TorusFirstTreesPlanarInput),
    ∀ (hsupport : ∀ v, rgPlanarPatternSupportFinset (p v).1 = (physical v).support),
    ∀ (E : Finset TorusFirstTreesPlanarSourceEdge) (Aₑ : E → ℂ) (ρ : ℝ),
    0 ≤ ρ → (∀ f, ‖Aₑ f‖ ≤ ρ) →
    Function.Injective (fun f : E => rgPlanarEdgeOrbit T f.val.val) →
    let Vₑ := E.biUnion (fun e => {e.val.1, e.val.2})
    let marks := Vₑ.image Prod.fst
    (∀ u ∈ marks, ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * A.shapeConstant)) →
    let hiₚ (v : Fin (m + 1)) :
        Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((physical v).support : Set HexVertex) :=
      by simpa only [← hsupport v] using hi v
    let q v := (physical v).project T (hiₚ v)
    let Aₜ (B : E → ℂ) := torusFirstTreesProjectedSource T E B
    let src (B : E → ℂ) := ∏ v, (q v).elim
      (fun P => rgTorusPatternSourceMultiplier P (Aₜ B)) (fun e => Complex.exp (Aₜ B e) - 1)
    let source := src Aₑ - src 0
    let sourceCost v := (q v).elim (fun P => Real.exp (ρ * P.val.card))
      (fun e => ‖Complex.exp (Aₜ Aₑ e) - 1‖)
    let pLift (Z : RootedLift) v := lastModeUVTranslateInput (Z.val v).val (physical v)
    let V (Z : RootedLift) := Finset.univ.biUnion (fun v => (pLift Z v).support)
    let embedded (Z : RootedLift) :=
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) ((V Z).image Prod.fst : Set HexCoord)
    let transported (Z : RootedLift) := if embedded Z then
      ∑' t : rgPeriodLattice T.basis,
        (lastModeUVCommonPeriodSource (pLift Z) E Aₑ t.val -
          lastModeUVCommonPeriodSource (pLift Z) E 0 t.val)
      else 0
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let budget v := lastMode_movingVacuumNodeBudget (patch v) (coeff v) (K v).det c₀ B₀ (2 * a + η)
    let support v := (firstTreePatchSupport (patch v)).image
      (quotientHex (torusFirstStepModePeriodLattice T))
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T) u v
    let torus := source * hmsosSampledUVSelectedTorusScalar T L M cut F z y input coeff hi
    let planar (Z : RootedLift) := transported Z *
      hmsosSampledUVSelectedPlanarScalar D a₁ L M input (fun v => (Z.val v).val)
        (fun v => hmsosSampledUVPlanarBase Q w (input v))
    Summable planar ∧ ENNReal.ofReal ‖torus - ∑' Z, planar Z‖ ≤
      ENNReal.ofReal ((C₀ * (2 / η ^ 2) + 1) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        (ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * E.card + 2) * firstTreePatternTupleWeight support
          (fun v => ENNReal.ofReal (sourceCost v * budget v)) edge id / ((m + 1).factorial : ℝ≥0∞)) := by
  intro Cg a ha haa A T hT β hβ ξ hξ Q m L M input p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words w ST K phase coeff ΦT ΦP root x cells hx RootedLift
    physical hsupport E Aₑ ρ hρ hA hE Vₑ marks hmarks hiₚ q Aₜ src source sourceCost pLift V
    embedded transported c₀ η hc₀ hη B₀ budget support edge torus planar
  have hphase (v : Fin (m + 1)) : ‖phase v‖ = 1 := by
    dsimp only [phase]
    cases input v with
    | inl r => exact firstTreeCanonicalWordPhase_norm L M r
    | inr e => exact norm_one
  have hpref := hmsosSampledUVBarePrefactors_transport Q hT w y hy₀ hy₁ hy₂ L M input hi hsmall
  have H := lastMode_movingVacuum_mixedRootedTuple_le_of_matchedKernel_and_fastBounds
    F hfast a ha haa A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight hkernel hexponent
    phase coeff hphase ΦP hpref root x hx physical hsupport E Aₑ ρ hρ hA hE hmarks 0 c₀ η hc₀ hη
  let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel words j).2) Finset.univ
  let q := firstTreeRoleCount role .fastBlack
  let counts := lastMode_movingVacuum_fullChoice_roleCounts n
  let hbal := counts.1
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
  let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
    counts.2.1) f
  let rows i := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
  let columns j := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j))
  let C := (torusFirstTreesSelectedCovariance K
    (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
    ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
  let CP (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    ∑ l, selectedPatchMatrix (patch (columns j).1) w l (columns j).2 *
      dressedSourceFastSpatialMatrixElement F z
        (torusFirstStepModeCoordinates
          (((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) -
            ((patch (columns j).1).black l + (Z.val (columns j).1).val)))
  let histories (S : Finset (ForestPair (Fin (m + 1)))) :=
    compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex
  let t := (source * ΦT * ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S,
    torusFirstStepBBFCoordinateSummand (d := 0) vacuum C Fin.elim0 ∅ S h Fin.elim0) /
      ((m + 1).factorial : ℂ)
  let k (Z : RootedLift) :=
    (transported Z * ΦP * ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S,
      torusFirstStepBBFCoordinateSummand (d := 0) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0) /
        ((m + 1).factorial : ℂ)
  let CT := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y)
  let idx := firstTreePatchSlotIndex n
  have hr : ((firstTreePatchEnum n).symm ∘ rows) = fun i => idx (firstTreeRoleBlackSlot role hbal i) :=
    funext fun _ => (firstTreePatchEnum n).symm_apply_apply _
  have hc : ((firstTreePatchEnum n).symm ∘ columns) = fun j => idx (firstTreeRoleWhiteSlot role hbal j) :=
    funext fun _ => (firstTreePatchEnum n).symm_apply_apply _
  have hTrow : torus = t := by
    change source * (((m + 1).factorial : ℂ)⁻¹ *
      (ΦT * torusFirstStepBBFCoordinateSum (d := 0) CT
        (firstTreeInputWordFamily words) (fun j => (firstTreeInputSlotLabel words j).2)
        idx idx (fun _ => 0) ∅)) = t
    unfold t C
    rw [hr, hc]
    exact selectedVacuumScalar_fullHistories n CT source ΦT
  have hProw (Z : RootedLift) : planar Z = k Z := by
    unfold planar
    rw [selectedPlanarScalar_chartData D a₁ L M input (fun v => (Z.val v).val)]
    simp only [hweight]
    let cov := firstStepFamilyPatchCovariance (fun v => (patch v).translate (Z.val v).val) D a₁
    have hR := selectedVacuumScalar_fullHistories n cov (transported Z) ΦP
    have hcov : cov.submatrix
        (fun i => firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
        (fun j => firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j)) = CP Z := by
      ext i j
      exact (lastMode_movingPlanarVacuum_liftedCovariance_apply patch (fun v => (Z.val v).val) D a₁
        (dressedSourceFastSpatialMatrixElement F z) hkernel
        (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
        (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j))).trans (by rw [hweight])
    change transported Z * (((m + 1).factorial : ℂ)⁻¹ *
      (ΦP * torusFirstStepBBFCoordinateSum (d := 0) cov
        (firstTreeInputWordFamily words) (fun j => (firstTreeInputSlotLabel words j).2)
        idx idx (fun _ => 0) ∅)) = k Z
    dsimp only at hR
    change _ = (transported Z * ΦP * ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S,
      torusFirstStepBBFCoordinateSummand (d := 0) vacuum
        (cov.submatrix (fun i => idx (firstTreeRoleBlackSlot role hbal i))
          (fun j => idx (firstTreeRoleWhiteSlot role hbal j))) Fin.elim0 ∅ S h Fin.elim0) /
      ((m + 1).factorial : ℂ) at hR
    have hcov' : cov.submatrix (fun i => idx (firstTreeRoleBlackSlot role hbal i))
        (fun j => idx (firstTreeRoleWhiteSlot role hbal j)) = CP Z := hcov
    rw [hcov'] at hR
    exact hR
  refine ⟨H.1.congr (fun Z => (hProw Z).symm), ?_⟩
  rw [hTrow, tsum_congr hProw]
  exact H.2

set_option backward.isDefEq.respectTransparency false in
/-- The signed error of the literal regular fibre, charged to its physical source
marks. Reindex the planar fibre by relative periods around a marked vertex and
sum the common-period translates with their own source evaluations. The local
chart charges include the source factors and retain the single Taylor factorial
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularFibreMass_of_canonicalChartCosts
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (hbare : (sourceFastSetup fast z).mu = kasteleynSymbol cut.cutoff.weights)
    {a₀ C₀ Cfast : ℝ} (hfast : LastModeMovingFastBounds fast a₀ C₀ Cfast)
    {Cf : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) Cf)
    (hw : D.weights = cut.cutoff.weights)
    (hkernel : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement fast z x)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (ρ a s c₀ η : ℝ)
    (hρ : 0 ≤ ρ) (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
    (hN : 18 * F.shapeConstant < (T.scale : ℝ))
    (hs : 0 < s) (hsa : s ≤ a₀) (hexp : 2 * s ≤ Cf.rowExponent)
    (hc₀ : 0 < c₀) (hη : 0 < η)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞) :
    let w := cut.cutoff.weights
    let Γ := rgPeriodLattice T.basis
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let Vₑ := (Eₚ.biUnion (fun e => {e.val.1, e.val.2})).image Prod.fst
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let IT := HmsosSampledUVTorusTuple T E
    let regular := hmsosSampledUVRegularTorusSet T E a
    let project := hmsosSampledUVRegularProjection T E a
    let torus (A : CoefficientRgFiniteSource E) (i : IT) :=
      (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅
    let plane (A : CoefficientRgFiniteSource E) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
      hmsosMovingFirstStepSourceSummand Q D L packing sites z E A ∅ i
    let marks := E.image (fun e => quotientHex Γ (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let support := torusFirstTreesInputSupport (T := T) (F := S)
    let mode := lastModeUVModeSupportEquiv T
    let kernel u v := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T) u v
    let edge x y := kernel (mode x) (mode y)
    let inc (r : ℕ) := ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * E.card + 2)
    let mass (i : IT) :=
      (inc i.1 * firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    let κ := C₀ * (2 / η ^ 2) + 1
    let c := s / Real.sqrt (6 * F.shapeConstant)
    let rate := Real.exp (-c * Real.sqrt (T.scale : ℝ))
    let B₀ := max 1 (max (3 * Cf.ordinaryMass) (3 * (Cfast + 1)) / c₀)
    (∀ x ∈ Vₑ, ∀ u ∈ Vₑ, ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * F.shapeConstant)) →
    Function.Injective (fun f : Eₚ => rgPlanarEdgeOrbit T f.val.val) →
    (∀ A, ‖A‖ ≤ ρ → Summable (fun i => ‖plane A i‖)) →
    (∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ ρ →
      ∀ (q : TorusFirstTreesInput T S) (p : TorusFirstTreesPlanarInput)
      (hi : Set.InjOn (quotientHex Γ) (p.support : Set HexVertex)),
      p.project T hi = Sum.map id Subtype.val q →
      (∀ P, q = Sum.inl P → (rgTorusPatternSize P : ℝ) < a * (T.scale : ℝ)) →
      (∀ P, p = Sum.inl P →
        (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
        Set.InjOn (QuotientAddGroup.mk' Γ) (torusFirstTreesLiftChart
          (rgPlanarPatternSupportFinset P) : Set HexCoord)) →
      let input (b : HmsosSampledUVLabel p) := hmsosSampledUVLabelInput p b
      let chart (b : HmsosSampledUVLabel p) := hmsosSampledUVSourceChart (input b)
      let hj (b : HmsosSampledUVLabel p) : Set.InjOn (quotientHex Γ)
          (rgPlanarPatternSupportFinset (chart b).1 : Set HexVertex) := by
        rw [hmsosSampledUVLabelInput_chart_support]
        exact hi
      let patch b := (firstTreeCanonicalInputData L packing (chart b)).2.2
      let ST b := torusFirstStepCanonicalProjectedPatch T L packing (chart b) (hj b)
      let K b := rgTorusPatchMatrix (ST b) (torusEntropyPatches_actualBerezinPatchKernel T w y)
      let coef b := (input b).elim (firstTreeCanonicalInputCoefficient Q w y)
        (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
      let sourceCost := q.elim (fun P => Real.exp (ρ * P.val.card))
        (fun e => ‖Complex.exp (torusFirstStepProjectSources T E A e.val) - 1‖)
      (∀ b, (coef b ≠ 0 → (K b).det ≠ 0) ∧
        (hmsosSampledUVPlanarBase Q w (input b) ≠ 0 → (selectedPatchMatrix (patch b) w).det ≠ 0)) ∧
      (∑ b, ENNReal.ofReal (sourceCost * lastMode_movingVacuumNodeBudget
        (patch b) (coef b) (K b).det c₀ B₀ (2 * s + η))) ≤ activity q) →
    ∀ A, ‖A‖ ≤ ρ → ∀ i : regular,
      ENNReal.ofReal ‖torus A i.val - ∑' j : project ⁻¹' {i}, plane A j.val.val.val‖ ≤
        ENNReal.ofReal (κ * rate) * mass i.val := by
  intro w Γ Eₚ Vₑ S IT regular project torus plane marks leg support mode kernel edge inc mass κ c rate B₀
    hdist hprojE hsumm hcost A hA i
  let V := Fin (i.val.1 + 1)
  choose p hi hproj hsmall using
    (fun v : V => lastModeUV_regularInput_exists_lift F hT E a ha (i.val.2 v) (i.property v))
  let I := ∀ v : V, HmsosSampledUVLabel (p v)
  let input (b : I) v := hmsosSampledUVLabelInput (p v) (b v)
  let chart (b : I) v := hmsosSampledUVSourceChart (input b v)
  have hsupport (b : I) (v : V) : rgPlanarPatternSupportFinset (chart b v).1 = (p v).support :=
    hmsosSampledUVLabelInput_chart_support (p v) (b v)
  let hj (b : I) (v : V) : Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset (chart b v).1 : Set HexVertex) := by
    rw [hsupport b v]
    exact hi v
  let patch b v := (firstTreeCanonicalInputData L packing (chart b v)).2.2
  let ST b v := torusFirstStepCanonicalProjectedPatch T L packing (chart b v) (hj b v)
  let K b v := rgTorusPatchMatrix (ST b v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
  let coef (b : I) v := (input b v).elim (firstTreeCanonicalInputCoefficient Q w y)
    (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
  let cost v := (i.val.2 v).elim (fun P => Real.exp (ρ * P.val.card))
    (fun e => ‖Complex.exp (torusFirstStepProjectSources T E A e.val) - 1‖)
  have htorusDet b v : coef b v ≠ 0 → (K b v).det ≠ 0 :=
    ((hcost A hA (i.val.2 v) (p v) (hi v) (hproj v) (i.property v) (hsmall v)).1 (b v)).1
  have hplaneDet b v : hmsosSampledUVPlanarBase Q D.weights (input b v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L packing (input b v)).2.2 D.weights).det ≠ 0 := by
    rw [← hmsosSampledUVSourceChart_data, hw]
    exact ((hcost A hA (i.val.2 v) (p v) (hi v) (hproj v) (i.property v) (hsmall v)).1 (b v)).2
  by_cases hmark : ∃ v x, x ∈ support (i.val.2 v) ∧ x ∈ marks
  · obtain ⟨root, _, hx, hmark⟩ := hmark
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hmark
    let x := (torusFirstStepSourceEdge f).1.1
    have hx' := lastModeUV_sourceCell_mem_projectedCells (p root) (i.val.2 root) (hi root)
      (hproj root) (torusFirstStepSourceEdge f).1 hx
    have hshort' (p' : TorusFirstTreesPlanarInput) (b' : HmsosSampledUVLabel p')
        (hp : ∀ P, p' = Sum.inl P →
          (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
        (rgPlanarPatternSize (hmsosSampledUVSourceChart (hmsosSampledUVLabelInput p' b')).1 : ℝ) <
          (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) := by
      cases p' with
      | inl P =>
        exact hp P rfl
      | inr e =>
        change (rgPlanarPatternSize (firstSourceFreePattern (torusFirstTreesPlanarSourceEquiv e)) : ℝ) < _
        rw [firstSourceFreePattern_size, Nat.cast_one, ← div_eq_inv_mul]
        apply (lt_div_iff₀ (by positivity [F.shapeConstant_pos])).2
        simpa using hN
    have hshort (b : I) (v : V) : (rgPlanarPatternSize (chart b v).1 : ℝ) <
        (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) :=
      hshort' (p v) (b v) (fun P h => (hsmall v P h).1)
    have hcells : Set.InjOn (QuotientAddGroup.mk' Γ) ((p root).support.image Prod.fst : Set HexCoord) := by
      let b₀ : I := fun v => (sampledUVLabelBitEquiv (p v)).symm ⟨false, fun _ _ => rfl⟩
      let P := (chart b₀ root).1
      have hsupp := hsupport b₀ root
      have hlt := hshort b₀ root
      apply torusFirstStep_injOn_of_jetShellSite_lt F hT
      intro u hu v hv
      rw [← hsupp] at hu hv
      have hu' : u ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) :=
        Finset.image_subset_image Finset.subset_union_left hu
      have hv' : v ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) :=
        Finset.image_subset_image Finset.subset_union_left hv
      have hd := torusFirstStep_planarPattern_liftChart_diameter P u v hu' hv'
      have hp : 1 ≤ (rgPlanarPatternSize P : ℝ) := by
        rw [← rgPlanarPatternEdges_card P]
        obtain ⟨e, he⟩ := P.nonempty
        exact_mod_cast (Finset.card_pos.mpr ⟨e, P.2.1.mem_toFinset.mpr he⟩)
      rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity [F.shapeConstant_pos])] at hlt
      rw [lt_div_iff₀ (by positivity [F.shapeConstant_pos])]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) F.shapeConstant_pos.le,
        mul_le_mul_of_nonneg_right hd (show 0 ≤ 6 * F.shapeConstant by positivity [F.shapeConstant_pos])]
    have hxphys : x ∈ Vₑ := by
      let f' := torusFirstTreesPlanarSourceEquiv.symm f
      have hfe : f' ∈ Eₚ := Finset.mem_map.mpr ⟨f, hf, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨f', hfe, Finset.mem_insert_self _ _⟩)
    let cells := (p root).support.image Prod.fst
    let Aₑ := A ∘ (Finset.equivMap torusFirstTreesPlanarSourceEquiv.symm.toEmbedding E).symm
    let pLift (Z : V → Γ) v := hmsosSampledUVTranslateInput (Z v).val (p v)
    let embedded (Z : V → Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      ((Finset.univ.biUnion fun v => (pLift Z v).support).image Prod.fst : Set HexCoord)
    let transported (Z : V → Γ) := if embedded Z then
      ∑' t : Γ, (lastModeUVCommonPeriodSource (pLift Z) Eₚ Aₑ t.val -
          lastModeUVCommonPeriodSource (pLift Z) Eₚ 0 t.val)
      else 0
    let Δ := hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A) -
      hmsosSampledUVTupleSource i.val.2 0
    let tLabel (b : I) := Δ * hmsosSampledUVSelectedTorusScalar T L packing cut fast z y
      (input b) (coef b) (hj b)
    let pRow (b : I) (cells : Finset HexCoord) :=
      ∑' Z : {Z : V → Γ // x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}, transported Z.val *
        hmsosSampledUVSelectedPlanarScalar D z L packing (input b)
          (fun v => (Z.val v).val) (fun v => hmsosSampledUVPlanarBase Q D.weights (input b v))
    let pLabel (b : I) := pRow b cells
    have hsmallT (v : V) (P) (h : i.val.2 v = Sum.inl P) :
        (rgTorusPatternSize P : ℝ) < F.cstar * (T.scale : ℝ) :=
      (i.property v P h).trans_le (mul_le_mul_of_nonneg_right (ha.trans (min_le_left _ _)) (by positivity))
    have ht : torus A i.val = ∑ b : I, tLabel b :=
      hmsosSampledUVRegularTorusRow_eq_selected_of_patchDet Q hT y cut fast z L packing E A i.val
        p hi hproj (fun v P h => (hsmall v P h).2) hsmallT htorusDet
    have hzeroComp : ((0 : CoefficientRgFiniteSource E) ∘
        (Finset.equivMap torusFirstTreesPlanarSourceEquiv.symm.toEmbedding E).symm) = 0 := rfl
    have hp : (∑' j : project ⁻¹' {i}, plane A j.val.val.val) = ∑ b : I, pLabel b := by
      have H := hmsosSampledUVRegularFibre_tsum_eq_selectedLabels_of_patchDet Q hT D z L packing sites
        E A a i p hi hproj (fun v P h => (hsmall v P h).1) (hsumm A hA) root x hcells hx' hplaneDet
      simpa only [pLabel, pRow, transported, hzeroComp] using H
    let charge (v : V) (b : HmsosSampledUVLabel (p v)) : ℝ≥0∞ :=
      let input := hmsosSampledUVLabelInput (p v) b
      let chart := hmsosSampledUVSourceChart input
      let h : Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset chart.1 : Set HexVertex) := by
        rw [hmsosSampledUVLabelInput_chart_support]
        exact hi v
      let S := (firstTreeCanonicalInputData L packing chart).2.2
      let mat := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L packing chart h)
        (torusEntropyPatches_actualBerezinPatchKernel T w y)
      let coeff := input.elim (firstTreeCanonicalInputCoefficient Q w y)
        (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
      ENNReal.ofReal (cost v * lastMode_movingVacuumNodeBudget S coeff mat.det c₀ B₀ (2 * s + η))
    have hcharge (v : V) : (∑ b, charge v b) ≤ activity (i.val.2 v) :=
      (hcost A hA (i.val.2 v) (p v) (hi v) (hproj v) (i.property v) (hsmall v)).2
    have hleg : 1 ≤ ∑ v, ∑ u ∈ support (i.val.2 v), leg u := by
      let u := quotientHex Γ (torusFirstStepSourceEdge f).1
      have hu : leg u = 1 := ite_eq_left (Finset.mem_image_of_mem _ hf)
      rw [← hu]
      exact (Finset.single_le_sum (fun _ _ => bot_le) hx).trans
        (Finset.single_le_sum (f := fun v => ∑ u ∈ support (i.val.2 v), leg u)
          (fun _ _ => bot_le) (Finset.mem_univ root))
    refine lastModeUV_fibreMass_le_of_labelledRows i.val.2 support mode kernel activity
      (fun v => HmsosSampledUVLabel (p v)) charge hcharge _ _ tLabel pLabel ht hp
      (ENNReal.ofReal (κ * rate)) (inc i.val.1) leg hleg ?_
    intro b
    have hx'' : QuotientAddGroup.mk' Γ x ∈
        ((rgPlanarPatternSupportFinset (chart b root).1).image Prod.fst).image
          (QuotientAddGroup.mk' Γ) := by
      rw [hsupport]
      exact hx'
    have hAₑ (f : Eₚ) : ‖Aₑ f‖ ≤ ρ := (norm_le_pi_norm A _).trans hA
    have H := mixedRootedSelectedRows_le_of_matchedKernel_and_fastBounds fast hfast s hs hsa
      hT Q L packing (input b) (hj b) (hshort b) cut y hy₀ hy₁ hy₂ z hbare D z hw hkernel hexp root x hx''
      p (hsupport b) Eₚ Aₑ ρ hρ hAₑ hprojE (hdist x hxphys) c₀ η hc₀ hη
    have hNexp : Real.exp (-s * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) = rate := by
      unfold rate c
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ T.scale)]
      congr 1
      ring
    have hfactor (v : V) (B : RGTorusEdgeOrbit T → ℂ) :
        (Sum.map id Subtype.val (i.val.2 v)).elim (fun P => rgTorusPatternSourceMultiplier P B)
          (fun e => Complex.exp (B e) - 1) = torusFirstTreesInputSourceFactor B (i.val.2 v) := by
      cases i.val.2 v <;> rfl
    have hprojA : torusFirstTreesProjectedSource T Eₚ Aₑ = torusFirstStepProjectSources T E A :=
      hmsosSampledUVProjectedSource_eq_literal T E A
    have hprojZero : torusFirstTreesProjectedSource T Eₚ 0 = 0 := by
      funext e
      simp [torusFirstTreesProjectedSource]
    have hCostMap (v : V) :
        (Sum.map id Subtype.val (i.val.2 v)).elim (fun P => Real.exp (ρ * P.val.card))
          (fun e => ‖Complex.exp (torusFirstStepProjectSources T E A e) - 1‖) = cost v := by
      unfold cost
      cases i.val.2 v <;> rfl
    have hcard : Eₚ.card = E.card := Finset.card_map _
    have hpatch (v : V) :
        (firstTreePatchSupport (patch b v)).image (quotientHex (torusFirstStepModePeriodLattice T)) =
          (support (i.val.2 v)).image mode :=
      lastModeUV_chartSupport_eq_modeSupport (p v) (i.val.2 v) (hi v) (hproj v)
        L packing (chart b v) (hsupport b v)
    have htranslate (d : HexCoord) (p : TorusFirstTreesPlanarInput) :
        lastModeUVTranslateInput d p = hmsosSampledUVTranslateInput d p := by
      cases p <;> rfl
    simp only [patch, chart] at hpatch
    dsimp only at H
    have H' := H.2
    simp only [hNexp, hcard, hpatch, hproj, hprojA, hprojZero, hfactor, hCostMap, htranslate] at H'
    have hpr : pLabel b = pRow b ((rgPlanarPatternSupportFinset (chart b root).1).image Prod.fst) := by
      unfold pLabel cells
      rw [hsupport]
    rw [hpr]
    simp only [tLabel, pRow, Δ, hmsosSampledUVTupleSource, charge, inc, kernel]
    convert H' using 1
    · apply congrArg ENNReal.ofReal
      apply congrArg norm
      let τ := (∏ v, torusFirstTreesInputSourceFactor (torusFirstStepProjectSources T E A) (i.val.2 v) -
        ∏ v, torusFirstTreesInputSourceFactor 0 (i.val.2 v)) *
          hmsosSampledUVSelectedTorusScalar T L packing cut fast z y (input b) (coef b) (hj b)
      apply congrArg (fun t : ℂ => τ - t)
      apply tsum_congr
      intro Z
      change transported Z.val * hmsosSampledUVSelectedPlanarScalar D z L packing (input b)
        (fun v => (Z.val v).val) (fun v => hmsosSampledUVPlanarBase Q D.weights (input b v)) =
        transported Z.val * hmsosSampledUVSelectedPlanarScalar D z L packing (input b)
          (fun v => (Z.val v).val) (fun v => hmsosSampledUVPlanarBase Q w (input b v))
      rw [hw]
    · refine congrArg₂ (· * ·) (show ENNReal.ofReal (κ * rate) =
          ENNReal.ofReal ((C₀ * (2 / η ^ 2) + 1) * rate) from rfl) ?_
      refine congrArg₂ (· / ·) ?_ (show (((i.val.1 + 1).factorial : ℕ) : ℝ≥0∞) = _ from rfl)
      refine congrArg₂ (· * ·) (show inc i.val.1 = ENNReal.ofReal
        (((i.val.1 + 1 : ℕ) : ℝ) * E.card + 2) from rfl) ?_
      let X := QuotientHexVertex Γ
      let Y := QuotientHexVertex (torusFirstStepModePeriodLattice T)
      let eval (d : DecidableEq Y) :=
        firstTreePatternTupleWeight (fun v => @Finset.image X Y d mode (support (i.val.2 v)))
          (fun v => charge v (b v)) kernel id
      change eval (fun u v => Classical.propDecidable (u = v)) = eval inferInstance
      exact congrArg eval (Subsingleton.elim _ _)
  · have he : torus A i.val = ∑' j : project ⁻¹' {i}, plane A j.val.val.val :=
      hmsosSampledUVRegularFibre_eq_of_noSourceMark Q hT w y fast z D L packing sites E a A i
        (fun v x hx hm => hmark ⟨v, x, hx, hm⟩)
    rw [he, sub_self, norm_zero, ENNReal.ofReal_zero]
    exact bot_le

end TiltedIsing.Impl.Transfer

end
