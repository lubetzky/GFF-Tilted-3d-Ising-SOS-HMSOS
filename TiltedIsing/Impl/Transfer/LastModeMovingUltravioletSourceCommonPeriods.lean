-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import Mathlib.Tactic

/-! # The centred source sum over common periods at a physical root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Evaluate the two physical source factor sorts after translating all
input edges by a common period. The input order and the interaction
labels are inherited from the tuple (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastModeUVCommonPeriodSource
    {n : ℕ} (p : Fin n → TorusFirstTreesPlanarInput)
    (E : Finset TorusFirstTreesPlanarSourceEdge) (A : E → ℂ) (d : HexCoord) : ℂ :=
  ∏ v, (p v).elim (fun P => rgPlanarPatternSourceMultiplier P
      (torusFirstTreesPlanarSource E A ∘ rgTranslatePlanarEdge d))
    (fun e => Complex.exp (torusFirstTreesPlanarSource E A (rgTranslatePlanarEdge d e.val)) - 1)

private theorem lastModeUVCommonPeriodSource_eq_zeroSource_of_noHit
    {n : ℕ} (p : Fin n → TorusFirstTreesPlanarInput) (E : Finset TorusFirstTreesPlanarSourceEdge)
    (A : E → ℂ) (d : HexCoord)
    (h : ∀ (v : Fin n) e, e ∈ (p v).edges → ∀ f : E, rgTranslatePlanarEdge d e ≠ f.val.val) :
    lastModeUVCommonPeriodSource p E A d = lastModeUVCommonPeriodSource p E 0 d := by
  have hs (B : E → ℂ) (v : Fin n) (e : HexVertex × HexVertex) (he : e ∈ (p v).edges) :
      torusFirstTreesPlanarSource E B (rgTranslatePlanarEdge d e) = 0 := by
    unfold torusFirstTreesPlanarSource
    exact Finset.sum_eq_zero fun f _ => ite_eq_right (Ne.symm (h v e he f))
  unfold lastModeUVCommonPeriodSource
  apply Finset.prod_congr rfl
  intro v _
  cases hv : p v with
  | inl P =>
    simp only [Sum.elim_inl, rgPlanarPatternSourceMultiplier, Function.comp_apply]
    exact Finset.prod_congr rfl fun e he => by
      have hem : e ∈ (p v).edges := by simpa only [hv, TorusFirstTreesPlanarInput.edges] using he
      rw [hs A v e hem, hs 0 v e hem]
  | inr g =>
    simp only [Sum.elim_inr]
    have hg : g.val ∈ (p v).edges := by
      simp only [hv, TorusFirstTreesPlanarInput.edges, Finset.mem_singleton]
    rw [hs A v g.val hg, hs 0 v g.val hg]

/-- The number of nonzero common translations is at most the number of
labelled input–source pairs. Any matching pair has one common period
because projection is injective inside its original vertex support
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUVCommonPeriodSource_finiteSupport
    {n : ℕ} (T : RGTorusShape) (p : Fin n → TorusFirstTreesPlanarInput)
    (E : Finset TorusFirstTreesPlanarSourceEdge)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex)) :
    ∃ U : Finset (rgPeriodLattice T.basis), U.card ≤ n * E.card ∧
      ∀ (A : E → ℂ) (d : rgPeriodLattice T.basis), d ∉ U →
        lastModeUVCommonPeriodSource p E A d.val = lastModeUVCommonPeriodSource p E 0 d.val := by
  let Γ := rgPeriodLattice T.basis
  let hit (v : Fin n) (f : E) (d : Γ) :=
    ∃ e ∈ (p v).edges, rgTranslatePlanarEdge d.val e = f.val.val
  have hu (v : Fin n) (f : E) (a b : Γ) (ha : hit v f a) (hb : hit v f b) : a = b := by
    obtain ⟨e, he, haf⟩ := ha
    obtain ⟨g, hg, hbf⟩ := hb
    obtain ⟨hae, hbe, h₁, h₂⟩ := TorusFirstTreesPlanarInput.edges_spec (p v) he
    obtain ⟨hag, hbg, h₃, h₄⟩ := TorusFirstTreesPlanarInput.edges_spec (p v) hg
    have horbit : rgPlanarEdgeOrbit T e = rgPlanarEdgeOrbit T g := by
      rw [← torusFirstStep_periodTranslate_edgeOrbit T a e hbe,
        ← torusFirstStep_periodTranslate_edgeOrbit T b g hbg, haf, hbf]
    obtain ⟨h₅, h₆⟩ := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hae hag hbe hbg horbit
    have heg : e = g := Prod.ext (hi v h₁ h₃ h₅) (hi v h₂ h₄ h₆)
    subst g
    apply Subtype.ext
    exact add_left_cancel (congrArg (fun e : HexVertex × HexVertex => e.1.1) (haf.trans hbf.symm))
  let kept := (Finset.univ : Finset (Fin n × E)).filter (fun vf => ∃ d, hit vf.1 vf.2 d)
  let lift (vf : kept) := (Finset.mem_filter.mp vf.property).2.choose
  let U := kept.attach.image lift
  refine ⟨U, ?_, ?_⟩
  · calc
      U.card ≤ kept.attach.card := Finset.card_image_le
      _ = kept.card := Finset.card_attach
      _ ≤ n * E.card := by
        simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
          (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × E)))
            (fun vf => ∃ d, hit vf.1 vf.2 d))
  intro A d hd
  refine lastModeUVCommonPeriodSource_eq_zeroSource_of_noHit p E A d.val ?_
  intro v e he f heq
  have hh : hit v f d := ⟨e, he, heq⟩
  let vf : kept := ⟨(v, f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hh⟩⟩⟩
  have hPin : hit v f (lift vf) := (Finset.mem_filter.mp vf.property).2.choose_spec
  have heq' := hu v f (lift vf) d hPin hh
  exact hd (Finset.mem_image.mpr ⟨vf, Finset.mem_attach _ _, heq'⟩)

/-- If the pinned lift embeds jointly with the physical source set,
the common-period source sum has no contribution away from the pin.
On the pin the original and projected factors agree, including for
free edges (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUVCommonPeriodSource_tsum_eq_of_jointChart
    {n : ℕ} (T : RGTorusShape) (p : Fin n → TorusFirstTreesPlanarInput)
    (E : Finset TorusFirstTreesPlanarSourceEdge) (A : E → ℂ)
    (V : Finset HexVertex) (hp : ∀ v, (p v).support ⊆ V)
    (hE : ∀ e ∈ E, e.val.1 ∈ V ∧ e.val.2 ∈ V)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (V : Set HexVertex)) :
    let torus (B : E → ℂ) := ∏ v, ((p v).project T (hi.mono (hp v))).elim
      (fun P => rgTorusPatternSourceMultiplier P (torusFirstTreesProjectedSource T E B))
      (fun e => Complex.exp (torusFirstTreesProjectedSource T E B e) - 1)
    (∑' d : rgPeriodLattice T.basis,
        (lastModeUVCommonPeriodSource p E A d.val - lastModeUVCommonPeriodSource p E 0 d.val)) =
      torus A - torus 0 := by
  intro torus
  have hoff (d : rgPeriodLattice T.basis) (hd : d ≠ 0) :
      lastModeUVCommonPeriodSource p E A d.val = lastModeUVCommonPeriodSource p E 0 d.val := by
    refine lastModeUVCommonPeriodSource_eq_zeroSource_of_noHit p E A d.val ?_
    intro v e he f hf
    obtain ⟨hadj, hblack, h₁, _⟩ := TorusFirstTreesPlanarInput.edges_spec (p v) he
    have ho : rgPlanarEdgeOrbit T e = rgPlanarEdgeOrbit T f.val.val := by
      rw [← torusFirstStep_periodTranslate_edgeOrbit T d e hblack, hf]
    have hq := (torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hadj f.val.property.1
      hblack f.val.property.2 ho).1
    have hb := hi (hp v h₁) (hE f.val f.property).1 hq
    apply hd
    apply Subtype.ext
    have hc : e.1.1 + d.val = f.val.val.1.1 := congrArg (fun e : HexVertex × HexVertex => e.1.1) hf
    exact add_left_cancel (hc.trans ((congrArg Prod.fst hb).symm.trans (add_zero _).symm))
  rw [tsum_eq_single 0 (fun d hd => sub_eq_zero.mpr (hoff d hd))]
  have hzero (B : E → ℂ) : lastModeUVCommonPeriodSource p E B 0 = torus B := by
    unfold lastModeUVCommonPeriodSource torus
    apply Finset.prod_congr rfl
    intro v _
    have ht := (TorusFirstTreesPlanarInput.project_sourceFactor_eq T (p v) E B V (hp v) hE hi).symm
    have he (e : HexVertex × HexVertex) : rgTranslatePlanarEdge 0 e = e := by
      cases e
      simp [rgTranslatePlanarEdge, translateHex]
    have hleft (q : TorusFirstTreesPlanarInput) :
        q.elim (fun P => rgPlanarPatternSourceMultiplier P
          (torusFirstTreesPlanarSource E B ∘ rgTranslatePlanarEdge 0))
          (fun e => Complex.exp (torusFirstTreesPlanarSource E B (rgTranslatePlanarEdge 0 e.val)) - 1) =
        q.sourceFactor E B := by
      cases q <;> simp only [TorusFirstTreesPlanarInput.sourceFactor, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, he, Function.comp_id, show rgTranslatePlanarEdge 0 = id from
          funext he]
    rw [hleft]
    exact ht
  exact congrArg₂ (· - ·) (hzero A) (hzero 0)

end TiltedIsing.Impl.Transfer
