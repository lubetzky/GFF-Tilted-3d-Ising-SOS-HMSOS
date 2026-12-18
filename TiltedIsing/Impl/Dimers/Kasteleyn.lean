-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.KasteleynRegion
public import TiltedIsing.Impl.Dimers.PatternAlgebra
public import TiltedIsing.Impl.Lozenge.PlaneFlipSign

/-!
# Positive weights and constant matching signs

Algebraic reductions for the honeycomb Kasteleyn problem at Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`]. The helpers here require constant permutation sign explicitly and do not
assert that the no-holes predicate implies it.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge

/-- The black coordinates in a finite region, enumerated by its black indexing. -/
noncomputable def honeycombRegionBlackCoordEquiv {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) : Fin n ≃ {p : HexCoord // blackVertex p ∈ R} where
  toFun b := ⟨(E.black b).1.1, by
    have hblack : blackVertex ((E.black b).1.1) = (E.black b).1 := by
      apply Prod.ext
      · rfl
      · exact (E.black b).2.2.symm
    simpa [hblack] using (E.black b).2.1⟩
  invFun p := E.black.symm ⟨blackVertex p.1, p.2, rfl⟩
  left_inv b := by
    apply E.black.injective
    simp only [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (E.black b).2.2.symm
  right_inv p := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    rfl

/-- The white coordinates in a finite region, enumerated by its white indexing. -/
noncomputable def honeycombRegionWhiteCoordEquiv {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) : Fin n ≃ {p : HexCoord // whiteVertex p ∈ R} where
  toFun w := ⟨(E.white w).1.1, by
    have hwhite : whiteVertex ((E.white w).1.1) = (E.white w).1 := by
      apply Prod.ext
      · rfl
      · exact (E.white w).2.2.symm
    simpa [hwhite] using (E.white w).2.1⟩
  invFun p := E.white.symm ⟨whiteVertex p.1, p.2, rfl⟩
  left_inv w := by
    apply E.white.injective
    simp only [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (E.white w).2.2.symm
  right_inv p := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    rfl

/-- Extend a finite region matching by a fixed complete exterior matching. -/
@[expose] noncomputable def honeycombRegionPlaneMap {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (M : BipartitePerfectMatching E.graph) (p : HexCoord) : HexCoord := by
  classical
  let β := honeycombRegionBlackCoordEquiv E
  let ω := honeycombRegionWhiteCoordEquiv E
  exact if hp : blackVertex p ∈ R then
    (ω (M.1 (β.symm ⟨p, hp⟩))).1
  else planeMatchingEquiv T p

/-- The finite matching and the exterior matching glue to a bijection on black
coordinates. -/
noncomputable def honeycombRegionPlaneEquiv {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) : HexCoord ≃ HexCoord := by
  classical
  let β := honeycombRegionBlackCoordEquiv E
  let ω := honeycombRegionWhiteCoordEquiv E
  let mT := planeMatchingEquiv T
  let f := honeycombRegionPlaneMap E T M
  have hcross (p q : HexCoord) (hp : blackVertex p ∈ R)
      (hq : blackVertex q ∉ R)
      (heq : (ω (M.1 (β.symm ⟨p, hp⟩))).1 = mT q) : False := by
    have hwR : whiteVertex (mT q) ∈ R := by
      have hw := (ω (M.1 (β.symm ⟨p, hp⟩))).2
      simpa [heq] using hw
    have hclosed' := hclosed (whiteVertex (mT q)) hwR
    have hinv := T.involutive (blackVertex q)
    rw [planeMatching_mate_black] at hinv
    rw [hinv] at hclosed'
    exact hq hclosed'
  have hinj : Function.Injective f := by
    intro p q hpq
    by_cases hp : blackVertex p ∈ R
    · by_cases hq : blackVertex q ∈ R
      · have hω : ω (M.1 (β.symm ⟨p, hp⟩)) =
            ω (M.1 (β.symm ⟨q, hq⟩)) := by
          apply Subtype.ext
          simpa [f, honeycombRegionPlaneMap, hp, hq, β, ω] using hpq
        have hb : β.symm ⟨p, hp⟩ = β.symm ⟨q, hq⟩ :=
          M.1.injective (ω.injective hω)
        have hcoord : (⟨p, hp⟩ : {p : HexCoord // blackVertex p ∈ R}) =
            ⟨q, hq⟩ := by
          have := congrArg β hb
          simpa [β] using this
        exact congrArg Subtype.val hcoord
      · exact False.elim (hcross p q hp hq (by
          simpa [f, honeycombRegionPlaneMap, hp, hq, β, ω, mT] using hpq))
    · by_cases hq : blackVertex q ∈ R
      · have hcontra := hcross q p hq hp (by
          simpa [f, honeycombRegionPlaneMap, hp, hq, β, ω, mT] using hpq.symm)
        exact hcontra.elim
      · have hpq' : mT p = mT q := by
          simpa [f, honeycombRegionPlaneMap, hp, hq, mT] using hpq
        exact mT.injective hpq'
  have hsurj : Function.Surjective f := by
    intro q
    by_cases hq : whiteVertex q ∈ R
    · let w := ω.symm ⟨q, hq⟩
      let b := M.1.symm w
      let bp := β b
      have hp : blackVertex bp.1 ∈ R := bp.2
      refine ⟨bp.1, ?_⟩
      simp [f, honeycombRegionPlaneMap, hp, β, ω, mT, bp, b, w]
    · let p := mT.symm q
      have hp : blackVertex p ∉ R := by
        intro hR
        have hT := hclosed (blackVertex p) hR
        have hwR : whiteVertex (mT p) ∈ R := by
          simpa [planeMatching_mate_black] using hT
        have hmp : mT p = q := by simp [p]
        exact hq (by simpa [hmp] using hwR)
      refine ⟨p, ?_⟩
      simp [f, honeycombRegionPlaneMap, hp, mT, p]
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

@[simp] theorem honeycombRegionPlaneEquiv_apply {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) (p : HexCoord) :
    honeycombRegionPlaneEquiv E T hclosed M p = honeycombRegionPlaneMap E T M p := rfl

/-- The glued coordinate bijection uses honeycomb edges at every black triangle. -/
theorem honeycombRegionPlaneEquiv_adjacent {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) (p : HexCoord) :
    honeycomb.Adj (blackVertex p)
      (whiteVertex (honeycombRegionPlaneEquiv E T hclosed M p)) := by
  classical
  let β := honeycombRegionBlackCoordEquiv E
  let ω := honeycombRegionWhiteCoordEquiv E
  by_cases hp : blackVertex p ∈ R
  · let b := β.symm ⟨p, hp⟩
    let w := M.1 b
    have hbedge := (E.mem_graph_edges b w).mp (M.2 b)
    have hbcoord : (E.black b).1 = blackVertex p := by
      have hc : (E.black b).1.1 = p := by
        simpa [β, honeycombRegionBlackCoordEquiv, b] using
          congrArg Subtype.val (β.apply_symm_apply (⟨p, hp⟩ :
            {p : HexCoord // blackVertex p ∈ R}))
      apply Prod.ext
      · exact hc
      · exact (E.black b).2.2
    have hwcoord : (E.white w).1 =
        whiteVertex (honeycombRegionPlaneMap E T M p) := by
      have hc : (ω w).1 = honeycombRegionPlaneMap E T M p := by
        simp [honeycombRegionPlaneMap, hp, β, ω, b, w]
      apply Prod.ext
      · change (E.white w).1.1 = honeycombRegionPlaneMap E T M p
        simpa [ω, honeycombRegionWhiteCoordEquiv] using hc
      · exact (E.white w).2.2
    simpa [hbcoord, hwcoord] using hbedge
  · simpa [honeycombRegionPlaneMap, hp] using
      planeMatchingEquiv_adjacent T p

/-- A finite perfect matching glued to a closed plane exterior is a complete plane
matching. -/
noncomputable def honeycombRegionPlaneExtension {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) : PlaneHoneycombMatching :=
  planeMatchingOfEquiv (honeycombRegionPlaneEquiv E T hclosed M)
    (honeycombRegionPlaneEquiv_adjacent E T hclosed M)

/-- The black-coordinate equivalence of the glued matching is the constructed region
and exterior bijection. -/
theorem honeycombRegionPlaneExtension_equiv {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) :
    planeMatchingEquiv (honeycombRegionPlaneExtension E T hclosed M) =
      honeycombRegionPlaneEquiv E T hclosed M :=
  planeMatchingEquiv_planeMatchingOfEquiv _ _

/-- At a black triangle outside the region, the glued matching uses the exterior mate. -/
theorem honeycombRegionPlaneExtension_mate_eq_black {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) (p : HexCoord)
    (hp : blackVertex p ∉ R) :
    (honeycombRegionPlaneExtension E T hclosed M).mate (blackVertex p) =
      T.mate (blackVertex p) := by
  rw [planeMatching_mate_black, planeMatching_mate_black,
    honeycombRegionPlaneExtension_equiv, honeycombRegionPlaneEquiv_apply]
  simp [honeycombRegionPlaneMap, hp]

/-- The glued matching agrees with the exterior matching at every triangle outside the
region. -/
theorem honeycombRegionPlaneExtension_mate_eq_of_not_mem {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M : BipartitePerfectMatching E.graph) (v : HexVertex) (hv : v ∉ R) :
    (honeycombRegionPlaneExtension E T hclosed M).mate v = T.mate v := by
  rcases v with ⟨p, b⟩
  cases b
  · change (honeycombRegionPlaneExtension E T hclosed M).mate (whiteVertex p) =
      T.mate (whiteVertex p)
    let q := (planeMatchingEquiv T).symm p
    have hqout : blackVertex q ∉ R := by
      intro hqR
      have hR := hclosed (blackVertex q) hqR
      have hm := planeMatching_mate_black T q
      have hcoord : planeMatchingEquiv T q = p := by simp [q]
      rw [hcoord] at hm
      exact hv (by simpa [hm, whiteVertex] using hR)
    have hTinv := T.involutive (blackVertex q)
    rw [planeMatching_mate_black] at hTinv
    have hcoord : planeMatchingEquiv T q = p := by simp [q]
    rw [hcoord] at hTinv
    have hblack := honeycombRegionPlaneExtension_mate_eq_black E T hclosed M q hqout
    have hExtBlack :
        (honeycombRegionPlaneExtension E T hclosed M).mate (blackVertex q) =
          whiteVertex p := by
      rw [hblack, planeMatching_mate_black, hcoord]
    have hExtEq : (honeycombRegionPlaneExtension E T hclosed M).mate
        (whiteVertex p) = blackVertex q := by
      apply Function.Involutive.injective
        (honeycombRegionPlaneExtension E T hclosed M).involutive
      calc
        (honeycombRegionPlaneExtension E T hclosed M).mate
            ((honeycombRegionPlaneExtension E T hclosed M).mate (whiteVertex p)) =
          whiteVertex p :=
            (honeycombRegionPlaneExtension E T hclosed M).involutive _
        _ = (honeycombRegionPlaneExtension E T hclosed M).mate (blackVertex q) :=
          hExtBlack.symm
    exact hExtEq.trans hTinv.symm
  · change (honeycombRegionPlaneExtension E T hclosed M).mate (blackVertex p) =
      T.mate (blackVertex p)
    exact honeycombRegionPlaneExtension_mate_eq_black E T hclosed M p (by
      simpa [blackVertex] using hv)

/-- Two finite matchings glued to one closed exterior differ only inside the finite
region. -/
theorem honeycombRegionPlaneExtension_finiteDisagreement {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (M N : BipartitePerfectMatching E.graph) :
    {v : HexVertex | (honeycombRegionPlaneExtension E T hclosed M).mate v ≠
      (honeycombRegionPlaneExtension E T hclosed N).mate v}.Finite := by
  have hsub : {v : HexVertex |
      (honeycombRegionPlaneExtension E T hclosed M).mate v ≠
        (honeycombRegionPlaneExtension E T hclosed N).mate v} ⊆ R := by
    intro v hv
    by_contra hout
    have hM := honeycombRegionPlaneExtension_mate_eq_of_not_mem E T hclosed M v hout
    have hN := honeycombRegionPlaneExtension_mate_eq_of_not_mem E T hclosed N v hout
    exact hv (hM.trans hN.symm)
  exact R.finite_toSet.subset hsub

/-- Finite matchings with the same closed exterior have the same permutation sign.
This is the common-exterior corollary of the plane relative-sign theorem. -/
theorem honeycombRegion_constantSign_of_planeExtension
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R) :
    ∀ M N : BipartitePerfectMatching E.graph,
      Equiv.Perm.sign M.1 = Equiv.Perm.sign N.1 := by
  classical
  intro M N
  let PM := honeycombRegionPlaneExtension E T hclosed M
  let PN := honeycombRegionPlaneExtension E T hclosed N
  let β := honeycombRegionBlackCoordEquiv E
  let ω := honeycombRegionWhiteCoordEquiv E
  let BR : Finset HexCoord := Finset.univ.image (fun b : Fin n => (β b).1)
  have hmemBR (p : HexCoord) : p ∈ BR ↔ blackVertex p ∈ R := by
    constructor
    · intro hp
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp
      exact (by simpa [hb] using (β b).2)
    · intro hp
      refine Finset.mem_image.mpr ⟨β.symm ⟨p, hp⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (β.apply_symm_apply ⟨p, hp⟩)
  have hfinite : {v : HexVertex | PM.mate v ≠ PN.mate v}.Finite := by
    simpa [PM, PN] using honeycombRegionPlaneExtension_finiteDisagreement E T hclosed M N
  obtain ⟨c₀, hheightFinite⟩ :=
    matchingHeight_eq_const_off_finite_of_planeDisagreement PM PN hfinite
  let S₀ := hheightFinite.toFinset ∪ BR
  let c := -c₀
  have hsupport : ∀ q, shiftedMatchingHeight PM c q ≠ matchingHeight PN q → q ∈ S₀ := by
    intro q hq
    have hbad : matchingHeight PM q - matchingHeight PN q - c₀ ≠ 0 := by
      intro hz
      apply hq
      dsimp [shiftedMatchingHeight, c]
      omega
    exact Finset.mem_union_left _ (hheightFinite.mem_toFinset.mpr hbad)
  let Big := planeHeightSignCarrier S₀
  have hBRBig : BR ⊆ Big := by
    intro q hq
    simp [Big, planeHeightSignCarrier]
    exact Or.inl (Finset.mem_union_right _ hq)
  let hagreeBig : ∀ q, q ∉ Big → planeMatchingEquiv PM q = planeMatchingEquiv PN q :=
    fun q hq => planeMatchingEquiv_eq_of_shiftedHeight_eq_off PM PN c S₀
      (by
        intro r hr
        by_contra hne
        exact hr (hsupport r hne)) q hq
  let hagreeBR : ∀ q, q ∉ BR → planeMatchingEquiv PM q = planeMatchingEquiv PN q := by
    intro q hq
    have hqR : blackVertex q ∉ R := by
      intro hR
      exact hq ((hmemBR q).2 hR)
    have hmate := honeycombRegionPlaneExtension_mate_eq_black E T hclosed M q hqR
    have hmate' := honeycombRegionPlaneExtension_mate_eq_black E T hclosed N q hqR
    rw [planeMatching_mate_black, planeMatching_mate_black] at hmate hmate'
    have hwhite : whiteVertex (planeMatchingEquiv PM q) =
        whiteVertex (planeMatchingEquiv PN q) := hmate.trans hmate'.symm
    simpa [whiteVertex] using congrArg Prod.fst hwhite
  have hbigfix : ∀ q, q ∉ Big → planeRelativePerm PM PN q = q := by
    intro q hq
    exact planeRelativePerm_apply_eq_self_of_equiv_eq PM PN q (hagreeBig q hq)
  have hbigSign : Equiv.Perm.sign (planePermOn Big (planeRelativePerm PM PN) hbigfix) = 1 := by
    simpa [planeRelativeSignOn, planeRelativePermOn] using
      planeRelativeSignOn_eq_one_of_heightSupport_aux S₀ PN
        (planeHeightDistanceOn S₀ (shiftedMatchingHeight PM c) (matchingHeight PN))
        PM c rfl hsupport
  have hBRfix : ∀ q, q ∉ BR → planeRelativePerm PM PN q = q := by
    intro q hq
    exact planeRelativePerm_apply_eq_self_of_equiv_eq PM PN q (hagreeBR q hq)
  have hBRSign : Equiv.Perm.sign (planeRelativePermOn BR PM PN hagreeBR) = 1 := by
    have hext := planePermOn_sign_eq_of_subset BR Big (planeRelativePerm PM PN) hBRBig hBRfix
    have hsmall : Equiv.Perm.sign (planePermOn BR (planeRelativePerm PM PN) hBRfix) = 1 := by
      calc
        Equiv.Perm.sign (planePermOn BR (planeRelativePerm PM PN) hBRfix) =
            Equiv.Perm.sign (planePermOn Big (planeRelativePerm PM PN) hbigfix) := hext.symm
        _ = 1 := hbigSign
    simpa [planeRelativePermOn] using hsmall
  let eBR : {p : HexCoord // p ∈ BR} ≃
      {p : HexCoord // blackVertex p ∈ R} :=
    Equiv.ofBijective
      (fun p : {p : HexCoord // p ∈ BR} =>
        (⟨p.1, (hmemBR p.1).mp p.2⟩ : {p : HexCoord // blackVertex p ∈ R}))
      (by
        constructor
        · intro a b hab
          exact Subtype.ext (congrArg
            (fun x : {p : HexCoord // blackVertex p ∈ R} => x.1) hab)
        · intro p
          refine ⟨⟨p.1, (hmemBR p.1).mpr p.2⟩, ?_⟩
          apply Subtype.ext
          rfl)
  let e := eBR.trans β.symm
  have hmapM (b : Fin n) :
      planeMatchingEquiv PM (β b).1 = (ω (M.1 b)).1 := by
    rw [honeycombRegionPlaneExtension_equiv, honeycombRegionPlaneEquiv_apply]
    unfold honeycombRegionPlaneMap
    rw [dite_eq_left (β b).2, β.symm_apply_apply]
  have hmapN (b : Fin n) :
      planeMatchingEquiv PN (β b).1 = (ω (N.1 b)).1 := by
    rw [honeycombRegionPlaneExtension_equiv, honeycombRegionPlaneEquiv_apply]
    unfold honeycombRegionPlaneMap
    rw [dite_eq_left (β b).2, β.symm_apply_apply]
  let πBR := planeRelativePermOn BR PM PN hagreeBR
  have hrestrict (b : Fin n) :
      πBR (e.symm b) = e.symm (N.1.symm (M.1 b)) := by
    apply Subtype.ext
    have hp : (e.symm b).1 = (β b).1 := by
      change (eBR.symm (β b)).1 = (β b).1
      have h := eBR.apply_symm_apply (β b)
      exact congrArg Subtype.val h
    have hrel : planeRelativePerm PM PN (β b).1 =
        (β (N.1.symm (M.1 b))).1 := by
      rw [planeRelativePerm_apply, hmapM b]
      have hinv : (planeMatchingEquiv PN).symm ((ω (M.1 b)).1) =
          (β (N.1.symm (M.1 b))).1 := by
        apply (planeMatchingEquiv PN).injective
        rw [Equiv.apply_symm_apply, hmapN]
        simp
      exact hinv
    rw [planeRelativePermOn_apply_val, hp]
    have hecoord : (e.symm (N.1.symm (M.1 b))).1 =
        (β (N.1.symm (M.1 b))).1 := by
      change (eBR.symm (β (N.1.symm (M.1 b)))).1 = _
      exact congrArg Subtype.val (eBR.apply_symm_apply _)
    rw [hecoord]
    exact hrel
  have hconj : (e.symm.trans πBR).trans e = N.1.symm * M.1 := by
    ext b
    have h := congrArg e (hrestrict b)
    simpa [Equiv.trans_apply] using congrArg Fin.val h
  have hrelSign : Equiv.Perm.sign (N.1.symm * M.1) = 1 := by
    calc
      Equiv.Perm.sign (N.1.symm * M.1) =
          Equiv.Perm.sign ((e.symm.trans πBR).trans e) := by rw [hconj]
      _ = Equiv.Perm.sign πBR := by simp
      _ = 1 := hBRSign
  have hproduct : Equiv.Perm.sign N.1 * Equiv.Perm.sign M.1 = 1 := by
    simpa [Equiv.Perm.sign_mul, Equiv.Perm.sign_symm] using hrelSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign N.1) with hN | hN
  · rw [hN] at hproduct
    have hM : Equiv.Perm.sign M.1 = 1 := by simpa using hproduct
    exact hM.trans hN.symm
  · have hproduct' := congrArg (fun x : ℤˣ => (-1) * x) hproduct
    rw [hN] at hproduct'
    have hM : Equiv.Perm.sign M.1 = -1 := by simpa using hproduct'
    exact hM.trans hN.symm

/-- Nonnegative real edge weights equal their matching magnitudes after embedding into `ℂ`.
Weights off the graph are unrestricted. -/
theorem bipartiteMatchingMagnitude_of_nonneg {n : ℕ} {G : FiniteBipartiteGraph n}
    (K : Fin n × Fin n → ℝ) (hK : ∀ e ∈ G.edges, 0 ≤ K e)
    (M : BipartitePerfectMatching G) :
    bipartiteMatchingMagnitude (fun e => (K e : ℂ)) M =
      ∏ b, (K (b, M.1 b) : ℂ) := by
  unfold bipartiteMatchingMagnitude
  have hn : ∀ b, ‖(K (b, M.1 b) : ℂ)‖ = K (b, M.1 b) := by
    intro b
    exact Complex.norm_of_nonneg (hK _ (M.2 b))
  simp_rw [hn]
  push_cast
  rfl

/-- For nonnegative real edge weights, a common permutation sign gives the common
Kasteleyn phase of the proof of Lemma 4.2 [`lem:pattern-algebra`]. This is an algebraic helper, not the geometric theorem. -/
theorem commonBipartiteKasteleynPhase_of_constantSign {n : ℕ}
    {G : FiniteBipartiteGraph n} (K : Fin n × Fin n → ℝ)
    (hK : ∀ e ∈ G.edges, 0 ≤ K e) (s : ℤˣ)
    (hs : ∀ M : BipartitePerfectMatching G, Equiv.Perm.sign M.1 = s) :
    CommonBipartiteKasteleynPhase G (fun e => (K e : ℂ)) (s : ℂ) := by
  intro M
  rw [bipartiteMatchingMagnitude_of_nonneg K hK M, hs M]

/-- Constant permutation signs yield a phase equal to `1` or `-1`, including when the
matching type is empty. Strict positivity is required only on edges. -/
theorem exists_commonBipartiteKasteleynPhase_of_constantSign {n : ℕ}
    {G : FiniteBipartiteGraph n} (K : Fin n × Fin n → ℝ)
    (hK : ∀ e ∈ G.edges, 0 < K e)
    (hs : ∀ M N : BipartitePerfectMatching G,
      Equiv.Perm.sign M.1 = Equiv.Perm.sign N.1) :
    ∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧
      CommonBipartiteKasteleynPhase G (fun e => (K e : ℂ)) θ := by
  classical
  by_cases hM : Nonempty (BipartitePerfectMatching G)
  · obtain ⟨M⟩ := hM
    refine ⟨(Equiv.Perm.sign M.1 : ℂ), ?_,
      commonBipartiteKasteleynPhase_of_constantSign K (fun e he => (hK e he).le)
        _ (fun N => hs N M)⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign M.1) with h | h
    · left
      simp [h]
    · right
      simp [h]
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro M
    exact (hM ⟨M⟩).elim

/-- Positive edge weights and one exhibited matching make the zero-source kernel
invertible whenever the matching signs are constant. The determinant is the common
phase times a strictly positive sum of matching weights. -/
theorem bipartiteSourceKernel_det_ne_zero_of_constantSign_and_matching {n : ℕ}
    {G : FiniteBipartiteGraph n} (K : Fin n × Fin n → ℝ)
    (hpos : ∀ e ∈ G.edges, 0 < K e)
    (hs : ∀ M N : BipartitePerfectMatching G,
      Equiv.Perm.sign M.1 = Equiv.Perm.sign N.1)
    (M₀ : BipartitePerfectMatching G) :
    (bipartiteSourceKernel G (fun e => (K e : ℂ)) 0).det ≠ 0 := by
  classical
  obtain ⟨θ, hθcases, hphase⟩ := exists_commonBipartiteKasteleynPhase_of_constantSign
    K hpos hs
  have hθ : θ ≠ 0 := by
    rcases hθcases with h | h <;> simp [h]
  have hprod (M : BipartitePerfectMatching G) :
      0 < ∏ b, K (b, M.1 b) :=
    Finset.prod_pos fun b _ => hpos (b, M.1 b) (M.2 b)
  have hsum : 0 < ∑ M : BipartitePerfectMatching G, ∏ b, K (b, M.1 b) := by
    apply Finset.sum_pos
    · intro M _
      exact hprod M
    · exact ⟨M₀, Finset.mem_univ _⟩
  have hsumComplex :
      (∑ M : BipartitePerfectMatching G,
        bipartiteMatchingMagnitude (fun e => (K e : ℂ)) M) =
        ((∑ M : BipartitePerfectMatching G, ∏ b, K (b, M.1 b) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro M _
    rw [bipartiteMatchingMagnitude_of_nonneg K (fun e he => (hpos e he).le) M]
    simp
  have hsumNe :
      (∑ M : BipartitePerfectMatching G,
        bipartiteMatchingMagnitude (fun e => (K e : ℂ)) M) ≠ 0 := by
    rw [hsumComplex]
    exact Complex.ofReal_ne_zero.mpr hsum.ne'
  have hdet := bipartiteFreeDeterminant_of_commonPhase
    (fun e => (K e : ℂ)) θ hphase
  intro hz
  have hmul : θ * (∑ M : BipartitePerfectMatching G,
      bipartiteMatchingMagnitude (fun e => (K e : ℂ)) M) = 0 := hdet.symm.trans hz
  rcases mul_eq_zero.mp hmul with hθzero | hsumZero
  · exact hθ hθzero
  · exact hsumNe hsumZero

/-- The normalized clause of `patternAlgebra` follows from constant signs and positive
real edge weights. Applying this algebraic helper to a general `HoneycombHoleFree`
region still requires the deferred hole-free constant-sign theorem. The common-exterior
case is provided below. Nonvanishing is the normalization condition. -/
theorem bipartitePatternNormalizedIdentity_of_constantSign {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K : Fin n × Fin n → ℝ) (A : Fin n × Fin n → ℂ)
    (hpos : ∀ e ∈ G.edges, 0 < K e)
    (hs : ∀ M N : BipartitePerfectMatching G,
      Equiv.Perm.sign M.1 = Equiv.Perm.sign N.1)
    (hK : (bipartiteSourceKernel G (fun e => (K e : ℂ)) 0).det ≠ 0) :
    bipartiteFreeExpectation (fun e => (K e : ℂ)) (fun M =>
      bipartitePatternPolynomial c M * Complex.exp (bipartiteMatchingSourceSum M A)) =
    gaussianExpectation (bipartiteSourceKernel G (fun e => (K e : ℂ)) 0) hK
      (bipartiteSourceInteractionExponential c (fun e => (K e : ℂ)) A) := by
  obtain ⟨θ, _, hθ⟩ := exists_commonBipartiteKasteleynPhase_of_constantSign K hpos hs
  exact bipartitePatternNormalizedIdentity c _ A θ hθ hK

/-- The normalized pattern identity for a finite matching glued to a closed plane
exterior. Constant sign supplies the phase, and positive weights plus the displayed
matching supply kernel nonvanishing (Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
theorem honeycombRegion_patternNormalizedIdentity_of_planeExtension
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (c : BipartitePattern E.graph → ℂ)
    (K : Fin n × Fin n → ℝ) (A : Fin n × Fin n → ℂ)
    (hpos : ∀ e ∈ E.graph.edges, 0 < K e)
    (M₀ : BipartitePerfectMatching E.graph) :
    ∃ hK : (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0).det ≠ 0,
      bipartiteFreeExpectation (fun e => (K e : ℂ)) (fun M =>
        bipartitePatternPolynomial c M *
          Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0)
        hK (bipartiteSourceInteractionExponential c (fun e => (K e : ℂ)) A) := by
  have hsign : ∀ M N : BipartitePerfectMatching E.graph,
      Equiv.Perm.sign M.1 = Equiv.Perm.sign N.1 :=
    honeycombRegion_constantSign_of_planeExtension E T hclosed
  have hK := bipartiteSourceKernel_det_ne_zero_of_constantSign_and_matching
    K hpos hsign M₀
  exact ⟨hK, bipartitePatternNormalizedIdentity_of_constantSign c K A hpos hsign hK⟩

/-
Statement — conditional algebraic helper, NOT a completed source node

Lean statement, verbatim:

theorem bipartitePatternNormalizedIdentity_of_constantSign {n: ℕ}
 {G: FiniteBipartiteGraph n} (c: BipartitePattern G → ℂ)
 (K: Fin n × Fin n → ℝ) (A: Fin n × Fin n → ℂ)
 (hpos: ∀ e ∈ G.edges, 0 < K e)
 (hs: ∀ M N: BipartitePerfectMatching G,
 Equiv.Perm.sign M.1 = Equiv.Perm.sign N.1)
 (hK: (bipartiteSourceKernel G (fun e => (K e: ℂ)) 0).det ≠ 0):
 bipartiteFreeExpectation (fun e => (K e: ℂ)) (fun M =>
 bipartitePatternPolynomial c M * Complex.exp (bipartiteMatchingSourceSum M A)) =
 gaussianExpectation (bipartiteSourceKernel G (fun e => (K e: ℂ)) 0) hK
 (bipartiteSourceInteractionExponential c (fun e => (K e: ℂ)) A)

* Finite bipartite carrier: `{n: ℕ}` and `{G: FiniteBipartiteGraph n}`.
* Pattern coefficients and sources: `c` and `A`, unrestricted.
* Positive real weights on edges only: `K` and `hpos`; nonedge values are unrestricted.
* Well-defined normalization: `hK`, only in this normalized helper.
* Normalized equality (Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`]): the conclusion.
* `hs` is an EXTRA proof ingredient. The distinct `_of_constantSign` name marks this
 as a conditional helper; this is not the requested no-phase-premise source result.

The general finite-region targets remain deferred: `HoneycombHoleFree` is defined in
`KasteleynRegion`, but neither constant sign nor the normalized clause is derived from
that predicate alone. This file proves the common-exterior theorem
`honeycombRegion_constantSign_of_planeExtension` and its positive-weight normalized
corollary. These suffice for selected entropy patches when their construction supplies
an exhibited matching and the closed exterior matching required by the theorem.

The general hole-free theorem depends on a discrete Jordan/Euler theorem on the `honeycomb`: for a simple cycle of length `2 * l`, construct a finite strict interior
and prove that edges leaving its closure meet the cycle, together with the face/vertex
count `l = 1 + 2*f - v`. Then a matching that alternates on the cycle must preserve
the strict interior, giving even `v`. `HoneycombHoleFree.fill_finite` proves the filling
step once the separation data are available, but constructs no such data. Mathlib's
abstract `Walk.IsCycle` and matching symmetric-difference APIs provide no planar interior
or Euler count. The geometry modules provide triangle regions and metric estimates,
not this cycle-separation theorem. This module does not formalize that theorem.
-/

end TiltedIsing.Impl.Dimers

end
