-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalReferenceFilter
public import TiltedIsing.Impl.Ising.PlanarContourRestrictedGasTV

import Mathlib.Tactic

/-! # Window pushforwards and covariance for contour kernels

The source's local reconstruction is a pushforward of the restricted contour law. This module
isolates the finite-window law transport and the common-rerooting covariance calculation needed
to assemble `prop:ising-contour-kernel#locality-versions` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Ising.MatchingCylinder

namespace TiltedIsing.Impl.Ising

/-- If a carrier equivalence transports the normalized contour law and the window observables
commute with that equivalence, their pushed-forward window laws are equal. This is the abstract
step from equality of confined contour laws to equality of reconstructed spin-window laws. -/
theorem finiteGasObservablePMF_eq_of_equiv
    {G H : ContourGasCarrier} {z : G.Carrier → NNReal} {w : H.Carrier → NNReal}
    {L : Set G.Carrier} {M : Set H.Carrier}
    (e : G.Carrier ≃ H.Carrier)
    (hallowed : ∀ x, x ∈ L ↔ e x ∈ M)
    (hcompatible : ∀ x y, ContourGas.Compatible G x y ↔
      ContourGas.Compatible H (e x) (e y))
    (hactivity : ∀ x, z x = w (e x))
    (π : ContourGas.Law z L) (ρ : ContourGas.Law w M)
    {Ω : Type*} (observeG : Finset G.Carrier → Ω)
    (observeH : Finset H.Carrier → Ω)
    (hobserve : ∀ F : ContourGas.GasAllowedFamily (G := G) L,
      observeG F.val.val = observeH
        (gasAllowedFamilyEquiv e hallowed hcompatible F).val.val) :
    finiteGasObservablePMF π observeG = finiteGasObservablePMF ρ observeH := by
  let E := gasAllowedFamilyEquiv e hallowed hcompatible
  have hlaw : (ContourGas.lawPMF π).map E = ContourGas.lawPMF ρ :=
    contourGas_lawPMF_map_eq_of_equiv e hallowed hcompatible z w hactivity π ρ
  change (ContourGas.lawPMF π).map (fun F => observeG F.val.val) =
    (ContourGas.lawPMF ρ).map (fun F => observeH F.val.val)
  calc
    _ = ((ContourGas.lawPMF π).map E).map
        (fun F => observeH F.val.val) := by
      rw [PMF.map_comp]
      congr 1
      funext F
      exact hobserve F
    _ = (ContourGas.lawPMF ρ).map (fun F => observeH F.val.val) := by rw [hlaw]

/-- A gas carrier restricted to a set, represented by the subtype of allowed contour types. -/
def contourGasSubtypeCarrier (G : ContourGasCarrier) (U : Set G.Carrier) : ContourGasCarrier where
  Carrier := {γ : G.Carrier // γ ∈ U}
  compatible γ δ := ContourGas.Compatible G γ.1 δ.1
  compatible_symm := by
    intro γ δ h
    exact ContourGas.compatible_symm h

/-- A gas family supported in `U` is exactly a compatible family of the subtype carrier. This
family-level equivalence allows finite restricted laws to be compared even when the ambient
contour carriers themselves are not equivalent. -/
noncomputable def contourGasAllowedFamily_subtypeEquiv
    (G : ContourGasCarrier) (U : Set G.Carrier) :
    ContourGas.GasAllowedFamily (G := G) U ≃
      ContourGas.GasAllowedFamily
        (G := contourGasSubtypeCarrier G U) (Set.univ : Set (contourGasSubtypeCarrier G U).Carrier) := by
  classical
  let valE : {γ : G.Carrier // γ ∈ U} ↪ G.Carrier :=
    ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  refine
    { toFun := fun F => by
        let f : {γ : G.Carrier // γ ∈ F.val.val} ↪ {γ : G.Carrier // γ ∈ U} :=
          ⟨fun γ => ⟨γ.1, F.property (by simpa using γ.2)⟩,
            fun γ δ h => Subtype.ext
              (congrArg (fun z : {γ : G.Carrier // γ ∈ U} => z.1) h)⟩
        let S := F.val.val.attach.map f
        have hpair : (S : Set {γ : G.Carrier // γ ∈ U}).Pairwise
            (ContourGas.Compatible (contourGasSubtypeCarrier G U)) := by
          intro γ hγ δ hδ hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hγ)
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hδ)
          change ContourGas.Compatible G a.1 b.1
          apply F.val.property (by simpa using ha) (by simpa using hb)
          intro hab
          apply hne
          exact Subtype.ext hab
        exact ⟨⟨S, hpair⟩, by simp⟩
      invFun := fun F => by
        let S := F.val.val.map valE
        have hpair : (S : Set G.Carrier).Pairwise (ContourGas.Compatible G) := by
          intro γ hγ δ hδ hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hγ
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hδ
          change ContourGas.Compatible G a.1 b.1
          have hab : a ≠ b := by
            intro hab
            apply hne
            subst b
            rfl
          exact F.val.property (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
        refine ⟨⟨S, hpair⟩, ?_⟩
        intro γ hγ
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hγ
        exact a.2
      left_inv := by
        intro F
        apply Subtype.ext
        apply Subtype.ext
        let f : {γ : G.Carrier // γ ∈ F.val.val} ↪ {γ : G.Carrier // γ ∈ U} :=
          ⟨fun γ => ⟨γ.1, F.property (by simpa using γ.2)⟩,
            fun γ δ h => Subtype.ext
              (congrArg (fun z : {γ : G.Carrier // γ ∈ U} => z.1) h)⟩
        have hf : f.trans valE = Function.Embedding.subtype _ := by
          ext γ
          rfl
        change ((F.val.val.attach.map f).map valE) = F.val.val
        rw [Finset.map_map, hf, Finset.attach_map_val]
      right_inv := by
        intro F
        apply Subtype.ext
        apply Subtype.ext
        let S := F.val.val.map valE
        let f : {γ : G.Carrier // γ ∈ S} ↪ {γ : G.Carrier // γ ∈ U} :=
          ⟨fun γ => ⟨γ.1, by
              obtain ⟨a, ha, hval⟩ := Finset.mem_map.mp γ.2
              rw [← hval]
              change a.1 ∈ U
              exact a.2⟩,
            fun γ δ h => Subtype.ext
              (congrArg (fun z : {γ : G.Carrier // γ ∈ U} => z.1) h)⟩
        have hf : f.trans valE = Function.Embedding.subtype _ := by
          ext γ
          rfl
        change S.attach.map f = F.val.val
        apply Finset.map_injective valE
        calc
          (S.attach.map f).map valE = S.attach.map (f.trans valE) := by
            rw [Finset.map_map]
          _ = S.attach.map (Function.Embedding.subtype _) := by rw [hf]
          _ = S := Finset.attach_map_val
          _ = F.val.val.map valE := rfl }

/-- The source-local planar window law uses the full-lattice carrier restricted by the source's
fixed-reference compatibility and enlarged-support condition. -/
theorem planarSourceFixedReferenceLocalContour_mem_iff
    (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) (γ : PlanarContour) :
    γ ∈ fullLatticeReferenceLocalContours reference A r ↔
      planarContourAllowedNear A r γ ∧
        fullLatticeContourCompatibleWithReference reference γ := by
  rw [mem_fullLatticeReferenceLocalContours]
  exact and_comm

/-- Parity reconstruction on a retained quotient-carrier family, read at planar representatives. -/
def matchingCylinderFixedReferenceCarrierWindowSpins
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (A : Finset Cube)
    (X : Finset (MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ)) : A → Bool :=
  fun x => Bool.xor (referenceQ (QuotientAddGroup.mk x))
    (decide (((X.filter fun γ => γ.1.1.filling (QuotientAddGroup.mk x) = true).card % 2) = 1))

/-- Parity reconstruction on the corresponding planar fixed-reference carrier. -/
def planarFixedReferenceCarrierWindowSpins
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (A : Finset Cube)
    (X : Finset (PlanarFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ)) : A → Bool :=
  fun x => Bool.xor (reference x)
    (decide (((X.filter fun γ => γ.1.1.filling x = true).card % 2) = 1))

/-- The confined quotient and planar fixed-reference gas laws push forward to the same spin
window law under the lift, when the observed planar representatives lie in `D`. -/
theorem matchingCylinderFixedReferenceLocalCarrierWindowPMF_eq_planar
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (β : ℝ) (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x))
    (A : Finset Cube) (hA : ∀ x ∈ A, x ∈ D) :
    finiteGasObservablePMF
        (ContourGas.finiteLaw
          (G := matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          (matchingCylinderFixedReferenceLocalContourActivity
            (β := β) (P := P) (D := D) (hGraph := hGraph)
            (reference := reference) (referenceQ := referenceQ))
          (matchingCylinderFixedReferenceLocalContourCarrierFinset
            P D hGraph reference referenceQ href))
        (matchingCylinderFixedReferenceCarrierWindowSpins
          P D hGraph reference referenceQ A) =
      finiteGasObservablePMF
        (ContourGas.finiteLaw
          (G := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          (planarFixedReferenceLocalContourActivity
            (β := β) (P := P) (D := D) (hGraph := hGraph)
            (reference := reference) (referenceQ := referenceQ))
          (planarFixedReferenceLocalContourCarrierFinset
            P D hGraph reference referenceQ))
        (planarFixedReferenceCarrierWindowSpins
          P D hGraph reference referenceQ A) := by
  classical
  let G := matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ
  let H := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ
  let e := matchingCylinderLocalFixedReferenceContourEquiv
    P D hGraph reference referenceQ href
  let Sc := matchingCylinderFixedReferenceLocalContourCarrierFinset
    P D hGraph reference referenceQ href
  let Tc := planarFixedReferenceLocalContourCarrierFinset
    P D hGraph reference referenceQ
  let S : Set (MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) := (Sc : Set _)
  let T : Set (PlanarFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) := (Tc : Set _)
  let z : G.Carrier → NNReal := matchingCylinderFixedReferenceLocalContourActivity
    (β := β) (P := P) (D := D) (hGraph := hGraph)
    (reference := reference) (referenceQ := referenceQ)
  let w : H.Carrier → NNReal := planarFixedReferenceLocalContourActivity
    (β := β) (P := P) (D := D) (hGraph := hGraph)
    (reference := reference) (referenceQ := referenceQ)
  let π : ContourGas.Law z S := by
    dsimp [S]
    exact ContourGas.finiteLaw (G := G) z Sc
  let ρ : ContourGas.Law w T := by
    dsimp [T]
    exact ContourGas.finiteLaw (G := H) w Tc
  have hallowed : ∀ γ : G.Carrier, γ ∈ S ↔ e γ ∈ T := by
    intro γ
    constructor
    · intro _
      change e γ ∈ Tc
      exact mem_planarFixedReferenceLocalContourCarrierFinset
        P D hGraph reference referenceQ (e γ)
    · intro _
      change γ ∈ Sc
      exact mem_matchingCylinderFixedReferenceLocalContourCarrierFinset
        P D hGraph reference referenceQ href γ
  have hdata := matchingCylinderLocalFixedReferenceContourEquiv_gasData
    P D hGraph reference referenceQ href
  have hcompatible : ∀ γ δ, ContourGas.Compatible G γ δ ↔
      ContourGas.Compatible H (e γ) (e δ) := hdata.1
  have hactivity : ∀ γ : G.Carrier, z γ = w (e γ) := hdata.2 β
  have hfill (γ : G.Carrier) (x : Cube) (hx : x ∈ D) :
      (e γ).1.1.filling x = γ.1.1.filling (QuotientAddGroup.mk x) := by
    change (matchingCylinderLocalContourPlanarEquiv P D hGraph γ.1).1.filling x = _
    rw [matchingCylinderLocalContourPlanarEquiv_apply_val,
      matchingCylinderContour_localPlanarLift_filling]
    simp [matchingCylinderLocalFillingLift, hx]
  have hobserve : ∀ F : ContourGas.GasAllowedFamily (G := G) S,
      matchingCylinderFixedReferenceCarrierWindowSpins
          P D hGraph reference referenceQ A F.val.val =
        planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A
          (gasAllowedFamilyEquiv (G := G) (H := H) (L := S) (M := T)
            e hallowed hcompatible F).val.val := by
    intro F
    funext x
    have hxD := hA x.1 x.2
    have hreference := href x.1 hxD
    let X := F.val.val
    let Y := (gasAllowedFamilyEquiv (G := G) (H := H) (L := S) (M := T)
      e hallowed hcompatible F).val.val
    have hfamily : Y = X.map e.toEmbedding := by
      change Equiv.finsetCongr e X = X.map e.toEmbedding
      exact Equiv.finsetCongr_apply e X
    have hfilter :
        Y.filter (fun γ => γ.1.1.filling x.1 = true) =
          (X.filter (fun γ => γ.1.1.filling (QuotientAddGroup.mk x.1) = true)).map
            e.toEmbedding := by
      calc
        _ = (X.map e.toEmbedding).filter
            (fun γ => γ.1.1.filling x.1 = true) := by
          rw [hfamily]
          rfl
        _ = (X.filter (fun γ => (e γ).1.1.filling x.1 = true)).map
              e.toEmbedding := Finset.filter_map
        _ = (X.filter (fun γ => γ.1.1.filling
              (QuotientAddGroup.mk x.1) = true)).map e.toEmbedding := by
          have hpred : X.filter (fun γ => (e γ).1.1.filling x.1 = true) =
              X.filter (fun γ => γ.1.1.filling
                (QuotientAddGroup.mk x.1) = true) := by
            exact Finset.filter_congr (s := X) (fun γ _ => by
              rw [hfill γ x.1 hxD])
          exact congrArg (fun U : Finset G.Carrier => U.map e.toEmbedding) hpred
    have hcard :
        (Y.filter (fun γ => γ.1.1.filling x.1 = true)).card =
          (X.filter (fun γ => γ.1.1.filling
            (QuotientAddGroup.mk x.1) = true)).card := by
      rw [hfilter]
      exact Finset.card_map e.toEmbedding
    simp only [matchingCylinderFixedReferenceCarrierWindowSpins,
      planarFixedReferenceCarrierWindowSpins]
    change Bool.xor (referenceQ (QuotientAddGroup.mk x.1))
        (decide (((X.filter fun γ => γ.1.1.filling
          (QuotientAddGroup.mk x.1) = true).card % 2) = 1)) =
      Bool.xor (reference x.1)
        (decide (((Y.filter fun γ => γ.1.1.filling x.1 = true).card % 2) = 1))
    rw [hreference]
    have hparity :
        decide (((X.filter fun γ => γ.1.1.filling
            (QuotientAddGroup.mk x.1) = true).card % 2) = 1) =
          decide (((Y.filter fun γ => γ.1.1.filling x.1 = true).card % 2) = 1) := by
      exact congrArg (fun n : ℕ => decide (n % 2 = 1)) hcard.symm
    exact congrArg (Bool.xor (referenceQ (QuotientAddGroup.mk x.1))) hparity
  have hpmf := finiteGasObservablePMF_eq_of_equiv
    (G := G) (H := H) (e := e) (hallowed := hallowed)
    (hcompatible := hcompatible) (hactivity := hactivity) (π := π) (ρ := ρ)
    (observeG := matchingCylinderFixedReferenceCarrierWindowSpins
      P D hGraph reference referenceQ A)
    (observeH := planarFixedReferenceCarrierWindowSpins
      P D hGraph reference referenceQ A) (hobserve := hobserve)
  change finiteGasObservablePMF π
      (matchingCylinderFixedReferenceCarrierWindowSpins
        P D hGraph reference referenceQ A) =
    finiteGasObservablePMF ρ
      (planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A)
  exact hpmf

/-- Quotient distance to a retained window representative agrees with the covering distance when
the radius-`r` neighborhood is retained and the quotient graph map is a embedding. -/
theorem matchingCylinderDistanceWithin_mk_window_iff
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A r → x ∈ D)
    (a : Cube) (ha : a ∈ A) (x : Cube) (hx : x ∈ D) :
    matchingCylinderDistanceWithin (QuotientAddGroup.mk x : MatchingCylinderCube P)
      (QuotientAddGroup.mk a) r ↔ planarDistanceWithin a x r := by
  constructor
  · rintro ⟨d, hd, hd₁, hd₂, hd₃⟩
    have hdist : planarDistanceWithin a (a + d) r := by
      refine ⟨?_, ?_, ?_⟩
      · change |a.1 - (a.1 + d.1)| ≤ r
        rw [show a.1 - (a.1 + d.1) = -d.1 by ring, abs_neg]
        exact hd₁
      · change |a.2.1 - (a.2.1 + d.2.1)| ≤ r
        rw [show a.2.1 - (a.2.1 + d.2.1) = -d.2.1 by ring, abs_neg]
        exact hd₂
      · change |a.2.2 - (a.2.2 + d.2.2)| ≤ r
        rw [show a.2.2 - (a.2.2 + d.2.2) = -d.2.2 by ring, abs_neg]
        exact hd₃
    have hclass :
        (QuotientAddGroup.mk (a + d) : MatchingCylinderCube P) =
          QuotientAddGroup.mk x := by
      calc
        QuotientAddGroup.mk (a + d) =
            QuotientAddGroup.mk a + QuotientAddGroup.mk d := by
          rw [QuotientAddGroup.mk_add]
        _ = QuotientAddGroup.mk a +
            (QuotientAddGroup.mk x - QuotientAddGroup.mk a) := by rw [hd]
        _ = QuotientAddGroup.mk x := by abel
    have hnear : a + d ∈ planarCubeNeighborhood A r := by
      exact ⟨a, ha, hdist⟩
    have hy : a + d ∈ D := hretained (a + d) hnear
    have hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
    have heq : x = a + d := (hinj x hx (a + d) hy hclass.symm)
    simpa [heq] using hdist
  · intro hdist
    rcases hdist with ⟨hd₁, hd₂, hd₃⟩
    refine ⟨x - a, ?_, ?_, ?_, ?_⟩
    · change (QuotientAddGroup.mk (x - a) : MatchingCylinderCube P) =
        QuotientAddGroup.mk x - QuotientAddGroup.mk a
      simp only [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
    · simpa [abs_sub_comm] using hd₁
    · simpa [abs_sub_comm] using hd₂
    · simpa [abs_sub_comm] using hd₃

/-- The quotient radius-`r` neighborhood of a window represented in the retained chart has
exactly the planar representatives in that window's radius-`r` neighborhood. -/
theorem matchingCylinderWindowNeighborhood_preimage
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A r → x ∈ D)
    (x : Cube) (hx : x ∈ D) :
    x ∈ planarCubeNeighborhood A r ↔
      ∃ a ∈ A, matchingCylinderDistanceWithin
        (QuotientAddGroup.mk x : MatchingCylinderCube P) (QuotientAddGroup.mk a) r := by
  rw [planarCubeNeighborhood]
  constructor
  · rintro ⟨a, ha, hdist⟩
    exact ⟨a, ha,
      (matchingCylinderDistanceWithin_mk_window_iff P D A r hGraph hretained
        a ha x hx).2 hdist⟩
  · rintro ⟨a, ha, hdist⟩
    exact ⟨a, ha,
      (matchingCylinderDistanceWithin_mk_window_iff P D A r hGraph hretained
        a ha x hx).1 hdist⟩

/-- Every point in the planar region of a lift projects into the quotient contour region.
The filling case follows from zero extension; boundary anchors follow from the exact retained
boundary identity. -/
theorem matchingCylinderLocalPlanarLift_region_projects
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (x : Cube)
    (hx : x ∈ planarContourRegion
      (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)) :
    (QuotientAddGroup.mk x : MatchingCylinderCube P) ∈ matchingCylinderContourRegion γ := by
  classical
  letI : DecidableEq (MatchingCylinderPlaquette P) := Classical.decEq _
  have hfillEq := matchingCylinderContour_localPlanarLift_filling
    P D γ hGraph hbuffer hfillcover
  rcases hx with hfill | ⟨p, hp, hbase⟩
  · have hlocal : matchingCylinderLocalFillingLift P D γ.filling x = true := by
      rw [← hfillEq]
      exact hfill
    have hxD : x ∈ D := by
      by_contra hnot
      simp [matchingCylinderLocalFillingLift, hnot] at hlocal
    have hquot : γ.filling (QuotientAddGroup.mk x) = true := by
      simpa [matchingCylinderLocalFillingLift, hxD] using hlocal
    exact Or.inl hquot
  · have hboundarySet := matchingCylinderContour_localPlanarLift_boundarySet_eq
      P D γ hGraph hbuffer hfillcover
    have hpLocalSet : p ∈
        (matchingCylinderLocalBoundaryBondSet P D γ.boundary_finite.toFinset : Set Bond) := by
      rw [← hboundarySet]
      exact hp
    have hpLocal : p ∈ matchingCylinderLocalBoundaryBondSet P D
        γ.boundary_finite.toFinset := Finset.mem_coe.mp hpLocalSet
    have hpQuot : matchingCylinderPlaquetteMk P p ∈ γ.boundary_finite.toFinset :=
      (Finset.mem_filter.mp hpLocal).2
    have hpBoundary : matchingCylinderPlaquetteMk P p ∈
        matchingCylinderBoundary P γ.filling :=
      γ.boundary_finite.mem_toFinset.mp hpQuot
    refine Or.inr ⟨matchingCylinderPlaquetteMk P p, hpBoundary, ?_⟩
    subst x
    change (QuotientAddGroup.mk p.1 : MatchingCylinderCube P) =
      (matchingCylinderPlaquetteMk P p).1
    rfl

/-- The local planar lift has its whole region inside the retained chart. -/
theorem matchingCylinderLocalPlanarLift_region_subset_retained
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (x : Cube)
    (hx : x ∈ planarContourRegion
      (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)) :
    x ∈ D := by
  classical
  letI : DecidableEq (MatchingCylinderPlaquette P) := Classical.decEq _
  have hfillEq := matchingCylinderContour_localPlanarLift_filling
    P D γ hGraph hbuffer hfillcover
  rcases hx with hfill | ⟨p, hp, hbase⟩
  · have hlocal : matchingCylinderLocalFillingLift P D γ.filling x = true := by
      rw [← hfillEq]
      exact hfill
    by_contra hnot
    simp [matchingCylinderLocalFillingLift, hnot] at hlocal
  · have hboundarySet := matchingCylinderContour_localPlanarLift_boundarySet_eq
      P D γ hGraph hbuffer hfillcover
    have hpLocalSet : p ∈
        (matchingCylinderLocalBoundaryBondSet P D γ.boundary_finite.toFinset : Set Bond) := by
      rw [← hboundarySet]
      exact hp
    have hpLocal : p ∈ matchingCylinderLocalBoundaryBondSet P D
        γ.boundary_finite.toFinset := Finset.mem_coe.mp hpLocalSet
    subst x
    exact ((mem_matchingCylinderLocalBondSet_iff D p).1
      (Finset.mem_filter.mp hpLocal).1).1

/-- Every quotient region point has its retained planar representative in the region of the
 lift. -/
theorem matchingCylinderLocalPlanarLift_region_has_preimage
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (q : MatchingCylinderCube P) (hq : q ∈ matchingCylinderContourRegion γ) :
    ∃ x ∈ D,
      x ∈ planarContourRegion
        (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover) ∧
      (QuotientAddGroup.mk x : MatchingCylinderCube P) = q := by
  classical
  letI : DecidableEq (MatchingCylinderPlaquette P) := Classical.decEq _
  rcases hq with hfill | ⟨p, hp, hq⟩
  · obtain ⟨x, hxD, hxq⟩ := hfillcover q hfill
    have hxfill : (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover).filling
        x = true := by
      rw [matchingCylinderContour_localPlanarLift_filling]
      change γ.filling q = true at hfill
      simpa [matchingCylinderLocalFillingLift, hxD, hxq] using hfill
    exact ⟨x, hxD, Or.inl hxfill, hxq⟩
  · obtain ⟨b, hb, hbp⟩ :=
      matchingCylinderBoundary_localCover P D γ.filling hbuffer hfillcover p hp
    have hbQ : matchingCylinderPlaquetteMk P b ∈ γ.boundary_finite.toFinset := by
      rw [hbp]
      exact γ.boundary_finite.mem_toFinset.mpr hp
    have hbLift : b ∈ planarFillingBoundary
        (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover).filling := by
      rw [matchingCylinderContour_localPlanarLift_filling]
      exact (matchingCylinderLocalFillingLift_boundary_exact P D γ.filling hbuffer b).2
        ⟨hb, γ.boundary_finite.mem_toFinset.mp hbQ⟩
    have hbBase : b.1 ∈ D := (mem_matchingCylinderLocalBondSet_iff D b).1 hb |>.1
    refine ⟨b.1, hbBase, Or.inr ⟨b, hbLift, rfl⟩, ?_⟩
    have hproj : (QuotientAddGroup.mk b.1 : MatchingCylinderCube P) = p.1 := by
      have hbase := congrArg (fun z : MatchingCylinderPlaquette P => z.1) hbp
      simpa [matchingCylinderPlaquetteMk] using hbase
    exact hproj.trans hq.symm

/- Statement — `matchingCylinderLocalPlanarLift_region_has_preimage`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderLocalPlanarLift_region_has_preimage
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D: Finset Cube)
 (γ : MatchingCylinderContour P)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hbuffer: ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
 ∀ i: Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
 (hfillcover: ∀ q, γ.filling q = true →
 ∃ x ∈ D, (QuotientAddGroup.mk x: MatchingCylinderCube P) = q)
 (q: MatchingCylinderCube P) (hq: q ∈ matchingCylinderContourRegion γ):
 ∃ x ∈ D,
 x ∈ planarContourRegion
 (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover) ∧
 (QuotientAddGroup.mk x: MatchingCylinderCube P) = q
```

- `hGraph`, `hbuffer`, and `hfillcover` provide the retained chart.
- The conclusion gives a planar representative of each filled or boundary region point. -/

/- Statement — `matchingCylinderLocalPlanarLift_region_subset_retained`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderLocalPlanarLift_region_subset_retained
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D: Finset Cube)
 (γ : MatchingCylinderContour P)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hbuffer: ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
 ∀ i: Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
 (hfillcover: ∀ q, γ.filling q = true →
 ∃ x ∈ D, (QuotientAddGroup.mk x: MatchingCylinderCube P) = q)
 (x: Cube)
 (hx: x ∈ planarContourRegion
 (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)):
 x ∈ D
```

- The filling-buffer and covering hypotheses are the retained-chart data.
- The conclusion records that both filled cubes and boundary anchors of the lifted contour lie in
 the chart. -/

@[expose] def matchingCylinderLocalContourHat
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (γ : MatchingCylinderContour P) :
    Set (MatchingCylinderCube P) :=
  {q | ∃ y ∈ matchingCylinderContourRegion γ,
    matchingCylinderDistanceWithin q y 1}

@[expose] def matchingCylinderPlanarWindowNeighborhood
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (A : Finset Cube) (r : ℕ) :
    Set (MatchingCylinderCube P) :=
  {q | ∃ a ∈ A, matchingCylinderDistanceWithin q
    (QuotientAddGroup.mk a : MatchingCylinderCube P) r}

/-- If the quotient contour and the planar window are close in the quotient metric, the 
chart recovers the unique nearby planar representative. The radius-`r+1` retention is used to
compare that representative with the lift of a neighboring region point. -/
theorem matchingCylinderLocalPlanarLift_allowedNear_of_quotient
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (hnear : matchingCylinderLocalContourHat P γ ⊆
      matchingCylinderPlanarWindowNeighborhood P A r) :
    planarContourAllowedNear A r
      (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover) := by
  intro x hx
  rcases hx with ⟨y, hyRegion, hyx⟩
  have hyD := matchingCylinderLocalPlanarLift_region_subset_retained
    P D γ hGraph hbuffer hfillcover y hyRegion
  have hyQ := matchingCylinderLocalPlanarLift_region_projects
    P D γ hGraph hbuffer hfillcover y hyRegion
  have hxyQ : matchingCylinderDistanceWithin
      (QuotientAddGroup.mk x : MatchingCylinderCube P)
      (QuotientAddGroup.mk y) 1 := by
    refine ⟨x - y, ?_, ?_, ?_, ?_⟩
    · simp
    · simpa [abs_sub_comm] using hyx.1
    · simpa [abs_sub_comm] using hyx.2.1
    · simpa [abs_sub_comm] using hyx.2.2
  have hxHat : (QuotientAddGroup.mk x : MatchingCylinderCube P) ∈
      matchingCylinderLocalContourHat P γ := ⟨QuotientAddGroup.mk y, hyQ, hxyQ⟩
  obtain ⟨a, haA, hxaQ⟩ := hnear hxHat
  rcases hxaQ with ⟨d, hd, hd₁, hd₂, hd₃⟩
  let x' : Cube := a + d
  have hax' : planarDistanceWithin a x' r := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [x', abs_sub_comm] using hd₁
    · simpa [x', abs_sub_comm] using hd₂
    · simpa [x', abs_sub_comm] using hd₃
  have hqx' : (QuotientAddGroup.mk x' : MatchingCylinderCube P) =
      QuotientAddGroup.mk x := by
    dsimp [x']
    simp [hd]
  let y' : Cube := x' - (x - y)
  have hxy : planarDistanceWithin x y 1 := by
    rcases hyx with ⟨h₁, h₂, h₃⟩
    exact ⟨by simpa [abs_sub_comm] using h₁,
      by simpa [abs_sub_comm] using h₂,
      by simpa [abs_sub_comm] using h₃⟩
  have hstep : planarDistanceWithin x' y' 1 := by
    rcases hxy with ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [y', abs_sub_comm] using h₁
    · simpa [y', abs_sub_comm] using h₂
    · simpa [y', abs_sub_comm] using h₃
  have hy'Near : y' ∈ planarCubeNeighborhood A (r + 1) :=
    ⟨a, haA, localityDistance_triangle hax' hstep⟩
  have hy'D : y' ∈ D := hretained y' hy'Near
  have hxy' : (QuotientAddGroup.mk y' : MatchingCylinderCube P) =
      QuotientAddGroup.mk y := by
    dsimp [y']
    simp [hqx']
  have hyEq : y' = y :=
    matchingCylinderCube_inj_of_localGraphEmbedding D hGraph y' hy'D y hyD hxy'
  have hxEq : x' = x := by
    have hEq : x' - (x - y) = y := by
      simpa [y'] using hyEq
    calc
      x' = (x' - (x - y)) + (x - y) := by abel
      _ = y + (x - y) := by rw [hEq]
      _ = x := by abel
  change x ∈ planarCubeNeighborhood A r
  exact ⟨a, haA, by simpa [hxEq] using hax'⟩

/-- Planar locality implies quotient locality for the same lifted contour. Every quotient
region point is represented in the retained chart, and a quotient unit step can be lifted by
the same unit displacement. -/
theorem matchingCylinderLocalPlanarLift_quotientNear_of_allowedNear
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (hnear : planarContourAllowedNear A r
      (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)) :
    matchingCylinderLocalContourHat P γ ⊆
      matchingCylinderPlanarWindowNeighborhood P A r := by
  intro q hq
  rcases hq with ⟨yQ, hyQ, hqY⟩
  obtain ⟨y, hyD, hyRegion, hyMap⟩ :=
    matchingCylinderLocalPlanarLift_region_has_preimage
      P D γ hGraph hbuffer hfillcover yQ hyQ
  rcases hqY with ⟨d, hd, hd₁, hd₂, hd₃⟩
  let x : Cube := y + d
  have hqx : (QuotientAddGroup.mk x : MatchingCylinderCube P) = q := by
    dsimp [x]
    calc
      QuotientAddGroup.mk (y + d) = QuotientAddGroup.mk y + QuotientAddGroup.mk d := by
        simp
      _ = yQ + (q - yQ) := by rw [hyMap, hd]
      _ = q := by abel
  have hyx : planarDistanceWithin y x 1 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [x, abs_sub_comm] using hd₁
    · simpa [x, abs_sub_comm] using hd₂
    · simpa [x, abs_sub_comm] using hd₃
  have hxHat : x ∈ planarContourHat
      (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover) :=
    ⟨y, hyRegion, hyx⟩
  obtain ⟨a, haA, hax⟩ := hnear hxHat
  refine ⟨a, haA, ?_⟩
  refine ⟨x - a, ?_, ?_, ?_, ?_⟩
  · simp [hqx]
  · simpa [abs_sub_comm] using hax.1
  · simpa [abs_sub_comm] using hax.2.1
  · simpa [abs_sub_comm] using hax.2.2

/-- The lift identifies the exact enlarged-neighborhood predicates on the quotient and
planar contours, provided the radius-`r+1` chart is retained. -/
theorem matchingCylinderLocalPlanarLift_near_iff
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    (matchingCylinderLocalContourHat P γ ⊆
      matchingCylinderPlanarWindowNeighborhood P A r) ↔
    planarContourAllowedNear A r
      (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover) := by
  constructor
  · exact matchingCylinderLocalPlanarLift_allowedNear_of_quotient
      P D A r γ hGraph hbuffer hfillcover hretained
  · exact matchingCylinderLocalPlanarLift_quotientNear_of_allowedNear
      P D A r γ hGraph hbuffer hfillcover

/- Statement — `matchingCylinderLocalPlanarLift_near_iff`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderLocalPlanarLift_near_iff
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D A: Finset Cube) (r: ℕ)
 (γ : MatchingCylinderContour P)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hbuffer: ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
 ∀ i: Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
 (hfillcover: ∀ q, γ.filling q = true →
 ∃ x ∈ D, (QuotientAddGroup.mk x: MatchingCylinderCube P) = q)
 (hretained: ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D):
 (matchingCylinderLocalContourHat P γ ⊆
 matchingCylinderPlanarWindowNeighborhood P A r) ↔
 planarContourAllowedNear A r
 (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)
```

- The two predicates are the quotient and planar forms of the source's enlarged-support
 restriction.
- `hretained` is exactly the radius-successor chart required to recover representatives. -/

/-- The quotient fixed-reference carrier filtered by the source's contour-neighborhood
condition. -/
noncomputable def matchingCylinderSourceFixedReferenceLocalContourCarrierFinset
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x)) :
    Finset (MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) := by
  classical
  exact (matchingCylinderFixedReferenceLocalContourCarrierFinset
    P D hGraph reference referenceQ href).filter fun γ =>
      matchingCylinderLocalContourHat P γ.1.1 ⊆
        matchingCylinderPlanarWindowNeighborhood P A r

/-- The planar fixed-reference carrier filtered by the matching source-neighborhood
condition. -/
noncomputable def planarSourceFixedReferenceLocalContourCarrierFinset
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :
    Finset (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) := by
  classical
  exact (planarFixedReferenceLocalContourCarrierFinset
    P D hGraph reference referenceQ).filter fun γ => planarContourAllowedNear A r γ.1.1

/-- The quotient spin-window PMF from the fixed-reference gas restricted by the source's
enlarged contour window. -/
@[expose] noncomputable def matchingCylinderSourceFixedReferenceLocalWindowPMF
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (β : ℝ) (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x)) :
    PMF (A → Bool) := by
  let z := matchingCylinderFixedReferenceLocalContourActivity
    (β := β) (P := P) (D := D) (hGraph := hGraph)
    (reference := reference) (referenceQ := referenceQ)
  exact finiteGasObservablePMF
    (ContourGas.finiteLaw (G := matchingCylinderFixedReferenceLocalContourGas
      P D hGraph reference referenceQ) z
      (matchingCylinderSourceFixedReferenceLocalContourCarrierFinset
        P D A r hGraph reference referenceQ href))
    (matchingCylinderFixedReferenceCarrierWindowSpins P D hGraph
      reference referenceQ A)

/-- The full-lattice planar spin-window PMF from the same source-local restricted gas, represented
inside the retained local chart. -/
@[expose] noncomputable def planarSourceFixedReferenceLocalWindowPMF
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (β : ℝ) (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :
    PMF (A → Bool) := by
  let z := planarFixedReferenceLocalContourActivity
    (β := β) (P := P) (D := D) (hGraph := hGraph)
    (reference := reference) (referenceQ := referenceQ)
  exact finiteGasObservablePMF
    (ContourGas.finiteLaw (G := planarFixedReferenceLocalContourGas
      P D hGraph reference referenceQ) z
      (planarSourceFixedReferenceLocalContourCarrierFinset
        P D A r hGraph reference referenceQ))
    (planarFixedReferenceCarrierWindowSpins P D hGraph
      reference referenceQ A)

/-- The lift transports the fixed-reference contour law restricted by the source's exact
enlarged window; parity reconstruction therefore gives the same planar spin-window PMF. -/
theorem matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_planar
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (β : ℝ) (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x))
    (hA : ∀ x ∈ A, x ∈ D)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    matchingCylinderSourceFixedReferenceLocalWindowPMF
        β P D A r hGraph reference referenceQ href =
      planarSourceFixedReferenceLocalWindowPMF
        β P D A r hGraph reference referenceQ := by
  classical
  let G := matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ
  let H := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ
  let e := matchingCylinderLocalFixedReferenceContourEquiv
    P D hGraph reference referenceQ href
  let Sc := matchingCylinderSourceFixedReferenceLocalContourCarrierFinset
    P D A r hGraph reference referenceQ href
  let Tc := planarSourceFixedReferenceLocalContourCarrierFinset
    P D A r hGraph reference referenceQ
  let S : Set (MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) := (Sc : Set _)
  let T : Set (PlanarFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) := (Tc : Set _)
  let z : G.Carrier → NNReal := matchingCylinderFixedReferenceLocalContourActivity
    (β := β) (P := P) (D := D) (hGraph := hGraph)
    (reference := reference) (referenceQ := referenceQ)
  let w : H.Carrier → NNReal := planarFixedReferenceLocalContourActivity
    (β := β) (P := P) (D := D) (hGraph := hGraph)
    (reference := reference) (referenceQ := referenceQ)
  let π := ContourGas.finiteLaw (G := G) z Sc
  let ρ := ContourGas.finiteLaw (G := H) w Tc
  have hnearEq : ∀ γ : G.Carrier,
      (matchingCylinderLocalContourHat P γ.1.1 ⊆
        matchingCylinderPlanarWindowNeighborhood P A r) ↔
      planarContourAllowedNear A r (e γ).1.1 := by
    intro γ
    have hdata := matchingCylinderContour_localBuffer_data P D γ.1.1 hGraph γ.1.2
    change (matchingCylinderLocalContourHat P γ.1.1 ⊆
        matchingCylinderPlanarWindowNeighborhood P A r) ↔
      planarContourAllowedNear A r
        (matchingCylinderLocalContourPlanarEquiv P D hGraph γ.1).1
    rw [matchingCylinderLocalContourPlanarEquiv_apply_val]
    exact matchingCylinderLocalPlanarLift_near_iff P D A r γ.1.1 hGraph
      hdata.1 hdata.2 hretained
  have hallowed : ∀ γ : G.Carrier, γ ∈ S ↔ e γ ∈ T := by
    intro γ
    have hScMem : γ ∈ S ↔ matchingCylinderLocalContourHat P γ.1.1 ⊆
        matchingCylinderPlanarWindowNeighborhood P A r := by
      simp [S, Sc, matchingCylinderSourceFixedReferenceLocalContourCarrierFinset]
      rfl
    have hTcMem : e γ ∈ T ↔ planarContourAllowedNear A r (e γ).1.1 := by
      simp [T, Tc, planarSourceFixedReferenceLocalContourCarrierFinset]
    calc
      γ ∈ S ↔ matchingCylinderLocalContourHat P γ.1.1 ⊆
          matchingCylinderPlanarWindowNeighborhood P A r := hScMem
      _ ↔ planarContourAllowedNear A r (e γ).1.1 := hnearEq γ
      _ ↔ e γ ∈ T := hTcMem.symm
  have hdata := matchingCylinderLocalFixedReferenceContourEquiv_gasData
    P D hGraph reference referenceQ href
  have hcompatible : ∀ γ δ, ContourGas.Compatible G γ δ ↔
      ContourGas.Compatible H (e γ) (e δ) := hdata.1
  have hactivity : ∀ γ : G.Carrier, z γ = w (e γ) := hdata.2 β
  have hfill (γ : G.Carrier) (x : Cube) (hx : x ∈ D) :
      (e γ).1.1.filling x = γ.1.1.filling (QuotientAddGroup.mk x) := by
    change (matchingCylinderLocalContourPlanarEquiv P D hGraph γ.1).1.filling x = _
    rw [matchingCylinderLocalContourPlanarEquiv_apply_val,
      matchingCylinderContour_localPlanarLift_filling]
    simp [matchingCylinderLocalFillingLift, hx]
  have hobserve : ∀ F : ContourGas.GasAllowedFamily (G := G) S,
      matchingCylinderFixedReferenceCarrierWindowSpins
          P D hGraph reference referenceQ A F.val.val =
        planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A
          (gasAllowedFamilyEquiv (G := G) (H := H) (L := S) (M := T)
            e hallowed hcompatible F).val.val := by
    intro F
    funext x
    have hxD := hA x.1 x.2
    have hreference := href x.1 hxD
    let X := F.val.val
    let Y := (gasAllowedFamilyEquiv (G := G) (H := H) (L := S) (M := T)
      e hallowed hcompatible F).val.val
    have hfamily : Y = X.map e.toEmbedding := by
      change Equiv.finsetCongr e X = X.map e.toEmbedding
      exact Equiv.finsetCongr_apply e X
    have hfilter :
        Y.filter (fun γ => γ.1.1.filling x.1 = true) =
          (X.filter (fun γ => γ.1.1.filling (QuotientAddGroup.mk x.1) = true)).map
            e.toEmbedding := by
      calc
        _ = (X.map e.toEmbedding).filter
            (fun γ => γ.1.1.filling x.1 = true) := by rw [hfamily]; rfl
        _ = (X.filter (fun γ => (e γ).1.1.filling x.1 = true)).map
              e.toEmbedding := Finset.filter_map
        _ = (X.filter (fun γ => γ.1.1.filling
              (QuotientAddGroup.mk x.1) = true)).map e.toEmbedding := by
          have hpred : X.filter (fun γ => (e γ).1.1.filling x.1 = true) =
              X.filter (fun γ => γ.1.1.filling
                (QuotientAddGroup.mk x.1) = true) := by
            exact Finset.filter_congr (s := X) (fun γ _ => by
              rw [hfill γ x.1 hxD])
          exact congrArg (fun U : Finset G.Carrier => U.map e.toEmbedding) hpred
    have hcard :
        (Y.filter (fun γ => γ.1.1.filling x.1 = true)).card =
          (X.filter (fun γ => γ.1.1.filling
            (QuotientAddGroup.mk x.1) = true)).card := by
      rw [hfilter]
      exact Finset.card_map e.toEmbedding
    simp only [matchingCylinderFixedReferenceCarrierWindowSpins,
      planarFixedReferenceCarrierWindowSpins]
    change Bool.xor (referenceQ (QuotientAddGroup.mk x.1))
        (decide (((X.filter fun γ => γ.1.1.filling
          (QuotientAddGroup.mk x.1) = true).card % 2) = 1)) =
      Bool.xor (reference x.1)
        (decide (((Y.filter fun γ => γ.1.1.filling x.1 = true).card % 2) = 1))
    rw [hreference]
    have hparity :
        decide (((X.filter fun γ => γ.1.1.filling
            (QuotientAddGroup.mk x.1) = true).card % 2) = 1) =
          decide (((Y.filter fun γ => γ.1.1.filling x.1 = true).card % 2) = 1) :=
      congrArg (fun n : ℕ => decide (n % 2 = 1)) hcard.symm
    exact congrArg (Bool.xor (referenceQ (QuotientAddGroup.mk x.1))) hparity
  have hpmf := finiteGasObservablePMF_eq_of_equiv
    (G := G) (H := H) (e := e) (hallowed := hallowed)
    (hcompatible := hcompatible) (hactivity := hactivity) (π := π) (ρ := ρ)
    (L := S) (M := T)
    (observeG := matchingCylinderFixedReferenceCarrierWindowSpins
      P D hGraph reference referenceQ A)
    (observeH := planarFixedReferenceCarrierWindowSpins
      P D hGraph reference referenceQ A) (hobserve := hobserve)
  change finiteGasObservablePMF π
      (matchingCylinderFixedReferenceCarrierWindowSpins
        P D hGraph reference referenceQ A) =
    finiteGasObservablePMF ρ
      (planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A)
  exact hpmf

/- Statement — `matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_planar`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_planar
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (β : ℝ) (P: PeriodicHoneycombMatching L) (D A: Finset Cube) (r: ℕ)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (reference: Cube → Bool) (referenceQ: MatchingCylinderCube P → Bool)
 (href: ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x))
 (hA: ∀ x ∈ A, x ∈ D)
 (hretained: ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D):
 matchingCylinderSourceFixedReferenceLocalWindowPMF
 β P D A r hGraph reference referenceQ href =
 planarSourceFixedReferenceLocalWindowPMF
 β P D A r hGraph reference referenceQ
```

- `href` is agreement of the two reference fields on the retained chart.
- `hA` ensures every observed spin has the matching reference value.
- `hretained` is the radius-successor hypothesis that transports the exact enlarged-support
 filter.
- The two PMFs are finite gases on the quotient and planar fixed-reference source-local carriers;
 the equality is after parity reconstruction on the same planar window. -/

/- Statement — `matchingCylinderLocalPlanarLift_quotientNear_of_allowedNear`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderLocalPlanarLift_quotientNear_of_allowedNear
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D A: Finset Cube) (r: ℕ)
 (γ : MatchingCylinderContour P)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hbuffer: ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
 ∀ i: Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
 (hfillcover: ∀ q, γ.filling q = true →
 ∃ x ∈ D, (QuotientAddGroup.mk x: MatchingCylinderCube P) = q)
 (hnear: planarContourAllowedNear A r
 (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)):
 matchingCylinderLocalContourHat P γ ⊆
 matchingCylinderPlanarWindowNeighborhood P A r
```

- `hnear` is the planar source restriction on the lifted contour's enlarged set.
- The conclusion transports that restriction to the quotient enlarged set. -/

/- Statement — `matchingCylinderLocalPlanarLift_allowedNear_of_quotient`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderLocalPlanarLift_allowedNear_of_quotient
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D A: Finset Cube) (r: ℕ)
 (γ : MatchingCylinderContour P)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hbuffer: ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
 ∀ i: Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
 (hfillcover: ∀ q, γ.filling q = true →
 ∃ x ∈ D, (QuotientAddGroup.mk x: MatchingCylinderCube P) = q)
 (hretained: ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
 (hnear: matchingCylinderLocalContourHat P γ ⊆
 matchingCylinderPlanarWindowNeighborhood P A r):
 planarContourAllowedNear A r
 (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)
```

- `hnear` is the quotient source restriction on the enlarged contour region.
- The conclusion is the corresponding planar source restriction after the lift; the proof
 recovers the retained representative by comparing it with a one-step neighboring region point. -/

/- Statement — `matchingCylinderLocalPlanarLift_region_projects`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderLocalPlanarLift_region_projects
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D: Finset Cube)
 (γ : MatchingCylinderContour P)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hbuffer: ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
 ∀ i: Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
 (hfillcover: ∀ q, γ.filling q = true →
 ∃ x ∈ D, (QuotientAddGroup.mk x: MatchingCylinderCube P) = q)
 (x: Cube)
 (hx: x ∈ planarContourRegion
 (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover)):
 (QuotientAddGroup.mk x: MatchingCylinderCube P) ∈ matchingCylinderContourRegion γ
```

- `hGraph`, `hbuffer`, and `hfillcover` are precisely the local graph chart and filling
 retention data required by the lift.
- The conclusion projects every cube in the lifted contour region into the quotient contour
 region; filled cubes use zero extension and boundary anchors use the retained boundary identity. -/

/- Statement — `matchingCylinderDistanceWithin_mk_window_iff`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderDistanceWithin_mk_window_iff
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D A: Finset Cube) (r: ℕ)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hretained: ∀ x, x ∈ planarCubeNeighborhood A r → x ∈ D)
 (a: Cube) (ha: a ∈ A) (x: Cube) (hx: x ∈ D):
 matchingCylinderDistanceWithin (QuotientAddGroup.mk x: MatchingCylinderCube P)
 (QuotientAddGroup.mk a) r ↔ planarDistanceWithin a x r
```

- `hGraph` is the graph-embedding condition on the retained chart.
- `hretained` includes every radius-`r` representative generated from the window.
- The equivalence says membership in the quotient neighborhood is tested by its unique retained
 planar representative. -/

/- Statement — `matchingCylinderWindowNeighborhood_preimage`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderWindowNeighborhood_preimage
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (P: PeriodicHoneycombMatching L) (D A: Finset Cube) (r: ℕ)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (hretained: ∀ x, x ∈ planarCubeNeighborhood A r → x ∈ D)
 (x: Cube) (hx: x ∈ D):
 x ∈ planarCubeNeighborhood A r ↔
 ∃ a ∈ A, matchingCylinderDistanceWithin
 (QuotientAddGroup.mk x: MatchingCylinderCube P) (QuotientAddGroup.mk a) r
```

- The left side is the full-lattice local neighborhood.
- The right side is its image under the canonical quotient map, expressed using the quotient
 metric from `FillingGeometry`.
- The chart guarantees the quotient representative in the retained region is unique. -/

/- Statement — `matchingCylinderFixedReferenceLocalCarrierWindowPMF_eq_planar`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderFixedReferenceLocalCarrierWindowPMF_eq_planar
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (β : ℝ) (P: PeriodicHoneycombMatching L) (D: Finset Cube)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (reference: Cube → Bool) (referenceQ: MatchingCylinderCube P → Bool)
 (href: ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x))
 (A: Finset Cube) (hA: ∀ x ∈ A, x ∈ D):
 finiteGasObservablePMF
 (ContourGas.finiteLaw
 (G := matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
 (matchingCylinderFixedReferenceLocalContourActivity
 (β := β) (P := P) (D := D) (hGraph := hGraph)
 (reference := reference) (referenceQ := referenceQ))
 (matchingCylinderFixedReferenceLocalContourCarrierFinset
 P D hGraph reference referenceQ href))
 (matchingCylinderFixedReferenceCarrierWindowSpins
 P D hGraph reference referenceQ A) =
 finiteGasObservablePMF
 (ContourGas.finiteLaw
 (G := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
 (planarFixedReferenceLocalContourActivity
 (β := β) (P := P) (D := D) (hGraph := hGraph)
 (reference := reference) (referenceQ := referenceQ))
 (planarFixedReferenceLocalContourCarrierFinset
 P D hGraph reference referenceQ))
 (planarFixedReferenceCarrierWindowSpins
 P D hGraph reference referenceQ A)
```

- The quotient and planar reference fields agree on the retained set `D`.
- `hA` places every observed cube in `D`; the graph embedding hypotheses are explicit.
- The conclusion is equality of the two finite gas laws after parity reconstruction on `A`.
- This is the finite confined-carrier comparison; the limiting periodic-kernel comparison remains
 a separate step. -/

/- Statement — `planarSourceFixedReferenceLocalContour_mem_iff`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem planarSourceFixedReferenceLocalContour_mem_iff
    (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) (γ : PlanarContour) :
    γ ∈ fullLatticeReferenceLocalContours reference A r ↔
      planarContourAllowedNear A r γ ∧
        fullLatticeContourCompatibleWithReference reference γ
```

- The left side is the source-local finite contour restriction as a full-lattice finite set.
- The right side is the defining enlarged-neighborhood and fixed-reference compatibility
  predicate of `PlanarSourceFixedReferenceLocalContourCarrier`.
- The equivalence is the identity on planar contours. -/

/- Statement — `finiteGasObservablePMF_eq_of_equiv`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem finiteGasObservablePMF_eq_of_equiv
    {G H : ContourGasCarrier} {z : G.Carrier → NNReal} {w : H.Carrier → NNReal}
    {L : Set G.Carrier} {M : Set H.Carrier}
    (e : G.Carrier ≃ H.Carrier)
    (hallowed : ∀ x, x ∈ L ↔ e x ∈ M)
    (hcompatible : ∀ x y, ContourGas.Compatible G x y ↔
      ContourGas.Compatible H (e x) (e y))
    (hactivity : ∀ x, z x = w (e x))
    (π : ContourGas.Law z L) (ρ : ContourGas.Law w M)
    {Ω : Type*} (observeG : Finset G.Carrier → Ω)
    (observeH : Finset H.Carrier → Ω)
    (hobserve : ∀ F : ContourGas.GasAllowedFamily (G := G) L,
      observeG F.val.val = observeH
        (gasAllowedFamilyEquiv e hallowed hcompatible F).val.val) :
    finiteGasObservablePMF π observeG = finiteGasObservablePMF ρ observeH
```

- The carrier equivalence, allowedness, hard-core compatibility, and activity binders are the
  source's restricted-gas identification.
- `observeG` and `observeH` are the finite-window parity reconstructions; `hobserve` is their
  pointwise commutation with the contour lift.
- The conclusion is equality after pushing the normalized laws through those observations.
- This generic bridge does not itself identify the `MatchingSectorContour` and planar local
  carriers used by the two concrete PMFs. -/

/-- A matching-sector spin window ignores contour types whose fillings miss the window. -/
theorem matchingSectorReconstructSpin_window_ext
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (X Y : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hXY : ∀ γ, (∃ v ∈ A, filling γ v = true) → (γ ∈ X ↔ γ ∈ Y)) :
    ∀ v ∈ A, matchingSectorReconstructSpin reference X v =
      matchingSectorReconstructSpin reference Y v := by
  intro v hv
  have hfilter : X.filter (fun γ => filling γ v = true) =
      Y.filter (fun γ => filling γ v = true) := by
    apply Finset.ext
    intro γ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hγ, hfill⟩
      exact ⟨(hXY γ ⟨v, hv, hfill⟩).mp hγ, hfill⟩
    · rintro ⟨hγ, hfill⟩
      exact ⟨(hXY γ ⟨v, hv, hfill⟩).mpr hγ, hfill⟩
  dsimp [matchingSectorReconstructSpin]
  rw [hfilter]

/-- A contour path that reaches a member whose enlarged support leaves the common quotient
neighborhood has the source radius size cost. This applies in particular to winding contours:
the topology of the endpoint does not change the removed-endpoint estimate
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorRemovedPathMass_ge_radius
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (d : SimpleContourPathData S A
      {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r}) :
    r ≤ 15 * simpleContourPathDataMass d :=
  simpleContourPathDataMass_ge_radius_of_removedEndpoint M S A r d

/- Statement — `matchingSectorRemovedPathMass_ge_radius`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorRemovedPathMass_ge_radius
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (d : SimpleContourPathData S A
      {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r}) :
    r ≤ 15 * simpleContourPathDataMass d
```

- `A` is the starting spin window and `r` is the radius of the common quotient neighborhood.
- The path record ends at an excluded contour, hence its enlarged contour set leaves that
  neighborhood.
- Its total contour mass is at least `r / 15`; this is the same size-cost input used for the
  noncontractible-contour clause. -/

/- Statement — `matchingSectorReconstructSpin_window_ext`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorReconstructSpin_window_ext
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (X Y : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hXY : ∀ γ, (∃ v ∈ A, filling γ v = true) → (γ ∈ X ↔ γ ∈ Y)) :
    ∀ v ∈ A, matchingSectorReconstructSpin reference X v =
      matchingSectorReconstructSpin reference Y v
```

- `A` is the finite spin window.
- `hXY` requires agreement exactly on contours whose filling meets that window.
- The conclusion is pointwise equality of the reconstructed spins on `A`. -/

/-- Measurable maps carry invariance through a commuting reconstruction map. For the contour
kernel, `s` and `t` are the common physical rerooting actions on contour/reference and
spin/reference pairs. -/
theorem measure_map_invariant_of_equivariant
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (s : Ω → Ω) (t : Ξ → Ξ) (reconstruct : Ω → Ξ)
    (hs : Measurable s) (ht : Measurable t) (hrec : Measurable reconstruct)
    (hinvariant : Measure.map s μ = μ)
    (hcommute : ∀ x, reconstruct (s x) = t (reconstruct x)) :
    Measure.map t (Measure.map reconstruct μ) = Measure.map reconstruct μ := by
  have hmaps : (t ∘ reconstruct) = (reconstruct ∘ s) := by
    funext x
    exact (hcommute x).symm
  calc
    Measure.map t (Measure.map reconstruct μ) = Measure.map (t ∘ reconstruct) μ :=
      Measure.map_map ht hrec
    _ = Measure.map (reconstruct ∘ s) μ := by rw [hmaps]
    _ = Measure.map reconstruct (Measure.map s μ) := by
      rw [← Measure.map_map hrec hs]
    _ = Measure.map reconstruct μ := by rw [hinvariant]

/- Statement — `measure_map_invariant_of_equivariant`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem measure_map_invariant_of_equivariant
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (s : Ω → Ω) (t : Ξ → Ξ) (reconstruct : Ω → Ξ)
    (hs : Measurable s) (ht : Measurable t) (hrec : Measurable reconstruct)
    (hinvariant : Measure.map s μ = μ)
    (hcommute : ∀ x, reconstruct (s x) = t (reconstruct x)) :
    Measure.map t (Measure.map reconstruct μ) = Measure.map reconstruct μ
```

- `hinvariant` is invariance under common rerooting on the source law.
- `hcommute` is equivariance of parity reconstruction under that same physical translation.
- The conclusion is translation covariance of the reconstructed spin/reference law.
-/

end TiltedIsing.Impl.Ising
end

