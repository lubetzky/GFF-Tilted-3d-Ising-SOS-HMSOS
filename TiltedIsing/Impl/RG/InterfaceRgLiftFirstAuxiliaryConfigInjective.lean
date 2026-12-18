-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryConfigCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift

/-! # Injective raw lift-first configuration transport in the anchored pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Λ₀" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Blocks from different normalized configurations cannot acquire the same
copied interface on the common anchored lift of a pattern
unless the source blocks already coincide (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirstGas_historyBlocks_eq_of_sharedTrace
    (t : ℝ) (g h : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (B C : AuxiliaryLiftFirstNormalizedBlock S₀)
    (hB : Sum.inl B ∈ g.support) (hC : Sum.inl C ∈ h.support)
    (P : TorusPartialMatching Λ₀)
    (hP : ((quotientHoneycomb Λ₀).induce P.support).Connected) (root : P.liftSupport)
    (hg : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (hh : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t h) : Set _) ⊆ P.support)
    (hM : P.ContainedIn (S₀).planeMatching)
    (N : HoneycombTorusMatching Λ₀)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N)) (height : ℤ)
    (I : Cube → Bool) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N₀.planeMatching root.val.1
    AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
      (auxiliaryReference S₀) B.val.history.interface I →
    AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
      (auxiliaryReference S₀) C.val.history.interface I →
    B = C := by
  intro N₀ a b hBI hCI
  let B' : AuxiliaryLiftFirstBlockAt S₀ P :=
    ⟨B, auxiliaryLiftFirstGas_historyBlock_window_subset U s t g B hB P hg⟩
  let C' : AuxiliaryLiftFirstBlockAt S₀ P :=
    ⟨C, auxiliaryLiftFirstGas_historyBlock_window_subset U s t h C hC P hh⟩
  suffices he : B' = C' from congrArg (fun X : AuxiliaryLiftFirstBlockAt S₀ P => X.val) he
  apply auxiliaryLiftFirst_supportedBlock_eq_of_trace P hP root B' C' a
  intro c hc
  let A : Cube := (a, a, a)
  let R := auxiliaryReference S₀
  let G := auxiliaryPeriodMap S₀
  let G' : Λ₀ →+ Cube := auxiliaryPeriodMap N₀
  let W := P.liftComponent root
  have switch (X : AuxiliaryLiftFirstNormalizedBlock S₀) :
      X.val.history.interface (c - A) ≠ R (c - A) ↔
        ∃ d : Λ₀, let x := c - G' d
          IsWCube W x ∧ X.val.history.interface (x - A) ≠ R (x - A) := by
    constructor
    · intro hx
      refine ⟨0, ?_⟩
      dsimp only
      rw [map_zero G', sub_zero]
      exact ⟨hc, hx⟩
    · rintro ⟨d, hd, hx⟩
      let x := c - G' d - A
      have hmeet : MeetsW W (c - G' d + G' d) := by
        rw [sub_add_cancel]
        exact ⟨0, hc 0⟩
      have he : G' d = G d :=
        (auxiliaryBlockLift_period_eq (S₀).planeMatching N₀.planeMatching P hP hM hN root
          d hd hmeet).symm
      have hs : c - A = x + G d := by
        dsimp only [x]
        rw [he]
        abel
      have hI : X.val.history.interface (c - A) = X.val.history.interface x :=
        (congrArg X.val.history.interface hs).trans (X.val.history.interfaceAdmissible.1 d x)
      have hR : R (c - A) = R x :=
        (congrArg R hs).trans (auxiliaryReference_periodic S₀ d x)
      exact fun h => hx (hI.symm.trans (h.trans hR))
  have he := ((switch B).trans (hBI c).symm).trans ((hCI c).trans (switch C).symm)
  change B.val.history.interface (c - A) = C.val.history.interface (c - A)
  cases hR : R (c - A) <;> cases h₁ : B.val.history.interface (c - A) <;>
    cases h₂ : C.val.history.interface (c - A) <;> simp [hR, h₁, h₂] at he ⊢

/-- The same fixed anchored tile window gives an injective copy across all
valid normalized configurations supported there, including overlapping
configurations from distinct terms. It preserves weight, support tiles,
cost and overlap-group membership in the forward direction
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirstGas_config_embedding
    (h₃ : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (N : HoneycombTorusMatching (diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂))
    (W : Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂))
    (hM : W ⊆ canonicalMatchingTiles (S₀).matching)
    (hN : W ⊆ canonicalMatchingTiles N)
    (hc : ((honeycombTorus (S₀).n (S₀).Θ₁ (S₀).Θ₂).induce
      (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ W : Set _)).Connected) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let s' := U.sectorEquiv.symm N₀
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let G' := auxiliaryLiftFirstNormalizedGasData U s' t
    let q : PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ ↪
        PeriodicTile (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ :=
      (Equiv.cast (congrArg (fun S : InterfaceMatchingSector => PeriodicTile S.n S.Θ₁ S.Θ₂)
        (U.sectorEquiv.apply_symm_apply N₀).symm)).toEmbedding
    let D := {g : G.Config // G.Valid g ∧ auxiliaryLiftFirstGasPatternTiles U s t g ⊆ W}
    ∃ f : D ↪ G'.Config, ∀ g : D,
      G'.Valid (f g) ∧ G'.weight (f g) = G.weight g.val ∧
      auxiliaryLiftFirstGasPatternTiles U s' t (f g) = (auxiliaryLiftFirstGasPatternTiles U s t g.val).map q ∧
      auxiliaryLiftFirstGasCost U s' (f g) = auxiliaryLiftFirstGasCost U s g.val ∧
      (IsGroup G.ov g.val → IsGroup G'.ov (f g)) := by
  intro N₀ s' G G' q D
  let S := U.sectorEquiv s
  let Λ := diagonalLattice S.n S.Θ₁ S.Θ₂
  obtain ⟨P, hPW, hPM, hPN⟩ := auxiliaryCommonWindow_partialMatching S.localEmbedding
    S.matching N W hM hN
  have hconn : ((quotientHoneycomb Λ).induce P.support).Connected := hPW.symm ▸ hc
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨r, hr⟩ := quotientHex_surjective _ v.val
  let root : P.liftSupport := ⟨r, show quotientHex _ r ∈ P.support from hr.symm ▸ v.property⟩
  have hWin (g : D) : (periodicPatternSupport S.n S.Θ₁ S.Θ₂
        (auxiliaryLiftFirstGasPatternTiles U s t g.val) : Set _) ⊆ P.support := by
    rw [hPW]
    intro x hx
    obtain ⟨p, hp, hxp⟩ := (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mp hx
    exact (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨p, g.property.2 hp, hxp⟩
  have copies (g : D) := auxiliaryLiftFirstGas_config_copy_with_objectTraces U s h₃ t g.val
    g.property.1 P hconn root hPM (hWin g) N (g.property.2.trans hN) hPN 0
  let emb (g : D) : ↥g.val.support ↪ G'.Obj := (copies g).choose
  let f (g : D) : G'.Config := (g.val.subtypeDomain (· ∈ g.val.support)).embDomain (emb g)
  have block (g : D) (B : G.Comp) (hB : Sum.inl B ∈ g.val.support) :=
    (copies g).choose_spec.2.2.2.2.2.1 B hB
  have refMark (g : D) (m : AuxiliaryReferenceMark U s)
      (hm : Sum.inr ⟨Sum.inl m, PUnit.unit⟩ ∈ g.val.support) :=
    (copies g).choose_spec.2.2.2.2.2.2.2.1 m hm
  have intMark (g : D) (x : U.family.Label (some s))
      (J : AuxiliaryLiftFirstNormalizedMarkDecoration U s (.inr x)) (hm : Sum.inr ⟨Sum.inr x, J⟩ ∈ g.val.support) :=
    (copies g).choose_spec.2.2.2.2.2.2.2.2 x J hm
  let eB := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
  have reflectBlock (g h : D) (B C : G.Comp) (hB : Sum.inl B ∈ g.val.support)
      (hC : Sum.inl C ∈ h.val.support)
      (he : emb g ⟨Sum.inl B, hB⟩ = emb h ⟨Sum.inl C, hC⟩) : B = C := by
    obtain ⟨B', hb, hbTrace⟩ := block g B hB
    obtain ⟨C', hc, hcTrace⟩ := block h C hC
    have hBC : B' = C' := eB.injective (Sum.inl.inj (hb.symm.trans (he.trans hc)))
    exact auxiliaryLiftFirstGas_historyBlocks_eq_of_sharedTrace U s t g.val h.val
      B C hB hC P hconn root (hWin g) (hWin h) hPM N hPN 0
      B'.val.history.interface hbTrace (hBC.symm ▸ hcTrace)
  let Label (w : U.family.Sector) := U.family.Label (some w)
  let targetRef := auxiliaryWindowReferenceMarkEquiv U S.localEmbedding S.matching N
    P hconn hPM hPN root 0
  let labelLift := U.labelLift S.n S.Θ₁ S.Θ₂ S.localEmbedding S.matching N P hconn hPM hPN root 0
  let markForget (M : HoneycombTorusMatching Λ) (x : AuxiliaryWindowReferenceMark U
      S.localEmbedding M P root) : AuxiliaryReferenceMark U
      (U.sectorEquiv.symm (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding M)) :=
    ⟨x.1.val, x.2⟩
  have markForget_inj (M : HoneycombTorusMatching Λ) : Function.Injective (markForget M) := by
    rintro ⟨x, p⟩ ⟨y, q⟩ h
    have he : x = y := Subtype.ext (congrArg Sigma.fst h)
    subst y
    exact congrArg (Sigma.mk x) (eq_of_heq (Sigma.mk.inj h).2)
  have reflect (g h : D) (a : ↥g.val.support) (b : ↥h.val.support)
      (he : emb g a = emb h b) : a.val = b.val := by
    rcases a with ⟨B | ⟨m | x, J⟩, hg⟩ <;>
      rcases b with ⟨C | ⟨n | y, K⟩, hh⟩
    · exact congrArg Sum.inl (reflectBlock g h B C hg hh he)
    · obtain ⟨_, hb, _⟩ := block g B hg
      obtain ⟨_, _, hn⟩ := refMark h n hh
      have hne := hb.symm.trans (he.trans hn)
      cases hne
    · obtain ⟨_, hb, _⟩ := block g B hg
      obtain ⟨_, _, _, hn, _⟩ := intMark h y K hh
      have hne := hb.symm.trans (he.trans hn)
      cases hne
    · obtain ⟨_, _, hm⟩ := refMark g m hg
      obtain ⟨_, hc, _⟩ := block h C hh
      have hne := hm.symm.trans (he.trans hc)
      cases hne
    · cases J
      cases K
      obtain ⟨u, hu, hm⟩ := refMark g m hg
      obtain ⟨v, hv, hn⟩ := refMark h n hh
      have he' := Sum.inl.inj ((Sigma.mk.inj (Sum.inr.inj (hm.symm.trans (he.trans hn)))).1)
      have huv : u = v := targetRef.injective (markForget_inj N he')
      have hmn : m = n := (Equiv.cast (congrArg (AuxiliaryReferenceMark U)
        (U.sectorEquiv.symm_apply_apply s).symm)).injective (hu.symm.trans (huv ▸ hv))
      exact congrArg (fun w : AuxiliaryReferenceMark U s =>
        (Sum.inr ⟨Sum.inl w, PUnit.unit⟩ : G.Obj)) hmn
    · obtain ⟨_, _, hm⟩ := refMark g m hg
      obtain ⟨_, _, _, hn, _⟩ := intMark h y K hh
      have hne := (Sigma.mk.inj (Sum.inr.inj (hm.symm.trans (he.trans hn)))).1
      cases hne
    · obtain ⟨_, _, _, hm, _⟩ := intMark g x J hg
      obtain ⟨_, hc, _⟩ := block h C hh
      have hne := hm.symm.trans (he.trans hc)
      cases hne
    · obtain ⟨_, _, _, hm, _⟩ := intMark g x J hg
      obtain ⟨_, _, hn⟩ := refMark h n hh
      have hne := (Sigma.mk.inj (Sum.inr.inj (hm.symm.trans (he.trans hn)))).1
      cases hne
    · obtain ⟨u, hu, Ju, hm, hJu⟩ := intMark g x J hg
      obtain ⟨v, hv, Kv, hn, hKv⟩ := intMark h y K hh
      have hmark := Sum.inr.inj (hm.symm.trans (he.trans hn))
      have hlabel := Sum.inr.inj (congrArg Sigma.fst hmark)
      have huv : u = v := labelLift.injective (Subtype.ext hlabel)
      have hxy : x = y := (Equiv.cast (congrArg Label
        (U.sectorEquiv.symm_apply_apply s).symm)).injective (hu.symm.trans (huv ▸ hv))
      have hReq : Ju.val = Kv.val := congrArg (fun m : Σ x : G'.Lab, G'.Mk x => G'.req m.1 m.2) hmark
      have hJK : J.val = K.val := by
        ext A
        constructor
        · intro hA
          have hAg := Finsupp.mem_support_iff.mpr
            (g.property.1.2.2 ⟨Sum.inr x, J⟩ (Finsupp.mem_support_iff.mp hg) A hA)
          obtain ⟨A', ha⟩ := block g A hAg
          have hm' : eB A' ∈ Ju.val := (hJu _).mpr ⟨A, hA, hAg, ha.1⟩
          obtain ⟨B, hB, hBh, hb⟩ := (hKv _).mp (hReq ▸ hm')
          exact (reflectBlock g h A B hAg hBh (ha.1.trans hb.symm)).symm ▸ hB
        · intro hA
          have hAh := Finsupp.mem_support_iff.mpr
            (h.property.1.2.2 ⟨Sum.inr y, K⟩ (Finsupp.mem_support_iff.mp hh) A hA)
          obtain ⟨A', ha⟩ := block h A hAh
          have hn' : eB A' ∈ Kv.val := (hKv _).mpr ⟨A, hA, hAh, ha.1⟩
          obtain ⟨B, hB, hBg, hb⟩ := (hJu _).mp (hReq.symm ▸ hn')
          exact (reflectBlock g h B A hBg hAh (hb.trans ha.1.symm)) ▸ hB
      subst y
      exact congrArg (fun K : AuxiliaryLiftFirstNormalizedMarkDecoration U s (.inr x) =>
        (Sum.inr ⟨Sum.inr x, K⟩ : G.Obj)) (Subtype.ext hJK)
  have mem (g : D) (x : G'.Obj) : x ∈ (f g).support ↔ ∃ a : ↥g.val.support, emb g a = x := by
    change x ∈ ((g.val.subtypeDomain (· ∈ g.val.support)).embDomain (emb g)).support ↔ _
    rw [Finsupp.support_embDomain, Finset.mem_map]
    exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ =>
      ⟨a, by simpa only [Finsupp.support_subtypeDomain, Finset.mem_subtype] using a.property, ha⟩⟩
  have val (g : D) (o : ↥g.val.support) : f g (emb g o) = g.val o.val :=
    Finsupp.embDomain_apply_self _ _ _
  have reflectValue (g h : D) (he : f g = f h) {x : G.Obj} (hx : x ∈ g.val.support) :
      g.val x = h.val x := by
    let a : ↥g.val.support := ⟨x, hx⟩
    have hm := (mem g (emb g a)).mpr ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := (mem h _).mp (he ▸ hm)
    calc
      g.val x = f g (emb g a) := (val g a).symm
      _ = f h (emb h b) := congrArg (fun k : G'.Config => k (emb g a)) he |>.trans (congrArg (f h) hb.symm)
      _ = h.val x := (val h b).trans (congrArg h.val (reflect g h a b hb.symm).symm)
  refine ⟨⟨f, ?_⟩, fun g => ?_⟩
  · intro g h he
    apply Subtype.ext
    ext x
    by_cases hg : x ∈ g.val.support
    · exact reflectValue g h he hg
    · by_cases hh : x ∈ h.val.support
      · exact (reflectValue h g he.symm hh).symm
      · rw [Finsupp.notMem_support_iff.mp hg, Finsupp.notMem_support_iff.mp hh]
  · exact ⟨(copies g).choose_spec.1, (copies g).choose_spec.2.1, (copies g).choose_spec.2.2.1,
      (copies g).choose_spec.2.2.2.1, (copies g).choose_spec.2.2.2.2.1⟩

end
end TiltedIsing.Impl.RG
